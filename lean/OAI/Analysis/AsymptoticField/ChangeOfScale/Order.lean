module

public import OAI.Analysis.AsymptoticField.ChangeOfScale.Zoom
public import OAI.Analysis.AsymptoticField.StandardScale.Definition

/-!
# Projection to lesser scales

* Diagonal lemma `uniform_scale` over scales.
* Basic calculus of the projection relation between two scales.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace ChangeOfScale.Zoom

open Filter Set

private theorem dominate (s : ℕ → Scale) : ∃ a : Scale, ∀ k, Ev i, (s k).n i ≤ a.n i := by
  let f (i : ℕ) := (Finset.Iic i).sup (fun k => ⌈(s k).n i⌉₊)
  let n i := max (max 2 i) (f i)
  have two (i) : 2 ≤ n i := le_trans (le_max_left ..) (le_max_left ..)
  have top (m : ℕ) : Ev i, m ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  have huge (m) : Ev i, m ≤ n i :=
    (top m).mono fun _ h => (h.trans (le_max_right ..)).trans (le_max_left ..)
  refine ⟨Scale.ofNat n two huge, fun k => (top k).mono fun i hi => ?_⟩
  change (s k).n i ≤ (n i : ℝ)
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (Finset.le_sup (f := fun k => ⌈(s k).n i⌉₊) (Finset.mem_Iic.mpr hi))
      (le_max_right ..)))

/-- If each scale admits a design that works at any lesser scale,
and the designs range over countably many possibilities, then one
design works at every scale. -/
theorem uniform_scale (ι : Type) [Countable ι] [Nonempty ι] (P : ι → Scale → Prop)
    (h : ∀ a : Scale, ∃ k, ∀ b : Scale, (Ev i, b.n i ≤ a.n i) → P k b) :
    ∃ k, ∀ b, P k b := by
  by_contra! hc
  choose s hs using hc
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  obtain ⟨a, ha⟩ := dominate (s ∘ f)
  obtain ⟨k, hk⟩ := h a
  obtain ⟨n, rfl⟩ := hf k
  exact hs (f n) (hk _ (ha n))

/-! ## Moderate growth, lifts and projections -/

variable [Zoom]

section

theorem n_switch {a : ℝ} (ha : 0 ≤ a) : Ev i, ↓z[scalePower a i] ≤ ↑z[scalePower a i] :=
  smaller.mono fun _ h => Real.rpow_le_rpow ↓z[(Scale.pos _).le] h ha

variable {X X' E : Type} [Model X (fun _ => E)] [Model X' (fun _ => E)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ↑z[𝓡] X] [↑z[ModelNorm X (fun _ => E)]]
  [NormedAddCommGroup X'] [NormedSpace ↓z[𝓡] X'] [↓z[ModelNorm X' (fun _ => E)]]
variable {u : RepresentativeSequence E}

omit [NormedSpace ℝ E] in
theorem poly_switch (h : ↓z[PolyGrowth u]) : ↑z[PolyGrowth u] := by
  obtain ⟨a, h⟩ := ↓z[polyGrowth_iff_le_scalePower.mp h]
  refine ↑z[polyGrowth_iff_le_scalePower.mpr] ⟨max a 0, ?_⟩
  exact (h.and (n_switch (le_max_right a 0))).mono fun _ p =>
    (p.1.trans ↓z[scalePower_mono (le_max_left ..) _]).trans p.2

omit [NormedSpace ℝ E] in
theorem rapid_switch (h : ↑z[Rapid u]) : ↓z[Rapid u] := by
  apply ↓z[rapid_iff_le_scalePower.mpr]
  intro a
  refine (↑z[rapid_iff_le_scalePower.mp h (min a 0)].and smaller).mono fun i p =>
    (p.1.trans ?_).trans ↓z[scalePower_mono (min_le_left a 0) _]
  exact Real.rpow_le_rpow_of_nonpos ↓z[Scale.pos i] p.2 (min_le_right ..)

variable {x y : X} {x' y' : X'}

variable (X) in
theorem lift_represents (h : Represents u x') : ∃ x : X, Represents u x :=
  ↑z[poly_iff_represents.mp (poly_switch ↓z[h.poly])]

theorem Rel.descend (h : x ↡ x') (hx : Represents u x) : Represents u x' := by
  obtain ⟨_, hy, hy'⟩ := h
  exact ↓z[hy'.congr_rapid] (rapid_switch ↑z[(hx.eq_iff hy).mp rfl])

theorem Rel.eq (h : x ↡ x') (h' : x ↡ y') : x' = y' :=
  (h.descend (represents_reprSeq x)).eq (h'.descend (represents_reprSeq x))

variable (X) in
theorem rel_raise (x' : X') : raise X x' ↡ x' := by
  obtain ⟨x, hx⟩ := lift_represents X (represents_reprSeq x')
  have h : ∃ x : X, x ↡ x' := ⟨x, _, hx, represents_reprSeq x'⟩
  rw [raise, dite_eq_left h]
  exact h.choose_spec

theorem Rel.lower_eq (h : x ↡ x') : lower X' x = x' := by
  have hx : ∃ x' : X', x ↡ x' := ⟨x', h⟩
  rw [lower, dite_eq_left hx]
  exact hx.choose_spec.eq h

/-- Moderate with respect to the lesser scale (i.e., a projection exists). -/
def M (x : X) : Prop := ↓z[PolyGrowth (reprSeq x)]

theorem Rel.m (h : x ↡ x') : M x :=
  ↓z[(h.descend (represents_reprSeq _)).poly]

variable (X') in
theorem M.rel (h : M x) : x ↡ lower X' x := by
  obtain ⟨x', hx'⟩ := ↓z[(poly_iff_represents (X := X')).mp h]
  have hh : x ↡ x' := ⟨_, represents_reprSeq _, hx'⟩
  rw [hh.lower_eq]
  exact hh

variable (X') in
theorem M.exists (h : M x) : ∃ x' : X', x ↡ x' := ⟨_, h.rel X'⟩

namespace Rel

theorem zero : (0 : X) ↡ (0 : X') := ⟨_, ↑z[Represents.zero], ↓z[Represents.zero]⟩

theorem neg (hx : x ↡ x') : -x ↡ -x' := by
  obtain ⟨_, hx, hx'⟩ := hx
  exact ⟨_, ↑z[hx.neg], ↓z[hx'.neg]⟩

theorem add (hx : x ↡ x') (hy : y ↡ y') : x + y ↡ x' + y' := by
  obtain ⟨_, hx, hx'⟩ := hx
  obtain ⟨_, hy, hy'⟩ := hy
  exact ⟨_, ↑z[hx.add hy], ↓z[hx'.add hy']⟩

theorem sub (hx : x ↡ x') (hy : y ↡ y') : x - y ↡ x' - y' := by
  obtain ⟨_, hx, hx'⟩ := hx
  obtain ⟨_, hy, hy'⟩ := hy
  exact ⟨_, ↑z[hx.sub hy], ↓z[hx'.sub hy']⟩

theorem smul {r : ↑z[𝓡]} {r' : ↓z[𝓡]} (hr : r ↡ r') (hx : x ↡ x') :
    r • x ↡ r' • x' := by
  obtain ⟨_, hr, hr'⟩ := hr
  obtain ⟨_, hx, hx'⟩ := hx
  exact ⟨_, ↑z[hr.smul hx], ↓z[hr'.smul hx']⟩

theorem ne (hx : x ↡ x') (hy : y ↡ y') (h : x' ≠ y') : x ≠ y :=
  fun e => h (hx.eq (e ▸ hy))

theorem ne_zero (hx : x ↡ x') (h : x' ≠ 0) : x ≠ 0 :=
  hx.ne zero h

end Rel

end

namespace Rel

variable {X X' E Y Y' F : Type}
  [Model X (fun _ => E)] [Model X' (fun _ => E)]
  [Model Y (fun _ => F)] [Model Y' (fun _ => F)]

theorem prod {x : X} {x' : X'} {y : Y} {y' : Y'}
    (hx : x ↡ x') (hy : y ↡ y') : (x, y) ↡ (x', y') := by
  obtain ⟨_, hx, hx'⟩ := hx
  obtain ⟨_, hy, hy'⟩ := hy
  exact ⟨_, hx.prod hy, hx'.prod hy'⟩

variable {p : X × Y} {p' : X' × Y'}

theorem fst (h : p ↡ p') : p.1 ↡ p'.1 := by
  obtain ⟨_, hp, hp'⟩ := h
  exact ⟨_, hp.fst, hp'.fst⟩

theorem snd (h : p ↡ p') : p.2 ↡ p'.2 := by
  obtain ⟨_, hp, hp'⟩ := h
  exact ⟨_, hp.snd, hp'.snd⟩

variable {ι : Type} {a : ι → X} {a' : ι → X'}

theorem apply (h : a ↡ a') (i : ι) : a i ↡ a' i := by
  obtain ⟨_, ha, ha'⟩ := h
  exact ⟨_, ha i, ha' i⟩

theorem pi (h : ∀ i, a i ↡ a' i) : a ↡ a' := by
  choose u hu hu' using h
  exact ⟨fun j i => u i j, hu, hu'⟩

end Rel

/-! ## Projecting bounds -/

variable {a b : ↑z[𝓡]} {a' b' : ↓z[𝓡]}

namespace Rel

theorem one : (1 : 𝓡) ↡ (1 : 𝓡) := ⟨_, ↑z[Represents.one], ↓z[Represents.one]⟩

theorem natCast (n : ℕ) : (n : 𝓡) ↡ (n : 𝓡) := ⟨_, ↑z[Represents.natCast n], ↓z[Represents.natCast n]⟩

theorem ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : 𝓡) ↡ (OfNat.ofNat n : 𝓡) :=
  natCast n

theorem fixed {E : Type} [SeminormedAddCommGroup E] (x : E) : fixed x ↡ fixed x :=
  ⟨_, ↑z[represents_fixed x], ↓z[represents_fixed x]⟩

theorem mul (ha : a ↡ a') (hb : b ↡ b') : a * b ↡ a' * b' := ha.smul hb

theorem pow (ha : a ↡ a') (n : ℕ) : a ^ n ↡ a' ^ n := by
  obtain ⟨_, ha, ha'⟩ := ha
  exact ⟨_, ↑z[ha.pow n], ↓z[ha'.pow n]⟩

theorem inv (ha : a ↡ a') (h : a' ≠ 0) : a⁻¹ ↡ a'⁻¹ := by
  have h0 := ha.ne_zero h
  obtain ⟨_, ha, ha'⟩ := ha
  exact ⟨_, ↑z[ha.inv h0], ↓z[ha'.inv h]⟩

theorem div (ha : a ↡ a') (hb : b ↡ b') (h : b' ≠ 0) : a / b ↡ a' / b' := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ha.mul (hb.inv h)

theorem max (ha : a ↡ a') (hb : b ↡ b') : max a b ↡ max a' b' := by
  obtain ⟨_, ha, ha'⟩ := ha
  obtain ⟨_, hb, hb'⟩ := hb
  exact ⟨_, ↑z[ha.max hb], ↓z[ha'.max hb']⟩

theorem min (ha : a ↡ a') (hb : b ↡ b') : min a b ↡ min a' b' := by
  obtain ⟨_, ha, ha'⟩ := ha
  obtain ⟨_, hb, hb'⟩ := hb
  exact ⟨_, ↑z[ha.min hb], ↓z[ha'.min hb']⟩

theorem le (ha : a ↡ a') (hb : b ↡ b') (h : a ≤ b) : a' ≤ b' :=
  min_eq_left_iff.mp ((ha.min hb).eq (by rwa [min_eq_left h]))

theorem lt (ha : a ↡ a') (hb : b ↡ b') (h : a' < b') : a < b :=
  lt_of_not_ge fun h' => h.not_ge (hb.le ha h')

theorem nonneg (ha : a ↡ a') (h : 0 ≤ a) : 0 ≤ a' := zero.le ha h

theorem pos (ha : a ↡ a') (h : 0 < a') : 0 < a := zero.lt ha h

theorem abs (ha : a ↡ a') : |a| ↡ |a'| := ha.max ha.neg

theorem arch (ha : a ↡ a') (hb : b ↡ b') (h : ↑z[a ≼ₐ b]) : ↓z[a' ≼ₐ b'] := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, ha.abs.le (((ofNat 2).pow k).mul hb.abs) h⟩

theorem arch_iff (ha : a ↡ a') (hb : b ↡ b') (h0 : b' ≠ 0) :
    (↑z[a ≼ₐ b]) ↔ (↓z[a' ≼ₐ b']) := by
  refine ⟨ha.arch hb, fun ⟨k, h⟩ => ⟨k + 1, (ha.abs.lt (((ofNat 2).pow (k + 1)).mul hb.abs)
    (h.trans_lt ?_)).le⟩⟩
  gcongr
  · norm_num
  · omega

theorem archLT (ha : a ↡ a') (hb : b ↡ b') (h : ↓z[a' ≺ₐ b']) : ↑z[a ≺ₐ b] :=
  fun e => h (hb.arch ha e)

theorem archLT_iff (ha : a ↡ a') (hb : b ↡ b') (h0 : b' ≠ 0) :
    (↑z[a ≺ₐ b]) ↔ (↓z[a' ≺ₐ b']) := by
  refine ⟨fun h e => ?_, ha.archLT hb⟩
  have ha0 : a' ≠ 0 := by
    rintro rfl
    obtain ⟨_, h⟩ := e
    simp [h0] at h
  exact h ((hb.arch_iff ha ha0).mpr e)

end Rel

variable {X X' E : Type} [Model X (fun _ => E)] [Model X' (fun _ => E)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ↑z[𝓡] X] [↑z[ModelNorm X (fun _ => E)]]
  [NormedAddCommGroup X'] [NormedSpace ↓z[𝓡] X'] [↓z[ModelNorm X' (fun _ => E)]]
variable {x y : X} {x' y' : X'}

theorem Rel.cmag (hx : x ↡ x') : cmag x ↡ cmag x' := by
  obtain ⟨_, hx, hx'⟩ := hx
  exact ⟨_, ↑z[hx.cmag], ↓z[hx'.cmag]⟩

theorem Rel.limited_iff (hx : x ↡ x') : ↑z[Limited x] ↔ ↓z[Limited x'] :=
  hx.cmag.arch_iff .one one_ne_zero

theorem Rel.anear_iff (hx : x ↡ x') (hy : y ↡ y') :
    ↑z[x ≈ₛ y] ↔ ↓z[x' ≈ₛ y'] :=
  (hx.sub hy).cmag.archLT_iff .one one_ne_zero

theorem m_cmag_iff : M ↑z[cmag x] ↔ M x := by
  constructor
  · intro h
    obtain ⟨_, hx⟩ := h.exists ↓z[𝓡]
    exact ↓z[polyGrowth_mag.mp (hx.descend ↑z[(represents_reprSeq x).cmag]).poly]
  · intro h
    exact (h.rel ↓z[Col E]).cmag.m

theorem M.cmag (h : M x) : M ↑z[cmag x] := m_cmag_iff.mpr h

theorem m_of_le (ha : M a) (h : ↑z[cmag x ≤ a]) : M x := by
  rcases h.eq_or_lt with rfl | h
  · exact m_cmag_iff.mp ha
  have hu := ↑z[(represents_reprSeq x).cmag.lt (represents_reprSeq a) h]
  exact ↓z[PolyGrowth.mono ha (hu.mono fun _ hi => hi.le.trans (le_abs_self _))]

theorem m_of_arch (ha : M a) (h : ↑z[cmag x ≼ₐ a]) : M x := by
  obtain ⟨_, ha⟩ := ha.exists ↓z[𝓡]
  obtain ⟨k, h⟩ := h
  exact m_of_le (((Rel.ofNat 2).pow k).mul ha.abs).m ((le_abs_self _).trans h)

theorem m_of_limited (h : ↑z[Limited x]) : M x := m_of_arch Rel.one.m h

theorem Rel.of_le_zero (ha : a ↡ (0 : 𝓡)) (h : ↑z[AsymptoticField.cmag x ≤ a]) :
    x ↡ (0 : X') := by
  obtain ⟨x', hx⟩ := (m_of_le ha.m h).exists X'
  have h0 := hx.cmag.le ha h
  have e : x' = 0 := ↓z[cmag_eq_zero.mp (h0.antisymm (cmag_nonneg _))]
  rwa [e] at hx

theorem Rel.of_sub (hx : x ↡ x') (h : (y - x) ↡ (0 : X')) : y ↡ x' := by
  simpa only [sub_add_cancel, zero_add] using h.add hx

theorem M.add (hx : M x) (hy : M y) : M (x + y) :=
  ((hx.rel ↓z[Col E]).add (hy.rel _)).m

theorem M.sub (hx : M x) (hy : M y) : M (x - y) :=
  ((hx.rel ↓z[Col E]).sub (hy.rel _)).m

theorem M.smul (ha : M a) (hx : M x) : M (a • x) :=
  ((ha.rel ↓z[𝓡]).smul (hx.rel ↓z[Col E])).m

theorem M.mul (ha : M a) (hb : M b) : M (a * b) := ha.smul hb

theorem M.one : M ↑z[(1 : 𝓡)] := Rel.one.m

theorem M.abs (ha : M a) : M |a| := (ha.rel ↓z[𝓡]).abs.m

theorem Rel.exists_uIcc (ha : a ↡ a') (hb : b ↡ b') {t} (ht : t ∈ uIcc a b) :
    ∃ t' ∈ uIcc a' b', t ↡ t' := by
  have hlo := ha.min hb
  have hhi := ha.max hb
  have hm : M t := m_of_le ((hlo.abs.max hhi.abs).m) ↑z[by
    simpa using abs_le_max_abs_abs ht.1 ht.2]
  obtain ⟨t', ht'⟩ := hm.exists ↓z[𝓡]
  exact ⟨_, ⟨hlo.le ht' ht.1, ht'.le hhi ht.2⟩, ht'⟩

theorem Rel.lift_uIcc (ha : a ↡ a') (hb : b ↡ b') {t'} (ht : t' ∈ uIcc a' b') :
    ∃ t ∈ uIcc a b, t ↡ t' := by
  have hlo := ha.min hb
  have hhi := ha.max hb
  have hk := hlo.max (hhi.min (rel_raise ↑z[𝓡] t'))
  rw [min_eq_right ht.2, max_eq_right ht.1] at hk
  exact ⟨_, ⟨le_max_left .., max_le inf_le_sup (min_le_left ..)⟩, hk⟩

end ChangeOfScale.Zoom

end

end OAI.Analysis.AsymptoticField
