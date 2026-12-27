module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Vanishing.Restrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Operators

/-!
# Prefix crop and depth comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory Limits BSD SharedCat FM
open BSD.Common.Hodge
open scoped Classical

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
  {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}
  {S : Stack (Cp p) M W} {τ : Tuning} {i j : L.Index}

open Stack Stratum Vanishing

/-- Trim a suffix to make a system on the prefix. -/
structure Vanishing.Foil (S : Stack (Cp p) M W) (τ : Tuning)
    (μ : M) (b : Bool) (d : ℝ)
    extends Trim S τ μ (.zero (!b)) (S.width μ - d) where
  hk : Tuned τ S
  le : d ≤ S.width μ

variable {μ : M} {b : Bool} {d : ℝ} {J : Band}

theorem Tuned.foil (hk : Tuned τ S) (b : Bool) (hd : 0 < d) (le : d ≤ S.width μ) :
    Nonempty (Foil S τ μ b d) := by
  suffices Nonempty (Root S τ μ (.zero (!b)) (S.width μ - d)) from
    this.map (fun r => ⟨r.trim, hk, le⟩)
  have hs := sub_nonneg.mpr le
  have lt : S.width μ - d < S.width μ := sub_lt_self _ hd
  have h i := hk.projects_head i μ b d (c := 0) (by simp)
  exact ⟨hk, hs, lt, fun i => hk.tendsto_steep ..,
    fun i => hk.vanish_size i _ hs lt.le, fun i => S.keys.op i μ b _,
    fun i => (h i).1, fun i => (h i).2.1, fun e => hk.lower e μ b _,
    fun i A => hk.cut_stable i μ b _ A⟩

namespace Vanishing.Foil
variable (r : Foil S τ μ b d)

lemma here : r.T.width μ = d := by
  rw [r.width, reduced_self, sub_sub_cancel]

lemma other (ν) (h : μ ≠ ν) : r.T.width ν = S.width ν := by
  rw [r.width, reduced_ne h.symm]

lemma weight : r.U.weight = W.weight * (d / S.width μ) := by
  rw [r.wt, sub_sub_cancel]

lemma cut_le (i A) : (r.T.cut i A).push (r.f i) ≤ S.cut i A :=
  (r.maps ..).trans (r.hk.cut_cost (by rfl) (surcharge_le_cost (sub_nonneg.mpr r.le) A) _)

lemma vanish (i ν a s) : (r.T.vanish i ν a s).push (r.f i) ≤ S.vanish i ν a s :=
  le_iInf fun _ => (Subobject.push_mono _ (r.tuned.vanish_le ..)).trans (r.cut_le ..)

lemma jet (i ν rev a s) (ha : ‖a‖ ≤ 1) :
    (r.T.keys.jet i ν rev a s).push (r.f i) ≤ S.keys.jet i ν rev a s := by
  rw [r.hk.jet_eq _ _ _ _ _ ha, r.tuned.jet_eq _ _ _ _ _ ha]
  exact r.vanish ..

lemma shift (i s) :
    (r.T.vanish i μ (.zero (!b)) s).push (r.f i) ≤
      S.vanish i μ (.zero (!b)) (s + (S.width μ - d)) := by
  refine le_iInf fun n => ?_
  rw [← surcharge_steep]
  exact (Subobject.push_mono _ (r.tuned.vanish_le ..)).trans (r.maps ..)

lemma band_eq (i) (h : In d J) :
    (r.T.band i μ b J).push (r.f i) = S.band i μ b J := by
  apply eq_of_le_of_size_eq
  · rw [Stack.band, Stack.band]
    refine le_inf ((Subobject.push_mono _ inf_le_left).trans (r.vanish ..))
      ((Subobject.push_mono _ inf_le_right).trans ?_)
    rw [show S.width μ - J.snd = r.T.width μ - J.snd + (S.width μ - d) by rw [r.here]; ring]
    exact r.shift ..
  · have := r.mono i
    have hd := (r.T.width_pos μ).ne'
    rw [r.here] at hd
    rw [size_push_of_mono, r.tuned.band_size _ _ (r.here.symm ▸ h),
      r.hk.band_size _ _ ⟨h.1, h.2.trans r.le⟩, r.U.length, W.length, r.here, r.weight]
    field_simp

def crop : Crop S τ μ b d where
  W' := r.U
  smaller := r.T
  tuned := r.tuned
  weight := r.weight
  here := r.here
  other := r.other
  f := r.f
  mono := r.mono
  lower := r.low
  image i := by rw [r.hk.H_eq, r.hk.band_left, r.image]
  foreign := r.foreign
  remote i ν rev t h :=
    r.tuned.proper.wire_of_jet r.hk.proper _ (r.other ν h)
      (fun u a s ha _ _ => r.jet i ν u a s ha) rev t
  band i J h := by rw [r.hk.H_eq, r.tuned.H_eq, r.band_eq i h]
  van i := r.jet i μ
  taylor i J a h := (r.tuned.projects_taylor i b (r.here.symm ▸ h)).wire_of
    (r.hk.projects_taylor i b ⟨⟨h.1.1, h.1.2.trans r.le⟩, h.2⟩)
    _ (r.band_eq i h.1).le (r.vanish ..)

lemma mem_tail (x : El (r.U.V i)) (t) :
    ap (r.f i) x ∈ W.tail i t ↔ x ∈ r.U.tail i t := by
  rw [r.tail, mem_pull]

lemma mem_cut (x : El (r.U.V i)) (B : Ball (Cp p)) {t d' : ℝ} (ht : t ≤ i.dur)
    (eq : d' + (S.width μ - d) * gain (.zero (!b)) B = t) :
    ap (r.f i) x ∈ S.cut i (oneTest μ B t) ↔ x ∈ r.T.cut i (oneTest μ B d') := by
  rw [r.high, surcharge_one, eq, mem_pull]
  rw [surcharge_one, eq]
  exact ht

end Vanishing.Foil

namespace Tuned
variable (hk : Tuned τ S)
include hk

/-- Valuation gain is limited by width × disc depth. -/
lemma cut_le_tail (i μ) (B : Ball (Cp p)) (t) :
    S.cut i (oneTest μ B t) ≤ W.tail i (t - B.depth * S.width μ) := by
  have tu (d) : Test.tail d = oneTest (K := Cp p) μ .unit d := by
    simp [oneTest, Test.tail]
  rw [← hk.tail, tu]
  apply hk.cut_le
  have pos := S.width_pos μ
  rw [bill_pair _ pos, bill_one _ pos]
  · apply le_of_eq
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx' := ((Set.uIcc_of_le pos.le) ▸ hx : x ∈ Set.Icc 0 (S.width μ)).2
    dsimp only [Ball.unit]
    rw [mul_zero, sub_zero, mul_comm x,
      max_eq_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hx' B.nonneg) t)]
  · dsimp only [Ball.unit]
    rw [min_eq_right B.nonneg]
    exact chord_nonneg ..

/-- On a band, compare single-ball threshold to depth.
Strip the initial monomial and crop both ends. -/
lemma band_depth (B : Ball (Cp p)) (rev : B.center.rev = b)
    (h : In (S.width μ) J) {x : El (W.V i)} (hx : x ∈ S.band i μ b J)
    {v : ℝ} (hv : gain (.zero b) B = v) {t : ℝ} (ht : t ≤ i.dur) :
    (x ∈ W.tail i (t - v * J.fst) → x ∈ S.cut i (oneTest μ B t)) ∧
    (x ∈ S.cut i (oneTest μ B t) →
      x ∈ W.tail i (t - v * J.fst - B.depth * J.length)) := by
  rcases J.length_nonneg.eq_or_lt with hz | hl
  · have he : S.band i μ b J = ⊥ := by
      rw [← size_eq_zero, hk.band_size i b h, ← hz, zero_div, mul_zero]
    rw [he, FM.mem_bot] at hx
    simp [hx]
  obtain ⟨r⟩ := hk.foil b (show 0 < J.snd from
    hl.trans_le (sub_le_self _ h.1)) h.2
  rw [← r.band_eq i ⟨h.1, le_rfl⟩, mem_push] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have g0 : gain (.zero (!b)) B = 0 := by
    apply gain_zero
    rw [chord_comm, ← rev, chord_flip]
  rw [r.mem_tail, r.mem_tail, r.mem_cut y B ht (d' := t) (by rw [g0, mul_zero, add_zero])]

  have ht' : J.length ≤ r.T.width μ := by
    rw [r.here]; exact sub_le_self _ h.1
  obtain ⟨u⟩ := r.tuned.foil (!b) hl ht'
  have eq : r.T.width μ - J.length = J.fst := by
    rw [r.here, NonemptyInterval.length, sub_sub_cancel]
  have hi : y ∈ imageSubobject (u.f i) := by
    rw [u.image, Bool.not_not, eq]
    rw [Stack.band, mem_inf] at hy
    exact hy.1
  obtain ⟨z, rfl⟩ := (mem_imageSubobject ..).mp hi
  rw [u.mem_tail, u.mem_tail, u.mem_cut z B ht (d' := t - v * J.fst) (by
    rw [Bool.not_not, hv, eq, mul_comm J.fst, sub_add_cancel])]
  refine ⟨FM.le_iff.mp ((u.tuned.cut (oneTest μ B _)).through i), ?_⟩
  have k := u.tuned.cut_le_tail i μ B (t - v * J.fst)
  rw [u.here] at k
  exact FM.le_iff.mp k

end Tuned

theorem Tuned.all_laws (hk : Tuned τ S) : S.Laws τ where
  raw_anti := S.raw_anti
  raw_empty := hk.raw_empty
  raw_single := hk.raw_single
  raw_eq := hk.raw_eq
  raw_short := hk.raw_short
  raw_lower := hk.raw_lower
  size_raw := hk.size_raw
  raw_insert := hk.raw_insert
  raw_le := hk.raw_le
  elementary := hk.elementary
  stereo_laws := hk.stereo_laws
  van_le i μ a r s := by rw [hk.jet_center]; exact hk.vanish_le ..
  van_limit := hk.van_limit
  jet_size i μ b a s ha := by rw [hk.jet_eq _ _ _ _ _ ha]; exact hk.vanish_size' ..
  jet_anti i μ b a ha := by
    intro s t h
    rw [hk.jet_eq _ _ _ _ _ ha, hk.jet_eq _ _ _ _ _ ha]
    exact hk.vanish_anti i μ _ h
  jet_continuous i μ b a _ := hk.jet_continuous i μ b a
  raw_stable := hk.raw_stable
  tail_stable := hk.tail_stable
  raw_steeper := hk.raw_steeper
  crt i μ b c d hc hp hd hs x hx hv := hk.crt_prefix i μ b c d hc hp hd hs x
    (by rwa [hk.H_eq] at hx)
    (fun j => by rw [← hk.jet_eq i μ b _ _ (hc j)]; exact hv j)
  repl_cont := hk.repl_cont
  crop μ b d h le := (hk.foil b h le).map Foil.crop
  depth_match i μ b A B c v R hA h0 hB hv hc hR _ _ x y hx hy hxy t ht := by
    obtain ⟨hi, hv'⟩ := max_lt_iff.mp hR
    have hn : ‖c‖ ≤ 1 := by
      rw [← norm_one (α := Cp p), ← valp_le_valp_iff p, hc, AddValuation.map_one]
      exact WithTop.coe_le_coe.mpr hv
    let D : Ball (Cp p) := ⟨⟨b, c, hn⟩, R, hv.trans hv'.le⟩
    have gd : gain (.zero b) D = v := by
      apply WithTop.coe_injective
      rw [coe_gain, chord_comm, chord_same (by rfl)]
      change min (↑R) (valp p (c - 0)) = _
      rw [sub_zero, hc, min_eq_right (WithTop.coe_le_coe.mpr hv'.le)]
    rw [hk.H_eq] at hx hy
    rw [hk.jet_eq _ _ _ _ _ hn] at hxy
    have diff {s} (hs : s ≤ i.dur) : x - y ∈ S.cut i (oneTest μ D s) := by
      suffices S.vanish i μ D.center 1 ≤ S.cut i (oneTest μ D s) from
        FM.le_iff.mp this hxy
      refine (hk.vanish_le i μ D.center D.depth 1).trans ?_
      rw [Tuned.steep_nonneg _ _ D.nonneg, mul_one]
      exact hk.cut_cost (by rfl) (hs.trans hi.le) _

    constructor
    · intro ey
      have hs := min_le_left i.dur (t + v * B.fst)
      have ax := hk.band_depth D rfl hA hx gd hs
      rw [h0, mul_zero, sub_zero] at ax
      apply ax.2
      rw [← sub_add_cancel x y]
      refine Subobject.add_mem _ (diff hs) ((hk.band_depth D rfl hB hy gd hs).1 ?_)
      exact FM.le_iff.mp (W.tail_anti i (sub_le_iff_le_add.mpr (min_le_right ..))) ey
    · intro ex
      have ax := hk.band_depth D rfl hA hx gd ht
      rw [h0, mul_zero, sub_zero] at ax
      apply (hk.band_depth D rfl hB hy gd ht).2
      rw [← sub_sub_cancel x y]
      exact Subobject.sub_mem _ (ax.1 ex) (diff ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
