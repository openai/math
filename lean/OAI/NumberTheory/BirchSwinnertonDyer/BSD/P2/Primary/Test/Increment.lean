module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Conjugate
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Span.TensorProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level} {a c : Coords σ}

namespace Test

open CountCat

variable (A : Test F a) {s t : ℝ}

private lemma centered (I : Index) (z : (wire F a t).Test I) (hz : In z (A.wireK t)) :
    ∃ x : Lists I a, z = roomRead a F _ I x ∧
      ∀ᶠ n in σ.f, ∀ i, (A.M n).mulVec (x n i) = 0 ∧
        ∀ j, Exact σ F (t • Pole.H) n (x n i j) := by
  obtain ⟨x,hx,rfl⟩ := roomRead_surj (valH _) z
  unfold wireK feed at hz
  rw [in_kernel_roomMap (valH _) (valH _) (A.allowed t).mb hx] at hz
  obtain ⟨g,hg,hg'⟩ := pairs_center (hz.and (BB.pairs_exact a hx (valH _)))
  have hy : BB σ F (t • Pole.H) (center g x) :=
    Bound.of_exact (hg'.mono fun _ h _ ↦ (h _).2 _)
  refine ⟨_, ?_, hg'⟩
  exact (roomRead_eq (valH _) hx hy).mpr (cost_sub_center hg x)

private abbrev asCols {I : Index} {K : Type} (x : Lists I a K) :
    ∀ n, Matrix (a n) (I n) K :=
  fun n ↦ Matrix.of fun i j ↦ x n j i

variable {I : Index}

private lemma asCols_allowed {x : Lists I a} (hx :
    ∀ᶠ n in σ.f, ∀ i j, Exact σ F (t • Pole.H) n (x n i j)) :
    Allowed σ F t (asCols x) := by
  constructor
  · exact Bound.of_exact (hx.mono fun _ h _ ↦ h _ _)
  · filter_upwards [hx] with n hn i j
    apply isIntegral_of_abs_le_one
    intro v hv
    change v.abs (x n j i) ≤ _
    refine ((hn j i).2 v).trans ?_
    simp [Pole.H_inl, hv]

private lemma residue {J L M : Type} [Finite J]
    [AddCommGroup L] [AddCommGroup M] [Module.Free ℤ L] [Module.Finite ℤ L]
    (g : L →+ M) (z : J → L) {D : ℕ} (hd : 0 < D) :
    ∃ y : J → L, (∀ i, ∃ j, D • g (y i) = g (z i) - g (z j)) ∧
      Nat.card (Set.range (g ∘ z)) ≤ D ^ Module.finrank ℤ L * Nat.card (Set.range (g ∘ y)) := by
  let Q := L ⧸ (nsmulAddMonoidHom D).range
  have card : Nat.card Q = _ := AddSubgroup.index_range_nsmul L D
  have : Finite Q := Nat.finite_of_card_ne_zero (card.symm ▸ pow_ne_zero _ hd.ne')
  let r (i : J) : Q := z i
  let p (i : Set.range r) := i.2.choose
  have h (i : J) : ∃ l, D • g l = g (z i) - g (z (p (Set.rangeFactorization r i))) := by
    let c := Set.rangeFactorization r i
    have e : r (p c) = r i := c.2.choose_spec
    obtain ⟨l, hl⟩ := QuotientAddGroup.eq_iff_sub_mem.mp e.symm
    exact ⟨l, by rw [← map_nsmul, show D • l = _ from hl, map_sub]⟩
  choose y hy using h
  refine ⟨y, fun i ↦ ⟨_, hy i⟩, ?_⟩
  rw [← card, ← Nat.card_prod]
  let w (v : Set.range (g ∘ z)) := v.2.choose
  refine Nat.card_le_card_of_injective (fun v ↦ (r (w v), ⟨_, w v, rfl⟩)) ?_
  intro v v' e
  obtain ⟨er, ey⟩ := Prod.mk.inj e
  have ep : Set.rangeFactorization r (w v) = Set.rangeFactorization r (w v') :=
    Subtype.ext er
  have yg : g (y (w v)) = g (y (w v')) := congrArg Subtype.val ey
  have ez (t : Set.range (g ∘ z)) : (t : M) =
      D • g (y (w t)) + g (z (p (Set.rangeFactorization r (w t)))) := by
    rw [hy, sub_add_cancel]
    exact t.2.choose_spec.symm
  exact Subtype.ext (by rw [ez v, ez v', ep, yg])

private lemma rank_bound {J B : Type} [Fintype J] [Fintype B] (x : J → B → F) :
    Module.finrank ℤ (Submodule.span ℤ (Set.range x)) ≤
    F.degree * (Matrix.of (fun b i ↦ (x i b : Qbar))).rank := by
  let M := Matrix.of (fun b i ↦ x i b)
  change _ ≤ F.degree * (M.map (algebraMap F Qbar)).rank
  rw [Linear.rank_map, Matrix.rank_eq_finrank_span_cols]
  have := Module.Finite.span_of_finite ℤ (Set.finite_range x)
  have : Module.Flat ℤ ℚ := IsLocalization.flat _ (nonZeroDivisors ℤ)
  rw [← Submodule.finrank_span_eq_finrank_span ℤ ℚ]
  let U := Submodule.span F (Set.range x)
  change _ ≤ F.degree * Module.finrank F U
  rw [show F.degree * Module.finrank F U =
    Module.finrank ℚ (U.restrictScalars ℚ) from Module.finrank_mul_finrank ℚ F U]
  exact Submodule.finrank_mono <| Submodule.span_le.mpr fun _ h ↦ Submodule.subset_span h

private abbrev divisor (σ : Scale) (δ : ℝ) (n) := 2 * modulus (σ.k n) δ

private lemma half {n} {y : F} {z z' : Qbar}
    (I : IsIntegral ℤ (y : Qbar))
    (e : divisor σ (t-s) n • (y : Qbar) = z - z')
    (hz : Exact σ F (t • Pole.H) n z) (hz' : Exact σ F (t • Pole.H) n z') :
    Exact σ F (s • Pole.H) n (y : Qbar) := by
  refine ⟨y.2, fun v ↦ ?_⟩
  by_cases h : v.IsArch; swap
  · simpa [Pole.H_inl, h] using AbsPlace.abs_le_one h I
  simp only [Pole.smul_apply, Pole.H_inl, h, ↓reduceIte, mul_one]
  let D := divisor σ (t-s) n
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < D from
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) (NeZero.pos _)))
  calc
    _ = v.abs (z - z') := by rw [← e, nsmul_eq_mul, map_mul, h.abs_natCast]
    _ ≤ v.abs z + v.abs z' := by simpa using v.abs.sub_le z 0 z'
    _ ≤ 2 * σ.rad n t := by
      simpa [two_mul, Pole.H_inl, h] using add_le_add (hz.2 v) (hz'.2 v)
    _ = 2 * σ.rad n (t-s) * σ.rad n s := by
      rw [mul_assoc, ← Scale.rad_add, sub_add_cancel]
    _ ≤ ↑D * σ.rad n s := by
      unfold D divisor
      have := σ.rad_pos n s
      push_cast
      gcongr
      exact rad_le_modulus ..

private abbrev solves (t : ℝ) (n) (x : a n → Qbar) :=
  (A.M n).mulVec x = 0 ∧ ∀ j, Exact σ F (t • Pole.H) n (x j)

private lemma reduce {n} {x : Lists I a} {r}
    (hx : ∀ i, A.solves t n (x n i)) (hr : (asCols x n).rank ≤ r) (s : ℝ) :
    ∃ y : I n → _, (∀ i, A.solves s n (y i)) ∧
      (Set.range (x n)).ncard ≤ divisor σ (t-s) n ^ (F.degree * r) * (Set.range y).ncard := by
  have hd : 0 < divisor σ (t-s) n := Nat.mul_pos (by decide) (NeZero.pos _)
  let b (i) (j) : F := ⟨_, ((hx i).2 j).1⟩
  let L := Submodule.span ℤ (Set.range b)
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range b)
  let g : L →+ (a n → Qbar) :=
    ⟨⟨fun v j ↦ v.val j, rfl⟩, fun _ _ ↦ rfl⟩
  obtain ⟨y,hy,hc⟩ := residue g (fun i ↦ ⟨b i, Submodule.subset_span ⟨_,rfl⟩⟩) hd
  refine ⟨_, ?_, le_trans hc (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd <|
    (rank_bound b).trans (Nat.mul_le_mul_left _ hr)))⟩
  intro i
  obtain ⟨k, e⟩ := hy i
  change divisor _ _ _ • g (y i) = x n i - x n k at e
  constructor
  · have : divisor σ (t-s) n • (A.M n).mulVec (g (y i)) = 0 := by
      rw [← Matrix.mulVec_smul, e, Matrix.mulVec_sub, (hx i).1, (hx k).1, sub_self]
    exact (smul_eq_zero.mp this).resolve_left hd.ne'
  intro j
  refine half (y := (y i).val j) ?_ (congrFun e j) ((hx i).2 j) ((hx k).2 j)
  refine Submodule.span_induction (p := fun v _ ↦ IsIntegral ℤ (v j : Qbar))
    ?_ ?_ ?_ ?_ (y i).2
  · rintro _ ⟨l,rfl⟩
    refine isIntegral_of_abs_le_one fun v hv ↦ ((hx l).2 j |>.2 v).trans ?_
    simp [Pole.H_inl, hv]
  · exact isIntegral_zero
  · exact fun _ _ _ _ hp hq ↦ hp.add hq
  · exact fun c _ _ hp ↦ IsIntegral.smul c hp

private lemma residue_rate (F : Level) (c : Coords σ) {δ : ℝ} (hδ : 0 ≤ δ) :
    rate σ (fun n ↦ divisor σ δ n ^ (F.degree * c.card n)) =
      ENNReal.ofReal (cap F c * δ) := by
  apply rate_of_tendsto
  have h := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.k_real).add (limit_modulus σ δ)
  rw [zero_add, posPart_of_nonneg hδ] at h
  refine ((c.tendsto.mul_const (F.degree : ℝ)).mul h).congr (fun n ↦ ?_)
  have hk : (σ.k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (σ.k_pos n).ne'
  unfold divisor
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne _))]
  field_simp

private lemma count_le (h : s ≤ t)
    {x : Lists I a}
    (hx : ∀ᶠ n in σ.f, ∀ i, A.solves t n (x n i))
    (rk : ∀ᶠ n in σ.f, (asCols x n).rank ≤ c.card n) :
    Reduced.charge (roomRead a F (t • Pole.H) I x) ≤
      ENNReal.ofReal (cap F c * (t-s) + A.k s) := by
  have hs := sub_nonneg.mpr h
  have hb : BB σ F (t • Pole.H) x :=
    Bound.of_exact (hx.mono fun _ hn _ ↦ (hn _).2 _)
  choose! y hy he using fun n ↦ (A.reduce (x := x) (n := n) (t := t) (r := c.card n) · · s)
  have hy' := (hx.and rk).mono (fun n hn ↦ hy n hn.1 hn.2)
  have hyb : BB σ F (s • Pole.H) y :=
    Bound.of_exact (hy'.mono fun _ hn _ ↦ (hn _).2 _)
  have hi : In (roomRead a F _ I y) (A.wireK s) := by
    unfold wireK feed
    rw [in_kernel_roomMap (valH _) (valH _) (A.allowed s).mb hyb]
    filter_upwards [(pairs_tendsto ..).eventually hy'] with r hr
    rw [delta, Matrix.mulVec_sub, (hr _).1, (hr _).1, sub_self]
  rw [charge_roomRead (valH _) hb, k,
    ENNReal.ofReal_add (mul_nonneg (cap_nonneg ..) hs) (size_nonneg _),
    ← residue_rate F c hs]
  refine le_trans (rate_mono ((hx.and rk).mono fun n hn ↦ he n hn.1 hn.2)) ?_
  refine (rate_mul_le ..).trans (add_le_add le_rfl ?_)
  exact (charge_roomRead (valH _) hyb).symm.le.trans hi.charge_le

/-- Grow any independent list M by columns in the kernel, of cost t,
so total rank accounts for the increment in capacity from s to t.
This does *not* require M to have come from the kernel. -/
public theorem increment (h : s ≤ t) {M : Mat c a} (hi : Inj σ M) :
    ∃ (b : Coords σ) (N : Mat b a),
      Allowed σ F t N ∧
      (∀ᶠ n in σ.f, A.M n * N n = 0) ∧
      Inj σ (cols M N) ∧
      A.k t - A.k s ≤ cap F (pair c b) * (t-s) := by
  obtain ⟨J,z,hz,hq⟩ := exists_charge (A.wireK t)
  obtain ⟨x,rfl,hx⟩ := A.centered J z hz
  have he := hx.mono fun _ hn i ↦ (hn i).2
  obtain ⟨b,f,hj,rk⟩ := hi.extend (asCols x)
  refine ⟨b,_,?_,?_,hj,?_⟩
  · exact (asCols_allowed he).of_entries (.of_forall fun n i j ↦ .inr ⟨i,f n j,rfl⟩)
  · filter_upwards [hx] with n hn
    ext i j
    exact congrFun (hn (f n j)).1 i
  · have hc := A.count_le h hx rk
    rw [hq] at hc
    exact sub_le_iff_le_add.mpr ((ENNReal.ofReal_le_ofReal_iff <| add_nonneg
      (mul_nonneg (cap_nonneg ..) (sub_nonneg.mpr h)) (size_nonneg _)).mp hc)

end BSD.P2.Primary.Test

end OAI.NumberTheory.BirchSwinnertonDyer
