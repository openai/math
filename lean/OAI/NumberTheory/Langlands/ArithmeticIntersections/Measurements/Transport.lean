module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
# Transport of profiles in a vertical spectrum

Across two times, use a sufficiently far-out ghost stage to test
depth after projecting. Construct coordinates by exact ghost polynomials:
this can be done within the transport relation subalgebra, and support
properties follow by triangularity. Then the untilt secant law transmits
bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open DigitRing MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace DigitRing

variable {p : ℕ} [Fact p.Prime]

lemma unitP {A : Type*} [CommRing A] [Algebra (Cp p) A] : IsUnit (p : A) := by
  rw [← map_natCast (algebraMap (Cp p) A)]
  exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).map _

def ExactGhost (p : ℕ) {A : Type*} [CommRing A] (z g : ℕ → A) : Prop :=
  ∀ i, g i = ∑ j ∈ Finset.range (i+1), (p : A)^j * z j ^ (p ^ (i-j))

lemma exists_exactGhost (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (Cp p) A]
    (g : ℕ → A) : ∃ z, ExactGhost p z g := by
  let : Invertible (p : A) := unitP.invertible
  obtain ⟨x,rfl⟩ := (WittVector.ghostEquiv p A).surjective g
  refine ⟨x.coeff, fun i => ?_⟩
  change WittVector.ghostComponent i x = _
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]

omit [Fact p.Prime] in
lemma ExactGhost.map {A B : Type*} [CommRing A] [CommRing B] {z g : ℕ → A}
    (h : ExactGhost p z g) (f : A →+* B) : ExactGhost p (f ∘ z) (f ∘ g) := by
  intro i
  simp [h i]

omit [Fact p.Prime] in
lemma ExactGhost.test {A : Type*} [NormedCommRing A] {z g : ℕ → A}
    (h : ExactGhost p z g) (k : ℕ) : GhostTest p k z g := by
  intro i _
  rw [h i, sub_self]
  simp [Grade, Real.exp_nonneg]

variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma ExactGhost.on {A : Type*} [CommRing A] {z g : ℕ → A}
    (h : ExactGhost p z g) (hp : IsUnit (p : A))
    {P : CellCuts E A} {c : Cell E} {m : ℤ}
    (hg : ∀ i : ℕ, P.On (c.dilate ((p : ℝ)^((i : ℤ)-m))) (g i)) (i : ℕ) :
    P.On (c.dilate ((p : ℝ)^((i : ℤ)-m))) (z i) := by
  have pp := (Fact.out : p.Prime).pos
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hi : P.On (c.dilate ((p : ℝ)^((i : ℤ)-m))) ((p : A)^i * z i) := by
      have he := h i
      rw [Finset.sum_range_succ, tsub_self, pow_zero, pow_one] at he
      rw [eq_sub_of_add_eq' he.symm]
      refine (hg i).sub (CellCuts.on_sum fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have he' : (i : ℤ) - m = ↑(i-j : ℕ) + (j - m) := by omega
      rw [he', zpow_add₀ (by positivity), zpow_natCast, ← Nat.cast_pow,
        Cell.dilate_mul, ← Nat.cast_pow]
      exact ((ih j hj).pow_dilate (pow_pos pp _)).natCast_mul _
    apply (hp.pow i).mul_right_inj.mp
    simpa only [CellCuts.On, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul] using hi

end DigitRing

namespace DigitRing

/-- Any bounded test thresholds can be read at a late enough stage. -/
lemma exists_stage (p : ℕ) [Fact p.Prime] (k : ℕ) (b : ℝ) :
    ∃ m : ℕ, ∀ i : ℕ, i < k → (p : ℝ)^((i : ℤ)-m) * b ≤ Real.log p := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨j,hj⟩ := exists_smaller_zpow_mul (a := max b 0) hp (Real.log_pos hp)
  refine ⟨((k : ℤ) - j).toNat, fun i hi => le_trans ?_ hj.le⟩
  have hz := zero_lt_one.trans hp
  exact (mul_le_mul_of_nonneg_left (le_max_left b 0) (zpow_pos hz _).le).trans <|
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp.le (by omega)) (le_max_right ..)

end DigitRing

namespace Spectrum

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)
variable {s t : ℝ} {a : Apt N}

private def graph : Subalgebra (Cp p) (S.A s × S.A t) where
  carrier := {z | S.rel z.1 z.2}
  add_mem' := S.rel_add
  mul_mem' := S.rel_mul
  algebraMap_mem' := S.rel_scalar s t

private lemma pair_exact {g : ℕ → S.A s} {g' : ℕ → S.A t}
    (h : ∀ i, S.rel (g i) (g' i)) :
    ∃ z z', ExactGhost p z g ∧ ExactGhost p z' g' ∧ ∀ i, S.rel (z i) (z' i) := by
  let G : Subalgebra (Cp p) (S.A s × S.A t) := S.graph
  let f := (RingHom.fst (S.A s) (S.A t)).comp G.val.toRingHom
  let f' := (RingHom.snd (S.A s) (S.A t)).comp G.val.toRingHom
  obtain ⟨z,hz⟩ := exists_exactGhost p (fun i => (⟨(g i,g' i), h i⟩ : G))
  exact ⟨_, _, hz.map f, hz.map f', fun i => (z i).property⟩

private lemma compact_dilate {c : Cell Plane} (hc : c.CompactVert)
    {r : ℝ} (hr : 0 < r) : (c.dilate r).CompactVert := by
  obtain ⟨b,hb⟩ := hc
  refine ⟨r*b, fun z hz => ?_⟩
  have h := hb _ (Cell.mem_dilate.mp hz)
  rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr] at h
  exact h

variable [DigitRing.Laws p (S.A s)] [DigitRing.Laws p (S.A t)]
  [(S.cutData s a).CutsLaws] [(S.cutData t a).CutsLaws]
variable {x : DigitRing p (S.A s)} {y : DigitRing p (S.A t)}

lemma depth_proj_transport (h : S.digitRel a x y) (k : ℕ)
    {c : Cell Plane} (hc : c.CompactVert)
    {b b' : ℝ} (hle : ∀ q ∈ c, b' ≤ b - (t-s)*q.im)
    (hx : ENNReal.ofReal b ≤ depth k ((S.digitCuts s a).proj c x)) :
    ENNReal.ofReal b' ≤ depth k ((S.digitCuts t a).proj c y) := by
  obtain ⟨m,hm⟩ := exists_stage p k (max b b')
  let g (i : ℕ) := ghost ((i : ℤ)-m) ((S.digitCuts s a).proj c x)
  let g' (i : ℕ) := ghost ((i : ℤ)-m) ((S.digitCuts t a).proj c y)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hg (i) : S.rel (g i) (g' i) := by
    unfold g g'
    rw [(S.cutData s a).ghost_proj, (S.cutData t a).ghost_proj]
    exact h _ _ (compact_dilate hc (zpow_pos hp _))
  obtain ⟨z,z',hz,hz',hr⟩ := pair_exact S hg
  have on (i : ℕ) : (S.cuts s a).On (c.dilate ((p : ℝ)^((i : ℤ)-m))) (z i) := by
    refine hz.on unitP (fun j => ?_) i
    unfold g
    rw [(S.cutData s a).ghost_proj]
    exact (S.cuts s a).on_proj ..
  have on' (i : ℕ) : (S.cuts t a).On (c.dilate ((p : ℝ)^((i : ℤ)-m))) (z' i) := by
    refine hz'.on unitP (fun j => ?_) i
    unfold g'
    rw [(S.cutData t a).ghost_proj]
    exact (S.cuts t a).on_proj ..
  have cap {d} (hd : d ≤ max b b') (i : ℕ) (hi : i < k) :=
    (mul_le_mul_of_nonneg_left hd (zpow_pos hp _).le).trans (hm i hi)
  rw [depth_ghostTest (cap (le_max_left ..)) (hz.test k)] at hx
  rw [depth_ghostTest (cap (le_max_right ..)) (hz'.test k)]
  intro i hi
  have pos := zpow_pos hp ((i : ℤ)-m)
  rw [← (on' i).proj_eq]
  refine S.secant (hr i) a (compact_dilate hc pos)
    (r := (p : ℝ)^((i : ℤ)-m) * b) ?_ (by rw [(on i).proj_eq]; exact hx i hi)
  intro q hq
  have hq' := mul_le_mul_of_nonneg_left (hle _ (Cell.mem_dilate.mp hq)) pos.le
  rw [Complex.smul_im, smul_eq_mul, mul_sub, mul_left_comm _ (t-s),
    mul_inv_cancel_left₀ pos.ne'] at hq'
  exact hq'

open Topology

lemma profile_transport (h : S.digitRel a x y) (k : ℕ) (q : Plane) (b : ℝ)
    (hx : ENNReal.ofReal b ≤ S.digitProfile a k x q) :
    ENNReal.ofReal (b - (t-s)*q.im) ≤ S.digitProfile a k y q := by
  refine ofReal_le_by_lt fun b' _ hb' => ?_
  obtain ⟨d,hd,hdb⟩ := exists_between (lt_sub_iff_add_lt.mp hb')
  obtain ⟨c,hc,dep⟩ : ∃ c : Cell Plane, q ∈ c ∧
      ENNReal.ofReal d ≤ depth k ((S.digitCuts s a).proj c x) := by
    by_cases hlo : d ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hlo]
      exact ⟨⊤, Cell.mem_top _, bot_le⟩
    obtain ⟨c,hc,dep⟩ := (S.cutData s a).lt_digitProfile_iff.mp
      (ofReal_lt_by_le (not_le.mp hlo).le hdb hx)
    exact ⟨_, hc, dep.le⟩
  have hn : ∀ᶠ z : Plane in 𝓝 q, b' < d - (t-s)*z.im :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (lt_sub_iff_add_lt.mpr hd)
  have hn' : ∀ᶠ z : Plane in 𝓝 q, |z.im| < |q.im| + 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (lt_add_one |q.im|)
  obtain ⟨e,he,es⟩ := Cell.exists_mem_subset (hn.and hn')
  refine le_trans ?_ ((S.cutData t a).depth_le_digitProfile _ _ (Cell.mem_inf.mpr ⟨hc,he⟩))
  exact S.depth_proj_transport h k (c := c ⊓ e) ⟨_, fun _ hz => (es hz.2).2.le⟩
    (fun _ hz => (es hz.2).1.le)
    (dep.trans ((S.cutData s a).depth_digitProj_mono _ inf_le_left x))

lemma profile_transport_iff (h : S.digitRel a x y) (k : ℕ) (q : Plane) (b : ℝ) :
    ENNReal.ofReal b ≤ S.digitProfile a k x q ↔
      ENNReal.ofReal (b - (t-s)*q.im) ≤ S.digitProfile a k y q := by
  have h' : S.digitRel a y x := fun i c hc => S.rel_symm (h i c hc)
  refine ⟨S.profile_transport h k q b, fun hy => ?_⟩
  have := S.profile_transport h' k q _ hy
  rwa [show b - (t-s)*q.im - (s-t)*q.im = b by ring] at this

end Spectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
