module

public import OAI.NumberTheory.BSD.C07.Trial.EulerBridge
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C06.Poly.TestAPI
import OAI.NumberTheory.BSD.C07.Trial.Euler.Contract
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
Assemble EulerBridge.

* Diagonal cut-volume hypotheses imply positivity and split or pair
  polynomial values.
* Infusion identities for probes over arbitrary regular base F: split
  diagonal hypothesis now from XP; apply the same expansion on a tail,
  then extend over whole scope.
* Apply Contract using probe API.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.EulerProof

open ShaFiniteness Stage HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen
open RankCircuits.EC (Geo)
open EP MeasureTheory

lemma cs {P : Poly} {W : Width} (h : P.Nonneg W) : CS P W := by
  intro x y hx hy
  exact h.e_sq_le x y

/-! ## Converting diagonal hypotheses -/

lemma frac_cream (d : Dial) (g : Option ℝ) {i j : ℚ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (z : ℝ × ℝ) :
    cream d g i j z =
      ((d.a + i) * (d.c + j)) * d.frac g (d.a + i) (d.c + j) z := by
  have ha := add_pos_of_pos_of_nonneg d.a_pos (Rat.cast_nonneg.mpr hi)
  have hc := add_pos_of_pos_of_nonneg d.c_pos (Rat.cast_nonneg.mpr hj)
  cases g with
  | none => rw [Dial.frac, Option.elim_none, mul_one]; rfl
  | some e =>
    rw [cream_some, Dial.D, Dial.frac, Option.elim_some, diagFrac, harm, div_div_eq_mul_div]
    field_simp
    ring

lemma diag_add (r : Rig) (d : Dial) (i j : ℚ) :
    r.diag d.a d.c + r.diag i j = r.diag (↑(d.aq+i)) (↑(d.cq+j)) := by
  simp only [Rig.diag, Dial.a, Dial.c, Rat.cast_add, add_smul]
  abel

section
variable [EulerAPI] {E : Geo} {C : Stage} {s : Scope}
variable {F : LexMod (widthChart E s) C} {X : F.Cut} {W : Width}

lemma vol_len (hF : F.Good W) (hX : X.Good W) :
    (F.volEuler - X.sub.volEuler) W = len (OrderDual.toDual (X.eval W)) := by
  rw [Poly.sub_apply, F.volEuler_eval hF, X.sub.volEuler_eval hX, X.sub_eval_vol]
  rfl

lemma vol_nonneg (hF : F.Good W) (hX : X.Good W) :
    (F.volEuler - X.sub.volEuler).Nonneg W := by
  apply X.incl.volEuler_mono hX hF
  intros
  rw [X.incl_eval]
  exact Subtype.val_injective

lemma steep_single
    {r : Rig} {d : Dial} {g : Option ℝ} {μ : Measure (ℝ × ℝ)}
    (hdiag : ∀ (a c x y : ℚ), d.aq ≤ a → d.cq ≤ c → 0 < x → 0 < y →
      let W := r.diag a c + r.tip x y
      F.Good W ∧ X.Good W ∧
      len (OrderDual.toDual (X.eval W)) =
        ((a:ℝ) / d.a * c * ((x:ℝ)+y)) * ∫ z, d.frac g a c z ∂μ) :
    Steep r (F.volEuler - X.sub.volEuler) (r.diag d.a d.c)
      (fun i j => d.a⁻¹ * ∫ z, cream d g i j z ∂μ) := by
  intro i j x y hi hj hx hy
  obtain ⟨hF, hX, h⟩ := hdiag (d.aq + i) (d.cq + j) x y
    (le_add_of_nonneg_right hi) (le_add_of_nonneg_right hj) hx hy
  rw [loc, diag_add]
  refine ⟨cs (vol_nonneg hF hX), ?_⟩
  rw [vol_len hF hX, h, Rat.cast_add, Rat.cast_add]
  simp_rw [frac_cream d g hi hj, integral_const_mul, Dial.a, Dial.c]
  ring

lemma twoLaw {r r' : Rig} {d d' : Dial} {e e' K : ℝ} {B : Box}
    (hdiag : ∀ (a c a' c' : ℚ), d.aq ≤ a → d.cq ≤ c → d'.aq ≤ a' → d'.cq ≤ c' →
      let W := r.diag a c + r'.diag a' c'
      F.Good W ∧ X.Good W ∧
      len (OrderDual.toDual (X.eval W)) =
        (K * a * a' * c * c') * ∫ z, diagFrac a c d.ell e z * diagFrac a' c' d'.ell e' z ∂B.vol) :
    TwoLaw B.vol K (F.volEuler - X.sub.volEuler)
      (r.diag d.a d.c + r'.diag d'.a d'.c) r r' d d' e e' where
  hm := integrable_of_box B.ae_vol
  diag := by
    intro i j i' j' hi hj hi' hj'
    obtain ⟨hF, hX, h⟩ := hdiag _ _ _ _
      (le_add_of_nonneg_right hi) (le_add_of_nonneg_right hj)
      (le_add_of_nonneg_right hi') (le_add_of_nonneg_right hj')
    rw [add_right_comm (r.diag ..), diag_add, add_assoc, diag_add, vol_len hF hX, h]
    simp_rw [frac_cream d e hi hj, frac_cream d' e' hi' hj', Dial.frac,
      Option.elim_some, mul_mul_mul_comm _ (diagFrac _ _ _ _ _) _ (diagFrac _ _ _ _ _),
      integral_const_mul, Rat.cast_add, Dial.a, Dial.c]
    ring

end

/-! ## Getting infusion on a whole scope from one nonnegative base -/

section
open scoped ComplexOrder
open Filter

variable {s : Scope} {r : Rig} {W : Width}

lemma le_loc {i j x y : ℚ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    W ≤ loc r W i j x y :=
  le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (add_nonneg
      (smul_nonneg (Rat.cast_nonneg.mpr hi) (FMat.outer_nonneg _))
      (smul_nonneg (Rat.cast_nonneg.mpr hj) (FMat.outer_nonneg _))))
    (add_nonneg
      (smul_nonneg (Rat.cast_nonneg.mpr hx) (FMat.outer_nonneg _))
      (smul_nonneg (Rat.cast_nonneg.mpr hy) (FMat.outer_nonneg _)))

lemma infuse_of_split {P Q T : Poly}
    (hr : r.base ⊆ s) (hs : Split s r.probe Q P T)
    (ht : ∀ x y : ℝ, T (r.tip x y) = x + y)
    (hW : GoodWidthIn s W) (hn : Q.Nonneg W) :
    Infuse s r P Q := by
  intro d σ _ hv
  refine EP.agree_of_tail ?_ hv
  filter_upwards [eventually_goodWidthIn s, eventually_ge hW] with V hV hWV
  have h : Steep r Q V (fun i j => P (V + r.diag i j)) := by
    intro i j x y hi hj hx hy
    refine ⟨cs (hn.mono (hWV.trans (le_loc hi hj hx.le hy.le))), ?_⟩
    rw [loc, hs (hV.2.add ((r.diag_in ..).mono hr)) (r.tip_in ..), ht]
  rw [shift_apply', h.leg, draught, Poly.sub_apply, Poly.smul_apply, brew_apply]

lemma infused_of_xp {τ P : Family} (xp : XP τ s P)
    (hW : GoodWidthIn s W) (hn : ∀ {T}, EP.OK Set.univ s T → (P T).Nonneg W) :
    Infused s P := by
  intro U hU r hr hfresh q
  have ht : EP.OK Set.univ (s ∪ axes U) {r.test q} :=
    ok_singleton.mpr ⟨hfresh, .univ _⟩
  obtain ⟨hut,hd⟩ := ok_union_adjoin.mpr ⟨hU,ht⟩
  have hs := xp.split hut hd
  rw [axes_singleton, Rig.test_scope] at hs
  exact infuse_of_split (hr.trans Finset.subset_union_left) hs
    (xp.qt.single _).diag (hW.mono Finset.subset_union_left) (hn hut)

end

lemma probes_infused [Probes.API]
    {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {P : Probes E C} {k : C.KLin Kalg} (hP : P.Good k)
    {s : Scope} {F : LexMod (widthChart E s) C} (hF : F.Regular k) :
    Infused s (P.xp k F) := by
  obtain ⟨W,h⟩ := hF.2
  exact infused_of_xp (hP.api.xp_ok hF) h.valid (hP.api.xp_nonneg hF.1 h)

/-! ## Assembly -/

public theorem eulerBridge [EulerAPI] [TestAPI] [Probes.API] : EulerBridge where
  single _ _ _ _ _ hint hdiag := EulerProof.single hint (steep_single hdiag)
  cal := by
    intro E C _ _ _ P k s F X r d hs hP hF hX q
    have hi : Infused s (P.xp k F - P.xp k X.sub) :=
      Infused.sub (probes_infused hP hF) (probes_infused hP hX)
    have he (t : Test) (ht : Disjoint s t.scope) :
        P.read F t - P.read X.sub t = (P.xp k F - P.xp k X.sub) {t} := by
      rw [Pi.sub_apply, hP.api.xp_singleton hF ht, hP.api.xp_singleton hX ht]
    simp_rw [he (r.test q) (hs.symm ▸ r.disj)]
    have read := (hP.api.reads hF 0).sub (hP.api.reads hX 0)
    exact Infused.cal hi hs (read.congr he) d q
  pair := by
    intro E C _ _ _ P k s F X r r' d d' e e' K B hs hd hP hF hX hdiag hmix
    have b := Beds.of_disjoint hs hd
    have hi : Infused s (P.xp k F - P.xp k X.sub) :=
      Infused.sub (probes_infused hP hF) (probes_infused hP hX)
    have xp := (hP.api.xp_ok hF).sub_family (hP.api.xp_ok hX)
    apply b.pair hi xp (((r.diag_in ..).mono b.sub).add ((r'.diag_in ..).mono b.sub'))
    · rw [Pi.sub_apply, hP.api.xp_empty hF, hP.api.xp_empty hX]
      exact hmix
    · rw [Pi.sub_apply, hP.api.xp_empty hF, hP.api.xp_empty hX]
      exact twoLaw hdiag

end OAI.NumberTheory.BSD.C07.Trial.EulerProof
