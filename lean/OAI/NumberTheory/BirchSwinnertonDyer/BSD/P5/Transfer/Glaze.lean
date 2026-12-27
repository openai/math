module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Singe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Defect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic

/-!
# Loss across activation

Use the critical rank comparison. It suffices that this loss is
negligible on Trim probes. But we want a reserve at the horizon
alone, not the working size; we can set it high enough to activate
the comparison whenever needed.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 OpenPort Invariant Wide _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log Panel Counter

variable {I J : Type} {C : Context} {u : I → ℝ}
    {d : I → Port} {r : Lin u (reach d)}
    {X : I → Braid C} {K : ℝ} {H : Cut u}
    {v : (sea d r).Channel} {x : Caps (sea d r)}
    {k j k' j' : Cut u}

lemma expLin_prod {u : I → ℝ} {J : Type} {s : I → Finset J}
    (size : Lin u (fun i => (s i).card))
    {f : I → J → ℝ} (M : ℝ) (h : ∀ i j, j ∈ s i → |f i j| ≤ M) :
    ExpLin u (fun i => ∏ j ∈ s i, f i j) := by
  refine (size.mul_const M).exp.of_le' fun i => ?_
  rw [Finset.abs_prod,Real.exp_nat_mul,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ e =>
    (h _ _ e).trans (by linarith [Real.add_one_le_exp M]))

lemma flat_pre {u : I → ℝ} {a b} (m : ExpLin u a) (h : Flat u b) : Flat u (fun i => a i * b i) :=
  (h.mul_expLin m).of_le fun _ => by rw [mul_comm]

lemma prodDiff {J : Type} (s : Finset J) (f g : J → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ i ∈ s, |f i - g i| ≤ d) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ d * ∏ i ∈ s, (|f i|+|g i|+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    refine (abs_sub_le _ (g i * (∏ i ∈ s, f i)) _).trans ?_
    rw [← sub_mul,abs_mul,← mul_sub,abs_mul]
    let z := ∏ i ∈ s, (|f i|+|g i|+1)
    have hz : |∏ i ∈ s, f i| ≤ z := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => by
        linarith [abs_nonneg (g j)])
    refine (add_le_add
      (mul_le_mul (h i (Finset.mem_insert_self ..)) hz (abs_nonneg _) hd)
      (mul_le_mul_of_nonneg_left (ih fun j m => h j (Finset.mem_insert_of_mem m)) (abs_nonneg _))).trans ?_
    linarith only [mul_nonneg (mul_nonneg hd (abs_nonneg (f i))) ((abs_nonneg _).trans hz)]

namespace Polished

variable {Y : I → Ribbon} (p : Polished C u u Y)

@[reducible] def mass (X : I → Ribbon) (i j) := ((X i).star.spoke j).mass

def product (C : Context) (X : I → Ribbon) (δ : I → ℝ) (i) :=
  (∏ j ∈ (X i).leaves, (mass X i j + δ i) / C.R.b)
    - ∏ j ∈ (X i).leaves, mass X i j / C.R.b

include p in
lemma flat {δ} (h : Flat u δ) : Flat u (product C Y δ) := by
  let b := C.R.b
  have hb : 0 < b := C.R.b_pos
  obtain ⟨M,m⟩ := p.mass_bound
  obtain ⟨D,hD⟩ := h.bounded
  let f i j := (mass Y i j + δ i) / b
  let g i j := mass Y i j / b
  have diff i j : |f i j - g i j| ≤ |δ i| * b⁻¹ := by
    rw [← div_eq_mul_inv]
    unfold f g
    rw [← sub_div,add_sub_cancel_left,abs_div,abs_of_pos hb]

  have t := expLin_prod (f:=fun i j => |f i j| + |g i j| + 1)
    p.toSkinny.leaves_card ((M+D)/b+M/b+1) (fun i j hj => by
      have z : |mass Y i j| ≤ M := by
        rw [abs_of_nonneg (Spoke.mass_nonneg _)]
        exact m _ _ hj
      rw [abs_of_nonneg (by positivity)]
      unfold f g
      rw [abs_div,abs_div,abs_of_pos hb]
      have r := (abs_add_le _ _).trans (add_le_add z (hD i))
      gcongr)
  exact ((h.abs.mul_expLin (.const _ b⁻¹)).mul_expLin t).of_le fun i =>
    (prodDiff (Y i).leaves (f i) (g i) _ (by positivity) (fun j _ => diff i j)).trans
      (le_abs_self _)

end Polished

namespace Bright

variable (b : Bright d u X)
include b

lemma nominal' (i j) (e : j ∉ (fibers X i).star.face) : (fibers X i).base j = C.R.ref :=
  b.polished.nominal i j fun h => e ((fibers X i).mem_leaves.mp h).1

lemma wick : Wick d X :=
  ⟨b.firm,b.polished.critical⟩

lemma linen : Linen C u (bolt (fibers X)) := by
  refine ⟨b.polished.toSkinny.keep _,?_,fun i => b.polished.nominal _ _ (by simp [Ribbon.leaves])⟩
  exact fun i => Ribbon.face_rectangle _

end Bright

@[reducible] def robed (X : I → Braid C) (w : Wrd Unit) (i : I) : Braid C :=
  ⟨_, (X i).valid.tag w⟩

lemma Wick.robes (p : Wick d X) (w : Wrd Unit) : Wick d (robed X w) :=
  ⟨p.whole.tag (.const ..),p.critical⟩

def puff (X : Ribbon) (z : ℝ) :=
  X.reset .two (X.inflated (fun _ => z))

def swollen (C : Context) (X : Ribbon) (z : ℝ) :=
  (puff X z).ceil C + ∑ _ ∈ X.leaves, z

/-- Reserve high enough on both sides of activation. -/
structure Wall (K : ℝ) {d : I → Port} {X : I → Braid C}
    (p : Wick d X) (H : I → ℤ) : Prop where
  start : Roomy K p.sheet H
  stop : Roomy K X H
  loss : ∃ δ, Flat (reach d) δ ∧
    (∀ i, (fibers X i).Funds (fun _ => δ i) (fun _ => δ i)) ∧
    ∀ i, swollen C (fibers X i) (δ i) ≤ H i

lemma Roomy.comp {H : I → ℤ} (w : Roomy K X H) (e : J → I) :
    Roomy K (X ∘ e) (H ∘ e) :=
  ⟨fun _ => w.top _,fun _ => w.bot _,fun _ => w.girth _,w.pos⟩

lemma Wick.comp (p : Wick d X) (e : J → I) :
    Wick (d ∘ e) (X ∘ e) :=
  ⟨p.whole.comp e,fun _ => p.critical _⟩

lemma Wall.comp {p : Wick d X} {H : I → ℤ} (h : Wall K p H) (e : J → I) :
    Wall K (p.comp e) (H ∘ e) :=
  let ⟨_,a,b,c⟩ := h.loss
  ⟨h.start.comp e,h.stop.comp e,_,a.comp e,fun _ => b _,fun _ => c _⟩

open Filter

lemma pastTop {u : I → ℝ} {z} (h : ExpLin u z) :
    ∀ᶠ H : Cut u in atTop, ∀ i, z i ≤ (H i : ℝ) :=
  (eventually_ge_atTop (Cut.ceil h)).mono (fun _ le i =>
    (Int.le_ceil _).trans (Int.cast_le.mpr (le i)))

instance Cut.directed {u : I → ℝ} : IsDirectedOrder (Cut u) :=
  ⟨fun a b => ⟨max a b,fun _ => le_max_left ..,fun _ => le_max_right ..⟩⟩

instance Cut.nonempty {u : I → ℝ} : Nonempty (Cut u) := ⟨0⟩

lemma Firm.roomy (p : Firm d X) (pos : 0 ≤ K) :
    ∀ᶠ H : Cut (reach d) in atTop, Roomy K X H := by
  filter_upwards [pastTop p.ceil,pastTop p.floor.neg,
    pastTop (ExpLin.const (reach d) (K + |C.R.b|))] with H a b c
  exact ⟨a,fun i => neg_le.mp (b i),c,pos⟩

lemma Firm.swollen (p : Firm d X) {δ} (m : Flat (reach d) δ) :
    ExpLin (reach d) (fun i => swollen C (fibers X i) (δ i)) := by
  have t : Ribbon.Ctrl C (reach d) (fun i => puff (fibers X i) (δ i)) := by
    refine p.reset_of (.const ..) ?_ (fun i => (fibers X i).inflated_outside)
    have g := p.toGeo.widths
    refine (g.abs.add (m.lin.expLin.comp Prod.fst).abs).of_le' (fun i => ?_)
    by_cases h : i.2 ∈ (fibers X i.1).leaves
    · rw [(fibers X _).inflated_leaf h]; exact abs_add_le ..
    · rw [(fibers X _).inflated_off h]; exact le_add_of_nonneg_right (abs_nonneg _)
  simp only [Transfer.swollen,Finset.sum_const,nsmul_eq_mul]
  exact t.ceil.add (p.leaves_card.expLin.mul m.lin.expLin)

private lemma Firm.dim (p : Firm d X) (i) :
    ((p.sonar r).secObj x i).obj.dim =
      2 * ((fibers X i).wide C).dimE (x.pole i) := by
  rw [Wide.dimE,C.R.rankA_proj]
  exact Ban.dim_complex

variable (b : Bright d u X) (w : Wrd Unit)

lemma Bright.wall (pos : 0 ≤ K) :
    ∀ᶠ H : Cut (reach d) in atTop, Wall K (b.wick.robes w) H := by
  obtain ⟨_,m,_,f⟩ := b.polished.loss
  let p := b.wick.robes w
  filter_upwards [p.firm.roomy pos,p.whole.roomy pos,pastTop (p.whole.swollen m)] with H h k s
  exact ⟨h,k,_,m,f,s⟩

set_option backward.isDefEq.respectTransparency true in
lemma Wall.protect (wall : Wall K (b.wick.robes w) H) :
    (b.wick.robes w).Mild b.lin H := by
  intro x t J e trim
  let p := b.wick.robes w
  obtain ⟨δ,m,f,s⟩ := wall.loss
  have loss := ((b.polished.comp e).mono trim).flat (m.comp e)
  have size := ((x.degree_bound.sub (p.firm.floor.mono b.lin)).comp e).mono trim
  refine ⟨_,fun i => ?_,flat_pre (.const _ 2) (flat_pre
    ((ExpLin.const _ (Fintype.card w.ι / C.R.b)).mul size) loss)⟩
  simp only [Function.comp_apply,p.whole.dim,p.firm.dim,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact sub_le_iff_le_add'.mpr
    ((p.whole.valid (e i)).dimE_critical_le (p.critical _) (b.nominal' _)
      (f _) ((wall.stop.tall t).high _) ((s _).trans (t _)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
