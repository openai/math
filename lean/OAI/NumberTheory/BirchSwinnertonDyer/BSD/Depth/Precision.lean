module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Literal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-! # Precision with propagation

We work modulo a weight, typically a negative precision `-T`, for
families of arrows in `PropCat`. We show the necessary matrix-pricing
rules follow from the propagation theorem: an arrow of weight zero
whose entries have weight `-T` already has that weight *as propagator*
(for moderate T; enlarge the propagation budget). This packages
tail estimates in precision computations with matrix products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

open CategoryTheory BSD.Bound BSD.P3.Vol DSeq

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {I : Type} {u w z : I → ℝ} {X Y Z : I → DSeq C}
  {f g k : ∀ i, (X i).prop ⟶ (Y i).prop}

def Costing (u w : I → ℝ) (f : ∀ i, (X i).prop ⟶ (Y i).prop) : Prop :=
  ∃ l, PWt u l w fun i => (f i).mat

namespace Costing

lemma const {X Y : DSeq C} (u : I → ℝ) (f : X.prop ⟶ Y.prop) :
    Costing u 0 (fun _ => f) :=
  let ⟨_,b⟩ := f.pbound
  ⟨_, b.pconst u⟩

lemma congr (h : Costing u w f) (e : ∀ i, f i = g i) : Costing u w g :=
  funext e ▸ h

lemma add (h : Costing u w f) (k : Costing u w g) :
    Costing u w (fun i => f i + g i) :=
  ⟨_, h.choose_spec.add_sup k.choose_spec⟩

lemma neg (h : Costing u w f) : Costing u w (fun i => -f i) :=
  ⟨_, h.choose_spec.neg⟩

lemma sub (h : Costing u w f) (k : Costing u w g) :
    Costing u w (fun i => f i - g i) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma comp {e : ∀ i, (Y i).prop ⟶ (Z i).prop}
    (h : Costing u w f) (k : Costing u z e) :
    Costing u (w+z) (fun i => f i ≫ e i) :=
  ⟨_, h.choose_spec.comp k.choose_spec⟩

lemma post {e : ∀ i, (Y i).prop ⟶ (Z i).prop}
    (h : Costing u w f) (k : Costing u 0 e) :
    Costing u w (fun i => f i ≫ e i) := by simpa using h.comp k

lemma entry (h : Costing u w f) {x : ∀ i, (X i).ι} {y : ∀ i, (Y i).ι}
    (mx : Moderate u fun i => (X i).d (x i))
    (my : Moderate u fun i => (Y i).d (y i)) :
    Weight u w (fun i => f i (y i) (x i)) :=
  (h.choose_spec.entry y x my mx).weight.of_le
    (fun _ => add_le_of_nonpos_right (Label.phi_nonpos ..))

private lemma ell_log {a : I → ℝ} (ma : Moderate u a) :
    Poly u (fun i => Real.log (1 + |a i|)) :=
  ma.ell

private abbrev relax (w : ℝ) (l : Label) : Label :=
  {l with K := l.K * (1+|w|), pos := mul_pos l.pos (by positivity)}

private lemma relax_phi (w : ℝ) (l : Label) (x y : ℝ) :
    min w (0 + l.phi x y) ≤ w + (relax w l).phi x y + 1 := by
  have eq : (relax w l).phi x y = l.phi x y / (1 + |w|) := by
    simp only [Label.phi, Label.s, neg_div, div_div]
  rw [zero_add,eq, ← sub_le_iff_le_add, ← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  have a := min_le_left w (l.phi x y)
  have b := min_le_right w (l.phi x y)
  nlinarith [neg_le_abs w, mul_le_mul_of_nonneg_right a (abs_nonneg w)]

private lemma min_cost {A B : I → C} {a : ∀ i, A i ⟶ B i}
    (h : Weight u w a) (k : Weight u z a) :
    Weight u (fun i => min (w i) (z i)) a :=
  ScaledWeight.cases (fun i => w i ≤ z i)
    ((h.reindex Subtype.val).of_le fun i => (min_eq_left i.property).ge)
    ((k.reindex Subtype.val).of_le fun i => (min_eq_right (le_of_not_ge i.property)).ge)

lemma of_entries (hf : Costing u 0 f) (mw : Moderate u w)
    (h : Weight (Entry.param u) (fun p => w p.i)
      (fun p : MEntry X Y => f p.i p.y p.x)) :
    Costing u w f := by
  obtain ⟨l,hf⟩ := hf
  refine ⟨fun i => relax (w i) (l i),hf.source,hf.target,?_,?_⟩
  · refine ⟨hf.regular.a,hf.regular.b,(hf.regular.logK.add (ell_log mw)).congr fun i => ?_⟩
    exact (Real.log_mul (l i).pos.ne' (by positivity)).symm
  · exact (min_cost h hf.entries.weight).of_le_add (Poly.const _ 1) fun _ => relax_phi ..

lemma of_drop {e : ∀ i, X i ⟶ Y i} (h : DSeq.Tame (tameSys C) u e)
    (mw : Moderate u w) (d : ∀ i, (e i).Drop (w i))
    {p : ∀ i, PActs (e i)} :
    Costing u 0 (fun i => (p i).arrow) := by
  have K (i) : 0 < 1 + |w i| := by positivity
  refine ⟨_, h.pwt_drop_K (.const _ 1) K ⟨.const _ 0,.const _ 0,ell_log mw⟩ ?_⟩
  intro i y x nz
  have := d i nz
  linarith [le_abs_self (w i)]

lemma core {A B : I → C}
    {f : ∀ i, (DSeq.core (A i)).prop ⟶ (DSeq.core (B i)).prop}
    (h : Weight u w (fun i => f i () ())) :
    Costing u w f := by
  refine ⟨fun _ => Label.basic, ?_,?_,.const ..,?_⟩
  · exact Format.const ..
  · exact Format.const ..
  · apply of_weight
    refine ((h.reindex Entry.i).mono (Entry.poly u)).of_le fun e => ?_
    change _ ≤ _ + Label.basic.phi ↑(0:ℤ) ↑(0:ℤ)
    simp

end Costing

def Approximates (u w : I → ℝ) (f g : ∀ i, (X i).prop ⟶ (Y i).prop) : Prop :=
  Costing u w (fun i => f i - g i)

namespace Approximates

lemma cost (h : Approximates u w f g) : Costing u w (fun i => f i - g i) := h

lemma symm (h : Approximates u w f g) : Approximates u w g f :=
  h.cost.neg.congr fun _ => neg_sub ..

lemma trans (h : Approximates u w f g) (l : Approximates u w g k) :
    Approximates u w f k :=
  (h.cost.add l.cost).congr fun _ => sub_add_sub_cancel ..

lemma pre {e : ∀ i, (Z i).prop ⟶ (X i).prop}
    (h : Approximates u w f g) (l : Costing u 0 e) :
    Approximates u w (fun i => e i ≫ f i) (fun i => e i ≫ g i) := by
  simpa [Approximates] using l.comp h.cost

lemma post {e : ∀ i, (Y i).prop ⟶ (Z i).prop}
    (h : Approximates u w f g) (l : Costing u 0 e) :
    Approximates u w (fun i => f i ≫ e i) (fun i => g i ≫ e i) := by
  simpa [Approximates] using h.cost.post l

lemma sum {X Y : DSeq C} {J : Type*} [Fintype J] {f g : I → J → (X.prop ⟶ Y.prop)}
    (h : ∀ j, Approximates u w (fun i => f i j) (fun i => g i j)) :
    Approximates u w (fun i => ∑ j, f i j) (fun i => ∑ j, g i j) := by
  classical
  unfold Approximates
  simp only [← Finset.sum_sub_distrib]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨_, DWt.zero (.const ..) (.const ..) (.const _ Label.basic)⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).cost.add ih

end Approximates
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
