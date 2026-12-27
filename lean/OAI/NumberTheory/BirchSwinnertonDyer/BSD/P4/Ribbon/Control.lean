module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Spoke with trivial default off the leaves. -/
def edge (r : Ribbon) (i : ℝ) : Spoke :=
  if i ∈ r.leaves then r.star.spoke i else 0

lemma edge_of_mem (r : Ribbon) {i} (h : i ∈ r.leaves) : r.edge i = r.star.spoke i := ite_eq_left h

lemma edge_of_notMem (r : Ribbon) {i} (h : i ∉ r.leaves) : r.edge i = 0 := ite_eq_right h

variable {I J : Type}

/-- Geometric control; insensitive to the number of axes and leaves. -/
structure Geo (u : I → ℝ) (r : I → Ribbon) : Prop where
  bases : Controlled (fun i : I × ℝ => u i.1) (fun i => (r i.1).base i.2)
  edges : Spoke.Ctrl (fun i : I × ℝ => u i.1) (fun i => (r i.1).edge i.2)
  coeff : WrdCtrl u (fun i => (r i).coeff)
  scale : ExpLin u (fun i => (r i).scale)
  inv_scale : ExpLin u (fun i => (r i).scale⁻¹)

/-- Control for ordinary tame assertions. -/
structure Ctrl (C : Context) (u : I → ℝ) (r : I → Ribbon) : Prop extends Geo u r where
  valid (i) : (r i).Valid C
  card : Poly u (fun i => ((r i).support C.R.ref).card)

variable {u : I → ℝ} {v : J → ℝ} {r s : I → Ribbon} {C : Context}

namespace Geo

lemma base (g : Geo u r) (x : I → ℝ) : Controlled u (fun i => (r i).base (x i)) :=
  g.bases.comp (fun i => (i,x i))

lemma width (g : Geo u r) (x : I → ℝ) : ExpLin u (fun i => (r i).width (x i)) :=
  (g.base x).pole_mass

lemma edge (g : Geo u r) (x : I → ℝ) : Spoke.Ctrl u (fun i => (r i).edge (x i)) :=
  g.edges.comp (fun i => (i,x i))

lemma spoke (g : Geo u r) {x : I → ℝ} (hx : ∀ i, x i ∈ (r i).leaves) :
    Spoke.Ctrl u (fun i => (r i).star.spoke (x i)) :=
  (g.edge x).congr fun i => edge_of_mem _ (hx i)

lemma reindex (g : Geo u r) (f : J → I) (hf : Lin v (u ∘ f)) :
    Geo v (fun j => r (f j)) :=
  ⟨g.bases.reindex (fun j : J × ℝ => (f j.1,j.2)) (hf.comp Prod.fst),
    g.edges.reindex (fun j : J × ℝ => (f j.1,j.2)) (hf.comp Prod.fst),
    (g.coeff.comp f).mono hf, (g.scale.comp f).mono hf, (g.inv_scale.comp f).mono hf⟩

lemma comp (g : Geo u r) (f : J → I) :
    Geo (fun j => u (f j)) (fun j => r (f j)) := g.reindex f (Lin.refl _)

lemma mono (g : Geo u r) {v : I → ℝ} (h : Lin v u) : Geo v r := g.reindex id h

lemma congr (g : Geo u r) (e : ∀ i, r i = s i) : Geo u s := funext e ▸ g

lemma word (g : Geo u r) : WrdCtrl u (fun i => (r i).word) :=
  g.coeff.reaxis _

lemma margin (g : Geo u r) (C : Context) : ExpLin u (fun i => (r i).margin C) :=
  g.coeff.margin _ (fun _ => ())

lemma ite (g : Geo u r) (g' : Geo u s) (p : I → Prop) [DecidablePred p] :
    Geo u (fun i => if p i then r i else s i) := by
  refine ⟨(g.bases.ite g'.bases (fun j => p j.1)).congr ?_,
    (g.edges.ite g'.edges (fun j => p j.1)).congr ?_,
    (g.coeff.ite p g'.coeff).congr ?_,
    (g.scale.ite p g'.scale).congr ?_,
    (g.inv_scale.ite p g'.inv_scale).congr ?_⟩ <;> intro <;> split <;> rfl

lemma keep (g : Geo u r) (t : I → Set ℝ) : Geo u (fun i => (r i).keep (t i)) := by
  classical
  refine ⟨g.bases, ?_, g.coeff, g.scale, g.inv_scale⟩
  refine (g.edges.ite (.zero _) (fun j => j.2 ∈ t j.1)).congr ?_
  rintro ⟨i,x⟩
  by_cases h : x ∈ t i <;> simp [Ribbon.edge,h]

end Geo

namespace Ctrl

lemma reindex (g : Ctrl C u r) (f : J → I) (hf : Lin v (u ∘ f)) :
    Ctrl C v (fun j => r (f j)) :=
  ⟨g.toGeo.reindex f hf, fun _ => g.valid _, (g.card.comp f).mono hf.poly⟩

lemma comp (g : Ctrl C u r) (f : J → I) :
    Ctrl C (fun j => u (f j)) (fun j => r (f j)) := g.reindex f (Lin.refl _)

lemma mono (g : Ctrl C u r) {v : I → ℝ} (h : Lin v u) : Ctrl C v r := g.reindex id h

lemma congr (g : Ctrl C u r) (e : ∀ i, r i = s i) : Ctrl C u s := funext e ▸ g

lemma ite (g : Ctrl C u r) (g' : Ctrl C u s) (p : I → Prop) [DecidablePred p] :
    Ctrl C u (fun i => if p i then r i else s i) := by
  refine ⟨g.toGeo.ite g'.toGeo p, ?_, (g.card.ite p g'.card).congr ?_⟩
  · intro; split <;> [exact g.valid _; exact g'.valid _]
  · intro; split <;> rfl

lemma of_axes (g : Ctrl C u r) (gs : Geo u s) (hs : ∀ i, (s i).Valid C)
    (h : ∀ i, (s i).axes C ⊆ (r i).axes C) :
    Ctrl C u s := by
  refine ⟨gs,hs,g.card.of_le' fun i => ?_⟩
  rw [abs_of_nonneg (by positivity), Nat.cast_le]
  apply Finset.card_le_card
  rw [←Finset.coe_subset, (hs i).coe_support, (g.valid i).coe_support]
  exact h i

lemma keep_of (g : Ctrl C u r) (t : I → Set ℝ)
    (hp : ∀ i, ∀ x ∈ (r i).leaves, x ∉ t i → 0 ≤ (r i).width x) :
    Ctrl C u (fun i => (r i).keep (t i)) :=
  g.of_axes (g.toGeo.keep t) (fun i => (g.valid i).keep_of _ (hp i))
    (fun i => (r i).live_keep ..)

lemma face_card (g : Ctrl C u r) : Poly u (fun i => (r i).star.face.card) := by
  refine g.card.of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity), Nat.cast_le]
  exact Finset.card_le_card (g.valid i).face_support

lemma leaves_card (g : Ctrl C u r) : Poly u (fun i => (r i).leaves.card) := by
  refine g.face_card.of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity), Nat.cast_le]
  exact Finset.card_le_card (Finset.erase_subset ..)

end Ctrl

/-- Ancillary finite-support constructor. -/
private lemma of_finite_updates {α : Type} (P : (I × ℝ → α) → Prop)
    (hif : ∀ f g, P f → P g → ∀ x : ℝ, P (fun i => if i.2 = x then f i else g i))
    (f g : ℝ → α) (s : Finset ℝ) (eq : ∀ x, x ∉ s → f x = g x)
    (hg : P (fun i => g i.2)) (hf : ∀ x ∈ s, P (fun _ => f x)) :
    P (fun i => f i.2) := by
  have h : P (fun i => if i.2 ∈ s then f i.2 else g i.2) := by
    clear eq
    induction s using Finset.induction_on with
    | empty => simpa using hg
    | @insert x s _ ih =>
      convert! hif _ _ (hf x (by simp)) (ih (fun y hy => hf y (by simp [hy]))) x using 1
      funext i
      by_cases hx : i.2 = x <;> simp [hx]
  convert! h using 1
  funext i
  split
  · rfl
  · exact eq _ ‹_›


lemma Geo.const (u : I → ℝ) {x : Ribbon} {d s} (g : x.Good d s) :
    Geo u (fun _ => x) := by
  refine ⟨?_, ?_, .const .., .const .., .const ..⟩
  · exact of_finite_updates (Controlled _) (fun _ _ h h' _ => h.ite h' _) _ (fun _ => d)
      _ (fun _ => g.outside_support) (.const ..) (fun _ _ => .const ..)
  · refine of_finite_updates (Spoke.Ctrl _) (fun _ _ h h' _ => h.ite h' _) _ (fun _ => 0)
      _ (fun _ => x.edge_of_notMem) (Spoke.Ctrl.zero _) ?_
    intro i hi
    exact .const _ (by rw [x.edge_of_mem hi]; exact g.spoke hi)

lemma Ctrl.const (u : I → ℝ) {x : Ribbon} (g : x.Valid C) :
    Ctrl C u (fun _ => x) :=
  ⟨.const _ g, fun _ => g, .const ..⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
