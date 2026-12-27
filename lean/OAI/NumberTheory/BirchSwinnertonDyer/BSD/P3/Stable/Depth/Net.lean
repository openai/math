module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Cutting out a depth net by the leg projections
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

attribute [local instance] Abelian.hasFiniteBiproducts

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {C : Type*} [Category* C] [Abelian C]
variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {A B : Sample p}

namespace Depth
variable (T : Depth p C)
variable {t u : Thread p} (r : Reading T.L t) (d : WithTop ℝ)

open Subobject

lemma factors {Z : C} (f : Z ⟶ r.obj) :
    (T.net r d).Factors f ↔ ∀ i, (T.J (t.piece i) d).Factors (f ≫ r.π i) := by
  simp only [net, ← image_le_iff, Finset.le_inf_iff, image_comp, push_le_iff_le_pull,
    Finset.mem_univ, forall_true_left]

lemma mapsTo_net {Z : C} {f : Z ⟶ r.obj} {S : Subobject Z} :
    MapsTo f S (T.net r d) ↔ ∀ i, MapsTo (f ≫ r.π i) S (T.J (t.piece i) d) := by
  simp only [mapsTo_iff_factors, T.factors, Category.assoc]

lemma maps_π (i) : MapsTo (r.π i) (T.net r d) (T.J (t.piece i) d) :=
  mapsTo_iff_factors.mpr ((T.factors r d _).mp ((T.net r d).factors_self) i)

lemma net_adjust (e : t = u) : T.net (r.adjust e) d = T.net r d := by cases e; rfl

lemma net_anti {d e} (h : d ≤ e) : T.net r e ≤ T.net r d := by
  refine MapsTo.id_iff.mp ((T.mapsTo_net r d).mpr (fun i => ?_))
  rw [Category.id_comp]
  exact (T.maps_π r e i).mono_right (T.anti _ h)

variable {n : ℕ} {a : Subtype p} (e : t = Thread.const n a)

lemma pure_hom : MapsTo (r.pure e).hom (T.net r d) (T.J a d) := by
  cases e
  exact T.maps_π r d 0

lemma pure_inv : MapsTo (r.pure e).inv (T.J a d) (T.net r d) := by
  cases e
  refine (T.mapsTo_net r d).mpr fun i => ?_
  change MapsTo ((r.pure rfl).inv ≫ (r.pure rfl).hom) (T.J a d) (T.J a d)
  rw [Iso.inv_hom_id]
  exact .id _

lemma direct (s : Reading T.L u) (h : t ≤ u) {d d' : WithTop ℝ}
    (g : ∀ i, ∃ j, ∃ f : t.piece j ⟶ u.piece i,
      MapsTo (T.L.map f) (T.J (t.piece j) d) (T.J (u.piece i) d')) :
    MapsTo (r.res s h) (T.net r d) (T.net s d') := by
  refine (T.mapsTo_net s d').mpr fun i => ?_
  obtain ⟨j,f,k⟩ := g i
  rw [r.res_piecewise s h j i f]
  exact (T.maps_π r d j).comp k

lemma direct_same (s : Reading T.L u) (h : t ≤ u)
    (dir : ∀ i, ∃ j, t.piece j ≤ u.piece i) (root : t.root = u.root)
    {d d' : WithTop ℝ} (le : d' ≤ d) : MapsTo (r.res s h) (T.net r d) (T.net s d') := by
  refine T.direct r s h (fun i => ?_)
  obtain ⟨j,f⟩ := dir i
  have eq := (t.weave.piece_root j).trans (root.trans (u.weave.piece_root i).symm)
  exact ⟨j,homOfLE f,(T.same _ d eq).mono_right (T.anti _ le)⟩

lemma kill {Z : Subtype p ⥤ C} (α : T.L ⟶ Z)
    (z : ∀ a, (T.J a d).arrow ≫ α.app a = 0) (s : Reading Z t) :
    (T.net r d).arrow ≫ r.send s le_rfl α = 0 := by
  refine s.hom_ext fun i => ?_
  erw [zero_comp, Category.assoc, Reading.π, Reading.send_proj, ← (T.maps_π r d i).restrict_arrow_assoc,
    z, comp_zero]

section weight
variable [LinearOrder ι] (a : T.Level A) (b : T.Level B)

lemma weight_source (s) : T.weight a b (Mix.source _ _ s) = a.d s := by
  unfold weight
  split
  · exact (Finset.not_nonempty_empty ‹_›).elim
  · rfl

lemma weight_row (v) (s) : T.weight a b (Mix.row _ v s) = b.d v := by
  unfold weight
  split
  · rfl
  · exact ‹¬ _› v.property.2 |>.elim

lemma weight_target (s) : T.weight a b (Mix.target _ _ s) = b.d s := by
  rw [← Mix.row_empty, weight_row]

lemma weight_top (x : Mix A.block B.block) : T.weight ⊤ ⊤ x = ⊤ := by
  unfold weight
  split <;> rfl

lemma weight_le {a a'} {b b'} (ha : a' ≤ a) (hb : b' ≤ b)
    (x : Mix A.block B.block) : T.weight a' b' x ≤ T.weight a b x := by
  unfold weight
  split
  · exact hb _
  · exact ha _

end weight
end Depth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
