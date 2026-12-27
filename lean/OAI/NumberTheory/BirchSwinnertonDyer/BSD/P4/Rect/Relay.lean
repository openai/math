module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Meromorphic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ExactColimits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect
open SharedCat P3.Stars Wide Category

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance_reducible] IP.const

variable {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {X : Raw p C} {r : Rate p}

namespace Strong

variable (h : Strong X r) {q : Spot p} (v : p.V)

/-- Finite expansion. -/
def assessment {c : ℝ} {a : PVec p} (ha : q.Paid r c a) (l : ℝ) :
    h.upper ha ⟶ h.strip q v (-a v) l where
  app s := X.expand (q.play s) _ _ _ _ _ le_rfl
  naturality _ _ f :=
    (h.expand_scroll (ha.go f) (.elem (q.elem f) le_rfl le_rfl) le_rfl le_rfl).symm

open Filter
private abbrev RateIx (r : Rate p) (q : Spot p) :=
  { x : ℝ × PVec p // q.Paid r x.1 x.2 }

private lemma high (r : Rate p) (q : Spot p) [Finite q.Stars] (d : ℝ × PVec p) :
    ∃ i : RateIx r q, d ≤ i.val := by
  obtain ⟨a, ha, h⟩ := ((q.eventually_paid r d.1).and (eventually_ge_atTop d.2)).exists
  exact ⟨⟨(d.1, a), ha⟩, le_rfl, h⟩

private local instance filtered [Finite q.Stars] : IsFiltered (RateIx r q) := by
  have : Nonempty (RateIx r q) := (high r q 0).nonempty
  have : IsDirectedOrder (RateIx r q) := ⟨fun i j => by
    obtain ⟨k, hk⟩ := high r q (i.val ⊔ j.val)
    exact ⟨k, le_sup_left.trans hk, le_sup_right.trans hk⟩⟩
  infer_instance

private lemma trip {i j : RateIx r q} (f : i ⟶ j) (s) :
    r.Trip (q.play s) (q.play s) i.val.1 i.val.2 j.val.1 j.val.2 :=
  i.property.trip j.property f.le.1 f.le.2 (𝟙 s)

variable (q)

@[instance_reducible]
private def highNet : RateIx r q ⥤ q.Stars ⥤ IP C where
  obj i := h.upper i.property ⋙ IP.const
  map {i j} f := Functor.whiskerRight (h.upperMap i.property j.property f.le.1 f.le.2) IP.const
  map_id i := by
    ext s
    exact (congrArg IP.const.map (h.carry_id _ _ _)).trans (IP.const.map_id _)
  map_comp f g := by
    ext s
    exact (congrArg IP.const.map (h.carry_carry (trip f s) (trip g s) (trip (f ≫ g) s)).symm).trans
      (IP.const.map_comp ..)

private def highCone : Cocone (h.highNet q) where
  pt := (restrict q.ok).obj h.valid.g
  ι := {
    app i := {
      app s := h.valid.highG (q.play s) _ _
      naturality _ _ f := (h.valid.highG_map h (i.property.go f)).symm
    }
    naturality _ _ f := by
      ext s
      exact (h.valid.highG_carry h (trip f s)).trans (comp_id _).symm
  }

private def highColim [Finite q.Stars] : IsColimit (h.highCone q) :=
  evaluationJointlyReflectsColimits _ fun s =>
    h.valid.profileColimit (q.play s) h _ _ (fun f => trip f s) (fun d b => high r q (d, b))

open Band Band.Hom

@[instance_reducible]
private def tails (k : ℝ) : q.Stars ⥤ IP C where
  obj s := ((h.valid.bl v).obj (q.play s)).tail k
  map f := tailMap _ ((h.valid.elem_fits v (homOfLE (q.elem f).le) (q.elem f).2).refl k)
  map_id _ := (congr_tailMap ((h.valid.bl v).map_id _) _).trans
    ((tailMap_id le_rfl).trans (tailTr_refl ..))
  map_comp f g :=
    (congr_tailMap
      ((h.valid.bl v).map_comp (homOfLE (q.elem f).le) (homOfLE (q.elem g).le)) _).trans
      (tailMap_tailMap ..).symm

private def earlier {k j : ℝ} (e : j ≤ k) :
    h.tails q v k ⟶ h.tails q v j where
  app _ := tailTr _ e
  naturality _ _ _ := (tailMap_tr ..).trans (tr_tailMap ..).symm

@[instance_reducible]
private def tailNet : RateIx r q ⥤ q.Stars ⥤ IP C where
  obj i := h.tails q v (-i.val.2 v)
  map f := h.earlier q v (neg_le_neg (f.le.2 v))
  map_id _ := by ext; exact tailTr_refl ..
  map_comp _ _ := by ext; exact (tailTr_tailTr ..).symm

private def tailCone : Cocone (h.tailNet q v) where
  pt := (restrict q.ok).obj (h.valid.lv v)
  ι := {
    app _ := {
      app _ := tailι ..
      naturality _ _ _ := (tailι_map ..).symm
    }
    naturality _ _ _ := by ext; exact (tailTr_ι ..).trans (comp_id _).symm
  }

private def tailColim [Finite q.Stars] : IsColimit (h.tailCone q v) := by
  refine evaluationJointlyReflectsColimits _ fun s => ?_
  let Z := (h.valid.bl v).obj (q.play s)
  refine Valid.filteredCocone _ (fun i =>
    inferInstanceAs (Mono (Z.tailι (-i.val.2 v)))) ?_
  intro _ f g e
  refine Z.laurIP_ext fun k => ?_
  classical
  obtain ⟨i, -, lo⟩ := high r q (0, Finsupp.single v (-k))
  have lt : -i.val.2 v ≤ k := by simpa using neg_le_neg (lo v)
  rw [← Z.tailTr_ι lt, assoc, assoc]
  exact congrArg (Z.tailTr lt ≫ ·) (e i)

private def compareAt (i : RateIx r q) :
    (h.highNet q).obj i ⟶ (h.tailNet q v).obj i where
  app s := h.valid.highTail (q.play s) v _ _ le_rfl
  naturality _ _ f :=
    (h.valid.highTail_map v h (i.property.go f) le_rfl le_rfl (by
      simp [r.free _ _ (q.elem f)])).symm

private lemma agree (i : RateIx r q) :
    h.compareAt q v i ≫ (h.tailCone q v).ι.app i =
      (h.highCone q).ι.app i ≫ (restrict q.ok).map (h.valid.glv v) := by
  ext s
  exact (h.valid.highG_glv (q.play s) ..).symm

private def compare : h.highNet q ⟶ h.tailNet q v where
  app := h.compareAt q v
  naturality i j f := by
    have : Mono ((h.tailCone q v).ι.app j) := by
      have m (s) : Mono (((h.tailCone q v).ι.app j).app s) :=
        inferInstanceAs (Mono (((h.valid.bl v).obj (q.play s)).tailι (-j.val.2 v)))
      exact NatTrans.mono_of_mono_app _
    erw [← cancel_mono ((h.tailCone q v).ι.app j), assoc, assoc,
      (h.tailCone q v).w f, agree, agree, (h.highCone q).w_assoc f]

private def toStrip (k l : ℝ) :
    h.tails q v k ⟶ h.strip q v k l ⋙ IP.const where
  app _ := tailπ ..
  naturality s t f := by
    let b := homOfLE (q.elem f).le
    have m := h.valid.elem_fits v b (q.elem f).2
    exact (tailMap_π _ (m.refl k) (m.refl l)).trans
      (congrArg (tailπ _ k l ≫ IP.const.map ·) (h.valid.elem_app v b (q.elem f).2 k l))

private lemma finite_fac (i : RateIx r q) (l : ℝ) :
    (h.compare q v).app i ≫ h.toStrip q v (-i.val.2 v) l =
      Functor.whiskerRight (h.assessment v i.property l) IP.const := by
  ext s
  exact h.valid.highTail_π (q.play s) v _ _ le_rfl _

end Strong

/-- Top cohomology on an insertion. -/
abbrev tip {q : Spot p} {J : Finset ℝ} (e : Insertion q.locus J) :
    (q.Stars ⥤ C) ⥤ C :=
  (Functor.whiskeringLeft _ _ _).obj e.stars ⋙
  (cubeFr J).cochainFunctor ⋙
  HomologicalComplex.homologyFunctor C _ J.card

namespace Strong

variable (h : Strong X r) {q : Spot p} (v : p.V)
attribute [local instance] filtered
variable {J : Finset ℝ} (e : Insertion q.locus J)

/-- Passing to Laurent expansions in an insertion, given finite detection. -/
lemma detect [Finite q.Stars]
    (finite : ∀ {c a} (ha : q.Paid r c a),
      ∃ l, Mono ((tip e).map (Functor.whiskerRight (h.assessment v ha l) IP.const))) :
    Mono ((tip e).map ((restrict q.ok).map (h.valid.glv v))) := by
  have m (i : RateIx r q) :
      Mono ((Functor.whiskerRight (h.compare q v) (tip e)).app i) := by
    obtain ⟨l, ml⟩ := finite i.property
    rw [← h.finite_fac q v i, Functor.map_comp] at ml
    exact mono_of_mono ((tip e).map _) ((tip e).map (h.toStrip q v _ l))
  have := NatTrans.mono_of_mono_app (Functor.whiskerRight (h.compare q v) (tip e))
  exact colim.map_mono' (Functor.whiskerRight (h.compare q v) (tip e))
    (isColimitOfPreserves (tip e) (h.highColim q))
    (isColimitOfPreserves (tip e) (h.tailColim q v))
    ((tip e).map ((restrict q.ok).map (h.valid.glv v))) fun i =>
    ((tip e).map_comp _ _).symm.trans
      ((congrArg (tip e).map (h.agree q v i).symm).trans ((tip e).map_comp (h.compareAt q v i) _))

end Strong

/-- The additional high-section test used for sharp omission.
No need for arbitrary cube shapes: as elsewhere, a finite region
of stars at one root suffices. -/
def Rescue (h : Strong X r) (A : Set ℝ) : Prop :=
  ∀ (v : p.V) (q : Spot p) [Finite q.Stars], q.inside A →
    ∀ {J : Finset ℝ} (e : Insertion q.locus J), e.Large p.span p.bw →
      ∀ {c a} (ha : q.Paid r c a),
        ∃ l, Mono ((tip e).map (Functor.whiskerRight (h.assessment v ha l) IP.const))

lemma Rescue.full {h : Strong X r} {A : Set ℝ} (m : Rescue h A)
    (q : Spot p) [Finite q.Stars] (i : q.inside A)
    {J : Finset ℝ} (e : Insertion q.locus J) (he : e.Large p.span p.bw) :
    Mono ((tip e).map ((restrict q.ok).map h.valid.gl)) := by
  let v : p.V := Classical.ofNonempty
  have := h.detect v e (m v q i e he)
  unfold Valid.glv at this
  rw [Functor.map_comp, Functor.map_comp] at this
  exact mono_of_mono _ ((tip e).map ((restrict q.ok).map (h.valid.lParts.π v)))

end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
