module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Dimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.EchoPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Coincidence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Ribbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CodimOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positive

/-!
# The diagonal divisor of a smooth proper curve

Here we keep track of a finite map to the projective line.
In particular we are in the QP setting of Plate.
No geometric connectedness required.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Moon.Edge

open CategoryTheory AlgebraicGeometry Land

open BSD.Common Sch Plate Weight.Scalar

variable {k : Type} [Field k]
variable {X : Sch k}

structure Mirror (X : Sch k) where
  cut : Cut (X.prod X)
  reflects {S : Type} [CommRing S] {a : k →+* S} (x y : X.pt a) :
    cut.Zero (x,y) ↔ x = y

theorem exists_mirror [SmoothOfRelativeDimension 1 X.scheme.hom]
    (p : X ⟶ PS k Bool) [IsFinite p.scheme.left] :
    Nonempty (Mirror X) := by
  have : QuasiCompact X.scheme.hom := by
    rw [← Over.w p.scheme]
    infer_instance
  let C : QP k := ⟨X, SmoothOfRelativeDimension.smooth 1 _, inferInstance,
    QProj.of_affineHom (QProj.ps _ _) p⟩
  obtain ⟨c,-,h⟩ := (QP.diagonal_codim (show C.Dim 1 from inferInstance)).exists_cut
  refine ⟨⟨c,?_⟩⟩
  intro S _ a x y
  constructor
  · intro z
    obtain ⟨w,e⟩ := (h.range (a := a) (x,y)).mpr (fun _ => z)
    exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)
  · rintro rfl
    exact h.zero x ()

lemma Mirror.point (d : Mirror X) (x : X.pt (.id k)) {f : X ⟶ X.prod X}
    (e : ∀ {S} [CommRing S] {a : k →+* S} (y : X.pt a),
      f.app a y = (X.map a rfl x, y)) :
    AtPoint (d.cut.pull f) x := by
  constructor
  intro S _ a y
  rw [Cut.pull_zero,e,d.reflects,eq_comm]

lemma Mirror.fixed (d : Mirror X) (F : X ⟶ X) {f : X ⟶ X.prod X}
    (e : ∀ {S} [CommRing S] {a : k →+* S} (y : X.pt a),
      f.app a y = (F.app a y, y)) :
    FixedCut (d.cut.pull f) F := by
  constructor
  intro S _ a y
  rw [Cut.pull_zero,e,d.reflects]

lemma off {c : Cut X}
    (h : ∀ {S} [Field S] {a : k →+* S} (x : X.pt a), ¬ c.Zero x) :
    c.L.cl = 0 := by
  have e : c.s.Everywhere := LineBundle.Section.Everywhere.of_field _ h
  exact e.iso.cl

noncomputable def toPic (d : LineBundle X → ℤ)
    (iso : ∀ {L M}, L.Iso M → d L = d M)
    (mul : ∀ L M, d (L*M) = d L + d M) : X.Pics →+ ℤ where
  toFun := Quotient.lift d (fun _ _ ⟨e⟩ => iso e)
  map_zero' := by
    have e := iso (LineBundle.Iso.lid 1)
    rw [mul] at e
    change d 1 = 0
    linarith
  map_add' x y := by
    induction x using Pics.induction
    induction y using Pics.induction
    exact mul ..


variable [Countable k] {C D : Land} {x : C ⟶ spec k} {p q : D ⟶ C}

theorem measured_diagonal [IsAlgClosed k] [IsProper x.view.scheme.hom]
    [SmoothOfRelativeDimension 1 x.view.scheme.hom]
    (d : Mirror x.view) (sq : PB p q x x)
    (F : C ⟶ C) (hf : F ≫ x = x)
    {n : ℕ} (ice : Coincidence (F.viewMap hf) n) :
    ∃ (L : D.Pic) (deg : C.Pic →+ ℤ),
      (∀ (E : Land) (h : E ⟶ D), (∀ z, p (h z) ≠ q (h z)) → h.pic L = 0) ∧
      (∀ (s : {s // s ≫ x = 𝟙 _}) (h : C ⟶ D),
        h ≫ p = x ≫ s.val → h ≫ q = 𝟙 C → deg (h.pic L) = 1) ∧
      (∀ h : C ⟶ D,
        h ≫ p = F → h ≫ q = 𝟙 C →
          deg (h.pic L) = Nat.card {y // (F.viewMap hf).app (.id k) y = y}) := by
  obtain ⟨a,i,m,point,fixed⟩ := ice.degrees
  let t := q ≫ x
  let u := prodLift (p.viewMap sq.w) (q.viewMap (f := t) (g := x) rfl)
  let g := toPic a i m
  have base (h : C ⟶ D) (hq : h ≫ q = 𝟙 C) : h ≫ t = x :=
    by rw [show t = q ≫ x from rfl, ← Category.assoc,hq,Category.id_comp]
  let L := t.viewPic.symm ((d.cut.pull u).L.cl)
  have pull {E : Land} {b : E ⟶ spec k} (h : E ⟶ D) (e : h ≫ t = b) :
      b.viewPic (h.pic L) = (d.cut.pull (h.viewMap e ≫ u)).L.cl := by
    rw [show L = t.viewPic.symm _ from rfl, ← viewMap_pullCls' h e]
    rfl
  have snd (h : C ⟶ D) (hq : h ≫ q = 𝟙 C) {S} [CommRing S] {r : k →+* S} (y : x.view.pt r) :
      ((h.viewMap (base h hq) ≫ u).app r y).2 = y := by
    refine Subtype.ext ?_
    change (y.val ≫ h.scm) ≫ q.scm = _
    rw [Category.assoc, ← comp_scm,hq,id_scm,Category.comp_id]
  refine ⟨L,g.comp x.viewPic,?_,?_,?_⟩
  · intro E h apart
    apply (h ≫ t).viewPic.injective
    rw [map_zero,pull h rfl]
    apply off
    intro S _ z y hy
    rw [Cut.pull_zero,comp_app] at hy
    refine ne_on_test (h ≫ p) (h ≫ q) apart y.val ?_
    rw [comp_scm h p,comp_scm h q, ← Category.assoc y.val, ← Category.assoc y.val]
    exact congrArg Subtype.val ((d.reflects _ _).mp hy)
  · intro s h hp hq
    let z : x.view.pt (.id k) :=
      ⟨s.val.scm, by rw [← comp_scm,s.prop,id_scm,spMap_id]; rfl⟩
    change g (x.viewPic _) = _
    rw [pull h (base h hq)]
    refine point (d.point z ?_)
    intro S _ r y
    refine Prod.ext (Subtype.ext ?_) (snd h hq y)
    change (y.val ≫ h.scm) ≫ p.scm = spMap r ≫ s.val.scm
    rw [Category.assoc, ← comp_scm,hp,comp_scm,← Category.assoc,y.property]
  · intro h hp hq
    change g (x.viewPic _) = _
    rw [pull h (base h hq)]
    refine fixed (d.fixed _ ?_)
    intro S _ r y
    refine Prod.ext (Subtype.ext ?_) (snd h hq y)
    change (y.val ≫ h.scm) ≫ p.scm = y.val ≫ F.scm
    rw [Category.assoc, ← comp_scm,hp]


end BSD.Moon.Edge
end

noncomputable section

namespace BSD.Moon.Edge

open CategoryTheory AlgebraicGeometry Land Common Sch Weight.Scalar

variable {k K : Type} [Field k] [Finite k] [Field K] [Countable K]
variable {C Y D : Land} {x : C ⟶ spec K} {g : Y ⟶ spec k}
variable {a : C ⟶ Y} {σ : spec K ⟶ spec k}

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma good_bc (hg : Good g) (bc : PB a x g σ) : Good x where
  proper := hg.proper.bc bc
  curve := MorphismProperty.of_isPullback bc.scm hg.curve
  finite := Ribbon.bc hg.finite bc


lemma fixed_points {F : C ⟶ C}
    (bc : PB a x g σ) (hF : F ≫ x = x) (eF : F ≫ a = a ≫ Frob g) :
    Coincidence (F.viewMap hF) (Nat.card k) ∧
      Nat.card {y // (F.viewMap hF).app (.id K) y = y} = Nat.card (Sections g) := by
  obtain ⟨b,rfl⟩ : ∃ b, specMap b = σ := ⟨_,specMap_of_ring σ⟩
  let j := a.viewBc b bc.w
  have : IsIso j := viewBc_isIso bc
  have bij {S} [CommRing S] (r : K →+* S) :
      Function.Bijective (j.app r : _ → g.view.pt (r.comp b)) :=
    (isIso_iff_app _).mp ‹_› r
  have hit {S} [CommRing S] (r : K →+* S) (u : x.view.pt r) :
      j.app r ((F.viewMap hF).app r u) = g.view.frob.app (r.comp b) (j.app r u) := by
    apply Subtype.ext
    change (u.val ≫ F.scm) ≫ _ = spMap _ ≫ u.val ≫ a.scm
    rw [Category.assoc, ← comp_scm,eF,comp_scm,
      ← Category.assoc,Frob_test g _ _ (qfrob_apply (r.comp b))]
    rfl
  constructor
  · refine ⟨Finite.one_lt_card,?_⟩
    intro S _ r y z
    let i := qfrob (r.comp b)
    refine ⟨i,qfrob_apply _,?_⟩
    rw [← (bij r).1.eq_iff, hit, hit, ← (bij (i.comp r)).1.eq_iff, j.naturality, j.naturality]
    -- val equality on both sides
    rw [Subtype.ext_iff,Subtype.ext_iff]
    rfl
  · let e : {y // (F.viewMap hF).app (.id K) y = y} ≃ Set.range
        (g.view.map b rfl : g.view.pt (.id k) → g.view.pt b) :=
      Equiv.subtypeEquiv (Equiv.ofBijective _ (bij (.id K))) fun y => by
        rw [← (bij (.id K)).1.eq_iff, hit, Sch.frob_fixed_iff]; rfl
    let sec : Sections g ≃ g.view.pt (.id k) :=
      (Samples.scmEquiv ..).trans (Equiv.subtypeEquivRight fun s => by rw [id_scm, spMap_id]; rfl)
    have hinj : Function.Injective (g.view.map b rfl : g.view.pt (.id k) → g.view.pt b) :=
      g.view.map_injective_ff (ff_field b) _
    exact Nat.card_congr (e.trans (sec.trans (Equiv.ofInjective _ hinj)).symm)

variable [IsAlgClosed K] {p q : D ⟶ C}

public theorem diagonal_impl (hg : Good g) (bc : PB a x g σ)
    (F : C ⟶ C) (hF : F ≫ x = x) (eF : F ≫ a = a ≫ Frob g)
    (sq : PB p q x x) :
    ∃ (L : D.Pic) (deg : C.Pic →+ ℤ),
      (∀ (E : Land) (h : E ⟶ D), (∀ z, p (h z) ≠ q (h z)) → h.pic L = 0) ∧
      (∀ (s : Sections x) (h : C ⟶ D),
        h ≫ p = x ≫ s.val → h ≫ q = 𝟙 C → deg (h.pic L) = 1) ∧
      (∀ h : C ⟶ D,
        h ≫ p = F → h ≫ q = 𝟙 C → deg (h.pic L) = Nat.card (Sections g)) := by
  have hx := good_bc hg bc
  have := (prop_view (@IsProper) x).mpr hx.proper
  have := (prop_view (@SmoothOfRelativeDimension 1) x).mpr hx.curve
  obtain ⟨z,_⟩ := Ribbon.finiteP hx.finite
  obtain ⟨d⟩ := exists_mirror z
  obtain ⟨ice,e⟩ := fixed_points bc hF eF
  rw [← e]
  exact measured_diagonal d sq F hF ice

end BSD.Moon.Edge
end
end OAI.NumberTheory.BirchSwinnertonDyer
