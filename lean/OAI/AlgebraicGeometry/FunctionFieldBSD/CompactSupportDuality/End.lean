module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Sections

/-! # Compact classes from points -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cx Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket

variable {S : Site} {T : Bool → Site} {S' : Site} {T' : Bool → Site}
variable (A : Pocket S T) {B : Pocket S' T'}

def endZero : (∀ v, (A.L v).Sections) ≃+ A.bank.allL.H 0 :=
  (AddEquiv.piCongrRight fun v => (A.L v).hZero).trans (pi.HEquiv A.bank.L 0).symm

def endPair : (∀ v, (A.L v).Sections) →+ A.C.H 1 :=
  (fiber.δ A.bank.diff (j := 1) rfl).comp A.endZero.toAddMonoidHom

lemma π_endZero (x) (v : Bool) :
    (pi.π A.bank.L v).H 0 (A.endZero x) = (A.L v).hZero (x v) := by
  rw [← pi.HEquiv_apply,endZero,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rfl

lemma diff_hZero (x) :
    A.bank.diff.H 0 (A.U.hZero x) =
      A.endZero (fun v => (A.res v).onGlobal x) := by
  refine pi.H_ext fun v => ?_
  rw [π_endZero,Bank.diff,pi.π_lift_H]
  exact (A.res v).H_hZero x

lemma exact_endPair (x) :
    A.endPair x = 0 ↔ ∃ y, ∀ v, (A.res v).onGlobal y = x v := by
  change fiber.δ A.bank.diff (j := 1) rfl (A.endZero x) = 0 ↔ _
  rw [(fiber.les _).right]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := A.U.hZero.surjective y
    rw [diff_hZero] at hy
    exact ⟨y,congrFun (A.endZero.injective hy)⟩
  · rintro ⟨y,hy⟩
    exact ⟨A.U.hZero y, by rw [diff_hZero,funext hy]⟩

lemma surjective_endPair (h : Subsingleton (A.U.H 1)) :
    Surjective A.endPair := by
  intro x
  have : Subsingleton (A.bank.U.H 1) := h
  obtain ⟨y,rfl⟩ := ((fiber.les A.bank.diff).left (show (0 : ℤ)+1=1 from rfl) x).mp
    (Subsingleton.elim _ _)
  obtain ⟨y,rfl⟩ := A.endZero.surjective y
  exact ⟨y,rfl⟩

variable {A} in
lemma Arrow.map_endPair (f : A.Arrow B) (x) :
    f.C.H 1 (A.endPair x) = B.endPair (fun v => (f.L v).onGlobal (x v)) := by
  have e : f.bank.allL.H 0 (A.endZero x) = B.endZero (fun v => (f.L v).onGlobal (x v)) := by
    refine pi.H_ext fun v => ?_
    rw [π_endZero,Bank.Hom.allL,pi.π_map_H,π_endZero]
    exact (f.L v).H_hZero _
  dsimp only [C,Bank.Hom.C,endPair,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  rw [← fiber.naturality,e]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket

open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel

namespace OAI.NumberTheory.Transcendence.AGp

variable {p : ℕ} [Fact p.Prime] (A : AGp (Sp (G p)))

lemma endPair_eq (x : ∀ v, A.pt (tip p v)) :
    A.endPair x = A.pocket.endPair (fun v => A.ptSections (tip p v) (x v)) := rfl

def endPairG : (∀ v, A.pt (tipg p v)) →+ A.pocketG.C.H 1 :=
  A.pocketG.endPair.comp (AddEquiv.piCongrRight fun v => A.ptSections (tipg p v)).toAddMonoidHom

lemma endPairG_eq (x : ∀ v, A.pt (tipg p v)) :
    A.endPairG x = A.pocketG.endPair (fun v => A.ptSections (tipg p v) (x v)) := rfl

lemma tipg_global (v) :
    (Sp.pt (cG p)).map (ιg v) = tipg p v := Scheme.pt.ext (tipg_hom p v)

lemma exact_endPairG (x) :
    A.endPairG x = 0 ↔ ∃ y, ∀ v, A.map _ (tipg_global v) y = x v := by
  rw [endPairG_eq,Pocket.exact_endPair]
  have e y v := A.onGlobal_ptSections_pull _ (tipg_global v) y
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := (A.ptSections (Sp.pt (cG p))).surjective y
    exact ⟨y,fun v => (A.ptSections _).injective ((e y v).symm.trans (hy v))⟩
  · rintro ⟨y,hy⟩
    exact ⟨A.ptSections (Sp.pt (cG p)) y, fun v => (e y v).trans (congrArg _ (hy v))⟩

lemma surjective_endPairG (h : Subsingleton (A.pocketG.U.H 1)) :
    Surjective A.endPairG :=
  (A.pocketG.surjective_endPair h).comp
    (AddEquiv.piCongrRight fun v => A.ptSections (tipg p v)).surjective

lemma res_endPair (x) :
    A.compactFrame.res.H 1 (A.endPair x) =
      A.endPairG (fun v => A.map _ (tip_map_cL p v) (x v)) := by
  rw [endPair_eq,endPairG_eq]
  exact (Pocket.Arrow.map_endPair A.pocketBase _).trans
    (congrArg A.pocketG.endPair (funext fun v =>
      A.onGlobal_ptSections_pull _ (tip_map_cL p v) (x v)))

lemma Φ_endPairG (x) :
    A.compactFrame.Φ.H 1 (A.endPairG x) =
      A.endPairG (fun v => A.map _ (tipg_map_φL p v) (x v)) := by
  rw [endPairG_eq,endPairG_eq]
  exact (Pocket.Arrow.map_endPair A.pocketFrob _).trans
    (congrArg A.pocketG.endPair (funext fun v =>
      A.onGlobal_ptSections_pull _ (tipg_map_φL p v) (x v)))

lemma exact_endPair (x) :
    A.endPair x = 0 ↔ ∃ y, ∀ v, A.ratMap (tip p v) y = x v := by
  rw [endPair_eq,Pocket.exact_endPair]
  have e y v := A.onGlobal_ratSections_pull (ι v) y
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := A.ratSections.surjective y
    exact ⟨y,fun v => (A.ptSections _).injective ((e y v).symm.trans (hy v))⟩
  · rintro ⟨y,hy⟩
    exact ⟨A.ratSections y, fun v => (e y v).trans (congrArg _ (hy v))⟩

lemma surjective_endPair (h : Subsingleton (A.pocket.U.H 1)) :
    Surjective A.endPair :=
  (A.pocket.surjective_endPair h).comp
    (AddEquiv.piCongrRight fun v => A.ptSections (tip p v)).surjective

variable {A} {B : AGp (Sp (G p))}

lemma endPair_map_of_sections (f : A.pocket.Hom B.pocket) (x) (y)
    (h : ∀ v, (f.L v).arrow.onGlobal (A.ptSections (tip p v) (x v)) =
      B.ptSections (tip p v) (y v)) :
    f.C.H 1 (A.endPair x) = B.endPair y := by
  rw [endPair_eq,endPair_eq]
  exact (f.arrow.map_endPair _).trans (congrArg B.pocket.endPair (funext h))

lemma map_endPair (f : A ⟶ B) (x) :
    f.pocket.C.H 1 (A.endPair x) = B.endPair (fun v => f.pt _ (x v)) :=
  endPair_map_of_sections _ _ _ fun v => onGlobal_ptSections_map f (x v)

lemma map_endPairG (f : A ⟶ B) (x) :
    f.pocketG.C.H 1 (A.endPairG x) = B.endPairG (fun v => f.pt _ (x v)) := by
  rw [endPairG_eq,endPairG_eq]
  exact (f.pocketG.arrow.map_endPair _).trans
    (congrArg B.pocketG.endPair (funext fun v => onGlobal_ptSections_map f (x v)))

end OAI.NumberTheory.Transcendence.AGp
