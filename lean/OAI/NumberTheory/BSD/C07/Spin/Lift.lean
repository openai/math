module

public import OAI.NumberTheory.BSD.Cat.Pairing
public import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Link

/-!
# Tensoring a monoidal functor with a spectator

Internally spectators go on the left. We need coherence of passenger
isos (right tensor-action isos) with collecting two spectators to a
single one, and with sliding a spectator through a monoidal functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Spin
open ShaFiniteness Stage AddFun Obj

variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]

@[implicit_reducible]
def lift (N : D.Obj) (F : AddFun C D) : AddFun C D :=
  N.tensLeft.comp F

def liftPair (N : D.Obj) (F : AddFun C D) [F.Monoidal] :
    Pairing (lift N F) (lift N F) F :=
  (Pairing.tensLeft N).comp F.pairing

theorem liftPair_hom (N : D.Obj) (F : AddFun C D) [F.Monoidal] (X Y : C.Obj) :
    ((liftPair N F).iso X Y).hom =
      (assoc N _ _).symm.hom ∘ₒ (N.id ⊗ₕ (F.tensIso X Y).hom) := rfl

/-- Compatibility with right-action isos. -/
def Over {F G F' G' : AddFun C D} (e : F.NatIso F') (k : G.NatIso G')
    (P : Pairing F F G) (P' : Pairing F' F' G') : Prop :=
  ∀ X Y, Sq (e.app (X ⊗ₒ Y)).hom ((e.app X).hom ⊗ₕ (k.app Y).hom)
    (P.iso X Y).hom (P'.iso X Y).hom

namespace Over

variable {F G F' G' : AddFun C D} {e : F.NatIso F'} {k : G.NatIso G'}
  {P : Pairing F F G} {P' : Pairing F' F' G'}

theorem symm (h : Over e k P P') : Over e.symm k.symm P' P := by
  intro X Y
  rw [NatIso.symm_app, NatIso.symm_app, NatIso.symm_app, ← Iso.tens_hom, ← Iso.tens_symm]
  exact Sq.vinv (h X Y)

theorem trans (h : Over e k P P') {F'' G'' : AddFun C D}
    {P'' : Pairing F'' F'' G''} {e' : F'.NatIso F''} {k' : G'.NatIso G''}
    (h' : Over e' k' P' P'') :
    Over (e.trans e') (k.trans k') P P'' := by
  intro X Y
  simp only [NatIso.trans_app, Iso.trans_hom, Hom.tens_comp]
  exact (h X Y).vert (h' X Y)

theorem post (h : Over e k P P') {H K : AddFun D E} (Q : Pairing H H K) :
    Over (e.whiskerLeft H) (k.whiskerLeft K) (Q.comp P) (Q.comp P') :=
  fun X Y => ((h X Y).map H).horiz (Q.nat _ _).flip

end Over

section

variable {F F' : AddFun C D} {N N' : D.Obj} (n : N ≅ₒ N') (e : F.NatIso F')

def liftIso : (lift N F).NatIso (lift N' F') where
  app X := n.tens (e.app X)
  naturality f := ((Sq.hid n.hom).tens (e.sq f)).w

theorem liftIso_over [F.Monoidal] [F'.Monoidal] (h : e.IsMonoidal) :
    Over (liftIso n e) e (liftPair N F) (liftPair N' F') := by
  intro X Y
  rw [liftPair_hom, liftPair_hom]
  exact ((Sq.hid n.hom).tens (h.tens X Y)).horiz (assoc_sq _ _ _).flip.hinv

end

section

variable (G : AddFun D E) [G.Monoidal] (N : D.Obj) (F : AddFun C D)

/-- Move spectator through a monoidal functor. -/
def slide : (G.comp (lift N F)).NatIso (lift (G.obj N) (G.comp F)) where
  app X := G.tensIso N (F.obj X)
  naturality f := by
    have h := G.tensIso_sq N.id (F.map f)
    rw [G.map_id] at h
    exact h.w

variable [F.Monoidal]

theorem slide_over :
    Over (slide G N F) (.refl _) (G.pairing.comp (liftPair N F))
      (liftPair (G.obj N) (G.comp F)) := by
  intro X Y
  rw [liftPair_hom, comp_tensIso_hom]
  change Sq (G.tensIso ..).hom ((G.tensIso N (F.obj X)).hom ⊗ₕ (G.obj (F.obj Y)).id)
    ((G.tensIso _ _).hom ∘ₒ G.map ((liftPair N F).iso X Y).hom)
    _
  rw [liftPair_hom, G.map_comp]
  constructor
  simp only [Hom.assoc]
  have h := G.tensIso_assoc N (F.obj X) (F.obj Y)
  rw [← AddFun.mapIso_hom] at h
  have h := h.hinv
  rw [← G.mapIso_symm, AddFun.mapIso_hom] at h
  rw [← Hom.assoc, h.w_assoc, Hom.assoc, G.tensIso_nat, G.map_id,
    Hom.tens_comp_tens_assoc, Hom.comp_id]
  rfl

end

section

variable (M N : D.Obj) (F : AddFun C D)

/-- Replace two spectators by their product. -/
def gather : (lift M (lift N F)).NatIso (lift (M ⊗ₒ N) F) where
  app X := (assoc M N (F.obj X)).symm
  naturality f := by
    have h := (assoc_sq M.id N.id (F.map f)).vinv
    rw [id_tens_id] at h
    exact h.w

-- A form of the pentagon that we'll need also when doing comparisons.
theorem gather_sq (X Y : D.Obj) :
    Sq (assoc M N (X ⊗ₒ Y)).symm.hom ((assoc M N X).symm.hom ⊗ₕ Y.id)
      ((assoc M (N ⊗ₒ X) Y).symm.hom ∘ₒ M.id ⊗ₕ (assoc N X Y).symm.hom)
      (assoc (M ⊗ₒ N) X Y).symm.hom := by
  let B := (assoc M N X).tens (.refl Y)
  let A := ((Iso.refl M).tens (assoc N X Y))
  have h : Sq (assoc M N (X ⊗ₒ Y)).hom B.hom
      (assoc (M ⊗ₒ N) X Y).symm.hom
      ((assoc M (N ⊗ₒ X) Y).trans A).symm.hom := by
    apply Sq.hinv
    constructor
    exact (pentagon M N X Y).symm
  simpa [A, B, Iso.trans_hom] using h.vinv

theorem gather_over [F.Monoidal] :
    Over (gather M N F) (.refl _) ((Pairing.tensLeft M).comp (liftPair N F))
      (liftPair (M ⊗ₒ N) F) := by
  intro X Y
  rw [liftPair_hom]
  have h := (assoc_sq M.id N.id (F.tensIso X Y).hom).vinv
  rw [id_tens_id] at h
  have h := h.horiz (gather_sq M N (F.obj X) (F.obj Y))
  rw [Hom.assoc, Hom.tens_comp_tens, Hom.id_comp] at h
  exact h

end

theorem pair_comp_hom {F G : AddFun C D} {H K : AddFun D E}
    (Q : Pairing H H K) (P : Pairing F F G) (X Y : C.Obj) :
    ((Q.comp P).iso X Y).hom =
      (Q.iso (F.obj X) (G.obj Y)).hom ∘ₒ H.map (P.iso X Y).hom := rfl

theorem pair_assoc_hom {D' : Stage} [D'.Tensor]
    {F G : AddFun C D} {H K : AddFun D E} {L N : AddFun E D'}
    (R : Pairing L L N) (Q : Pairing H H K) (P : Pairing F F G)
    (X Y : C.Obj) :
    (((R.comp Q).comp P).iso X Y).hom = ((R.comp (Q.comp P)).iso X Y).hom := by
  simp only [pair_comp_hom, L.map_comp]
  rfl

section

variable (M : E.Obj) (G : AddFun D E) [G.Monoidal] (N : D.Obj) (F : AddFun C D)

/-- Spectators for a composition. -/
def collect :
    ((lift M G).comp (lift N F)).NatIso (lift (M ⊗ₒ G.obj N) (G.comp F)) :=
  ((slide G N F).whiskerLeft M.tensLeft).trans (gather M _ _)

theorem collect_over [F.Monoidal] :
    Over (collect M G N F) (.refl _)
      ((liftPair M G).comp (liftPair N F))
      (liftPair (M ⊗ₒ G.obj N) (G.comp F)) := by
  intro X Y
  rw [liftPair, pair_assoc_hom]
  exact (((slide_over G N F).post (.tensLeft M)).trans (gather_over _ _ _)) X Y

end

end OAI.NumberTheory.BSD.Spin
