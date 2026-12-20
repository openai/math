module

public import OAI.NumberTheory.BSD.C12.BLex.Split
public import OAI.NumberTheory.BSD.C12.BLex.WidthPush
public import OAI.NumberTheory.BSD.C12.BLex.XPPush
public import OAI.NumberTheory.BSD.C06.XP.RelReassociate

/-! Reassociation of bundle-valued external products. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.BoxAssoc
open ShaFiniteness Stage AG AC
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}

variable {s1 s2 s3 s12 s23 t : Scope}
variable (h : BoxAssoc s1 s2 s3 s12 s23 t)

variable {F1 F1' : BLex (widthChart E s1) C}
variable {F2 F2' : BLex (widthChart E s2) C}
variable {F3 F3' : BLex (widthChart E s3) C}
variable {F12 F12' : BLex (widthChart E s12) C}
variable {F23 F23' : BLex (widthChart E s23) C}
variable {L L' R R' : BLex (widthChart E t) C}

variable [stage.GradeAPI]
variable (x : BLex.IsBox₂ F1 F2 F12) (y : BLex.IsBox₂ F2 F3 F23)
  (l : BLex.IsBox₂ F12 F3 L) (r : BLex.IsBox₂ F1 F23 R)
variable (d : BoxTriple s1 s2 s3)

def rotateB :
    F12.eval d.p ⊗ᵦ F3.eval d.w ≅ᵦ F1.eval d.u ⊗ᵦ F23.eval d.q :=
  ((x.splitTo h.h12 _ _ _ d.hu d.hv d.hp).tens (.refl _)).trans <|
      (Bundle.assoc ..).trans <|
        ((Bundle.Iso.refl _).tens (y.splitTo h.h23 _ _ _ d.hv d.hw d.hq)).symm

@[simp] theorem rotateB_obj : (h.rotateB x y d).obj = h.rotate x.over y.over d := rfl
@[simp] theorem rotateB_fiber : (h.rotateB x y d).fiber = h.rotate x.gen y.gen d := rfl

def splitLB :
    L.eval d.z ≅ᵦ F12.eval d.p ⊗ᵦ F3.eval d.w :=
  l.splitTo h.left _ _ _ (h.validP d) d.hw d.hz

@[simp] theorem splitLB_obj : (h.splitLB l d).obj = h.splitL l.over d := rfl
@[simp] theorem splitLB_fiber : (h.splitLB l d).fiber = h.splitL l.gen d := rfl

def splitRB :
    R.eval d.z ≅ᵦ F1.eval d.u ⊗ᵦ F23.eval d.q :=
  r.splitTo h.right _ _ _ d.hu (h.validQ d) d.hz'

@[simp] theorem splitRB_obj : (h.splitRB r d).obj = h.splitR r.over d := rfl
@[simp] theorem splitRB_fiber : (h.splitRB r d).fiber = h.splitR r.gen d := rfl

def refoldLB :
    R.eval d.z ≅ᵦ F12.eval d.p ⊗ᵦ F3.eval d.w :=
  (h.splitRB r d).trans (h.rotateB x y d).symm

@[simp] theorem refoldLB_obj :
    (h.refoldLB x y r d).obj = h.refoldL x.over y.over r.over d := rfl
@[simp] theorem refoldLB_fiber :
    (h.refoldLB x y r d).fiber = h.refoldL x.gen y.gen r.gen d := rfl

def refoldRB :
    L.eval d.z ≅ᵦ F1.eval d.u ⊗ᵦ F23.eval d.q :=
  (h.splitLB l d).trans (h.rotateB x y d)

@[simp] theorem refoldRB_obj :
    (h.refoldRB x y l d).obj = h.refoldR x.over y.over l.over d := rfl
@[simp] theorem refoldRB_fiber :
    (h.refoldRB x y l d).fiber = h.refoldR x.gen y.gen l.gen d := rfl

/-- Canonical comparison on triple evaluations. -/
def aroundB :
    L.eval d.z ≅ᵦ R.eval d.z :=
  (h.refoldRB x y l d).trans (h.splitRB r d).symm

@[simp] theorem aroundB_obj :
    (h.aroundB x y l r d).obj = h.around x.over y.over l.over r.over d := rfl
@[simp] theorem aroundB_fiber :
    (h.aroundB x y l r d).fiber = h.around x.gen y.gen l.gen r.gen d := rfl

/-- The two final witnesses on the same output module agree (after rotation). -/
def CoherentB (r : BLex.IsBox₂ F1 F23 L) : Prop :=
  ∀ d, (h.splitLB l d).trans (h.rotateB x y d) = h.splitRB r d

section
variable {h x y l} {r : BLex.IsBox₂ F1 F23 L}

theorem CoherentB.over (co : h.CoherentB x y l r) :
    h.Coherent x.over y.over l.over r.over :=
  fun d => congrArg Bundle.Iso.obj (co d)

theorem CoherentB.gen (co : h.CoherentB x y l r) :
    h.Coherent x.gen y.gen l.gen r.gen :=
  fun d => congrArg Bundle.Iso.fiber (co d)

theorem CoherentB.of_over (co : h.Coherent x.over y.over l.over r.over) :
    h.CoherentB x y l r :=
  fun d => Bundle.Iso.ext (co d)

theorem CoherentB.of_gen (co : h.Coherent x.gen y.gen l.gen r.gen) :
    h.CoherentB x y l r :=
  fun d => Bundle.Iso.ext_fiber (co d)

end

theorem coherentB_left_iff (r : BLex.IsBox₂ F1 F23 L) :
    h.CoherentB x y l r ↔ ∀ d, h.splitLB l d = h.refoldLB x y r d := by
  constructor
  · intro hc d
    rw [refoldLB, ← hc d, Bundle.Iso.trans_assoc, Bundle.Iso.trans_symm, Bundle.Iso.trans_refl]
  · intro hc d
    rw [hc d, refoldLB, Bundle.Iso.trans_assoc, Bundle.Iso.symm_trans, Bundle.Iso.trans_refl]

theorem coherentB_right_iff (r : BLex.IsBox₂ F1 F23 L) :
    h.CoherentB x y l r ↔ ∀ d, h.splitRB r d = h.refoldRB x y l d :=
  forall_congr' fun _ => eq_comm

variable [stage.SetupAPI]

section

variable [LexCogenAPI] [EncodeAPI] [MarkAPI]

/-- Canonical comparison between the two parenthesizations. -/
def assocIsoB : L.Iso R where
  «over» := h.assocIso x.over y.over l.over r.over
  gen := h.assocIso x.gen y.gen l.gen r.gen
  comm := (h.rel_assocIso x.comm y.comm l.comm r.comm).hom

@[simp] theorem assocIsoB_over :
    (h.assocIsoB x y l r).over = h.assocIso x.over y.over l.over r.over := rfl
@[simp] theorem assocIsoB_gen :
    (h.assocIsoB x y l r).gen = h.assocIso x.gen y.gen l.gen r.gen := rfl

theorem assocIsoB_eval :
    (h.assocIsoB x y l r).eval d.z = h.aroundB x y l r d :=
  Bundle.Iso.ext (h.assocIso_eval x.over y.over l.over r.over d)

theorem assocIsoB_rotate :
    ((h.assocIsoB x y l r).eval d.z).trans (h.splitRB r d) =
      (h.splitLB l d).trans (h.rotateB x y d) := by
  rw [h.assocIsoB_eval, aroundB, Bundle.Iso.trans_assoc, Bundle.Iso.symm_trans]
  rfl

theorem assocIsoB_eq_iff (g : L.Iso R) :
    h.assocIsoB x y l r = g ↔
      ∀ d : BoxTriple s1 s2 s3, (g.eval d.z).trans (h.splitRB r d) =
        (h.splitLB l d).trans (h.rotateB x y d) :=
  ⟨by rintro rfl d; exact h.assocIsoB_rotate .., fun e =>
    BLex.Iso.ext ((h.assocIso_eq_iff x.over y.over l.over r.over g.over).mpr
      (fun d => congrArg Bundle.Iso.obj (e d)))⟩

theorem assocIsoB_refl_iff (r : BLex.IsBox₂ F1 F23 L) :
    h.assocIsoB x y l r = .refl L ↔ h.CoherentB x y l r := by
  rw [assocIsoB_eq_iff]
  exact forall_congr' fun _ => eq_comm

end

section Constructors

variable [XPUpgradeAPI]

theorem splitLB_ext {l l' : BLex.IsBox₂ F12 F3 L}
    (eq : ∀ d, h.splitLB l d = h.splitLB l' d) : l = l' :=
  BLex.XP₂.ext (h.splitL_ext (fun d => congrArg Bundle.Iso.obj (eq d)))

theorem splitRB_ext {r r' : BLex.IsBox₂ F1 F23 R}
    (eq : ∀ d, h.splitRB r d = h.splitRB r' d) : r = r' :=
  BLex.XP₂.ext (h.splitR_ext (fun d => congrArg Bundle.Iso.obj (eq d)))

variable {h x y} in
theorem CoherentB.left_unique {l l' : BLex.IsBox₂ F12 F3 R} {r : BLex.IsBox₂ F1 F23 R}
    (hc : h.CoherentB x y l r) (hc' : h.CoherentB x y l' r) : l = l' := by
  rw [coherentB_left_iff] at hc hc'
  exact h.splitLB_ext fun d => (hc d).trans (hc' d).symm

variable {h x y} in
theorem CoherentB.right_unique {l : BLex.IsBox₂ F12 F3 L} {r r' : BLex.IsBox₂ F1 F23 L}
    (hc : h.CoherentB x y l r) (hc' : h.CoherentB x y l r') : r = r' :=
  h.splitRB_ext fun d => (hc d).symm.trans (hc' d)

variable [EncodeAPI] [MarkAPI]

section Left

def assocLeftB : BLex.IsBox₂ F12 F3 R where
  «over» := h.assocLeft x.over y.over r.over (fun U => (F12.obj U).flat) (fun U => (F3.obj U).flat)
  gen := h.assocLeft x.gen y.gen r.gen (fun U => (F12.gen.obj U).flat) (fun U => (F3.gen.obj U).flat)
  comm := (h.rel_assocLeft x.comm y.comm r.comm _ _ _ _)

@[simp] theorem assocLeftB_over :
    (h.assocLeftB x y r).over = h.assocLeft x.over y.over r.over (fun U => (F12.obj U).flat) (fun U => (F3.obj U).flat) := rfl
@[simp] theorem assocLeftB_gen :
    (h.assocLeftB x y r).gen = h.assocLeft x.gen y.gen r.gen (fun U => (F12.gen.obj U).flat) (fun U => (F3.gen.obj U).flat) := rfl

theorem assocLeftB_coherent :
    h.CoherentB x y (h.assocLeftB x y r) r :=
  .of_over (h.assocLeft_coherent _ _ _ (fun U => (F12.obj U).flat) (fun U => (F3.obj U).flat))

end Left

section Right

def assocRightB : BLex.IsBox₂ F1 F23 L where
  «over» := h.assocRight x.over y.over l.over (fun U => (F1.obj U).flat) (fun U => (F23.obj U).flat)
  gen := h.assocRight x.gen y.gen l.gen (fun U => (F1.gen.obj U).flat) (fun U => (F23.gen.obj U).flat)
  comm := (h.rel_assocRight x.comm y.comm l.comm _ _ _ _)

@[simp] theorem assocRightB_over :
    (h.assocRightB x y l).over = h.assocRight x.over y.over l.over (fun U => (F1.obj U).flat) (fun U => (F23.obj U).flat) := rfl
@[simp] theorem assocRightB_gen :
    (h.assocRightB x y l).gen = h.assocRight x.gen y.gen l.gen (fun U => (F1.gen.obj U).flat) (fun U => (F23.gen.obj U).flat) := rfl

theorem assocRightB_coherent :
    h.CoherentB x y l (h.assocRightB x y l) :=
  .of_over (h.assocRight_coherent _ _ _ (fun U => (F1.obj U).flat) (fun U => (F23.obj U).flat))

end Right

end Constructors

/-! ## Maps -/

variable {x y l r}
variable {x' : BLex.IsBox₂ F1' F2' F12'} {y' : BLex.IsBox₂ F2' F3' F23'}
  {l' : BLex.IsBox₂ F12' F3' L'} {r' : BLex.IsBox₂ F1' F23' R'}
variable {f1 : F1.Hom F1'} {f2 : F2.Hom F2'} {f3 : F3.Hom F3'}
  {f12 : F12.Hom F12'} {f23 : F23.Hom F23'}
  {f : L.Hom L'} {g : R.Hom R'}

/-- Canonical rotation is natural under compatible maps. -/
theorem assocIsoB_map [LexCogenAPI] [EncodeAPI] [MarkAPI]
    (hx : x.IsMap x' f1 f2 f12) (hy : y.IsMap y' f2 f3 f23)
    (hl : l.IsMap l' f12 f3 f) (hr : r.IsMap r' f1 f23 g) :
    (h.assocIsoB x' y' l' r').hom.comp f = g.comp (h.assocIsoB x y l r).hom :=
  BLex.Hom.ext (h.assocIso_map hx.over hy.over hl.over hr.over)

variable [XPUpgradeAPI]

variable {h}

theorem CoherentB.isMap_iff {r : BLex.IsBox₂ F1 F23 L} {r' : BLex.IsBox₂ F1' F23' L'}
    (hc : h.CoherentB x y l r) (hc' : h.CoherentB x' y' l' r')
    (hx : x.IsMap x' f1 f2 f12) (hy : y.IsMap y' f2 f3 f23) :
    l.IsMap l' f12 f3 f ↔ r.IsMap r' f1 f23 f :=
  hc.over.isMap_iff hc'.over hx.over hy.over

end OAI.NumberTheory.BSD.LexMod.BoxAssoc

namespace OAI.NumberTheory.BSD.LexMod.BoxAssoc
open ShaFiniteness Stage AG
open RankCircuits.EC (Geo)
open AC

variable {C D : AC} [C.Tensor] [D.Tensor] {E : Geo}
variable {s1 s2 s3 s12 s23 t : Scope} {P : AC.Map C D} [P.Monoidal]
variable [stage.GradeAPI] (h : BoxAssoc s1 s2 s3 s12 s23 t)
variable {F1 : BLex (widthChart E s1) C}
variable {F2 : BLex (widthChart E s2) C}
variable {F3 : BLex (widthChart E s3) C}
variable {F12 : BLex (widthChart E s12) C}
variable {F23 : BLex (widthChart E s23) C}
variable {L R : BLex (widthChart E t) C}
variable {x : BLex.IsBox₂ F1 F2 F12} {y : BLex.IsBox₂ F2 F3 F23}
  {l : BLex.IsBox₂ F12 F3 L} {r : BLex.IsBox₂ F1 F23 R}
variable {F1' : BLex (widthChart E s1) D}
variable {F2' : BLex (widthChart E s2) D}
variable {F3' : BLex (widthChart E s3) D}
variable {F12' : BLex (widthChart E s12) D}
variable {F23' : BLex (widthChart E s23) D}
variable {L' R' : BLex (widthChart E t) D}
variable {x' : BLex.IsBox₂ F1' F2' F12'} {y' : BLex.IsBox₂ F2' F3' F23'}
  {l' : BLex.IsBox₂ F12' F3' L'} {r' : BLex.IsBox₂ F1' F23' R'}
variable {a1 : BLex.Link P F1 F1'} {a2 : BLex.Link P F2 F2'} {a3 : BLex.Link P F3 F3'}
  {a12 : BLex.Link P F12 F12'} {a23 : BLex.Link P F23 F23'}
  {b : BLex.Link P L L'} {c : BLex.Link P R R'}

variable (d : BoxTriple s1 s2 s3)

theorem rel_rotateB
    (hx : BLex.XP₂.Rel a1 a2 a12 x x') (hy : BLex.XP₂.Rel a2 a3 a23 y y') :
    ((a12.evalLink d.p).tens (a3.evalLink d.w)).relIso
      ((a1.evalLink d.u).tens (a23.evalLink d.q))
      (h.rotateB x y d) (h.rotateB x' y' d) :=
  h.rel_rotate d hx.over hy.over

theorem rel_splitLB (hl : BLex.XP₂.Rel a12 a3 b l l') :
    (b.evalLink d.z).relIso ((a12.evalLink d.p).tens (a3.evalLink d.w))
      (h.splitLB l d) (h.splitLB l' d) :=
  h.rel_splitL d hl.over

theorem rel_splitRB (hr : BLex.XP₂.Rel a1 a23 c r r') :
    (c.evalLink d.z).relIso ((a1.evalLink d.u).tens (a23.evalLink d.q))
      (h.splitRB r d) (h.splitRB r' d) :=
  h.rel_splitR d hr.over

theorem rel_aroundB
    (hx : BLex.XP₂.Rel a1 a2 a12 x x') (hy : BLex.XP₂.Rel a2 a3 a23 y y')
    (hl : BLex.XP₂.Rel a12 a3 b l l') (hr : BLex.XP₂.Rel a1 a23 c r r') :
    (b.evalLink d.z).relIso (c.evalLink d.z) (h.aroundB x y l r d) (h.aroundB x' y' l' r' d) :=
  h.rel_around d hx.over hy.over hl.over hr.over

variable [stage.SetupAPI]

theorem rel_assocIsoB [LexCogenAPI] [EncodeAPI] [MarkAPI]
    (hx : BLex.XP₂.Rel a1 a2 a12 x x') (hy : BLex.XP₂.Rel a2 a3 a23 y y')
    (hl : BLex.XP₂.Rel a12 a3 b l l') (hr : BLex.XP₂.Rel a1 a23 c r r') :
    b.relIso c (h.assocIsoB x y l r) (h.assocIsoB x' y' l' r') :=
  h.rel_assocIso hx.over hy.over hl.over hr.over

variable [XPUpgradeAPI]

variable {h} in
theorem CoherentB.rel_iff {r : BLex.IsBox₂ F1 F23 L} {r' : BLex.IsBox₂ F1' F23' L'}
    (co : h.CoherentB x y l r) (co' : h.CoherentB x' y' l' r')
    (hx : BLex.XP₂.Rel a1 a2 a12 x x') (hy : BLex.XP₂.Rel a2 a3 a23 y y') :
    BLex.XP₂.Rel a12 a3 b l l' ↔ BLex.XP₂.Rel a1 a23 b r r' :=
  co.over.rel_iff co'.over hx.over hy.over

variable [EncodeAPI] [MarkAPI]

theorem rel_assocLeftB
    (hx : BLex.XP₂.Rel a1 a2 a12 x x') (hy : BLex.XP₂.Rel a2 a3 a23 y y')
    (hr : BLex.XP₂.Rel a1 a23 c r r') :
    BLex.XP₂.Rel a12 a3 c (h.assocLeftB x y r) (h.assocLeftB x' y' r') :=
  ((h.assocLeftB_coherent _ _ _).rel_iff (h.assocLeftB_coherent _ _ _) hx hy).mpr hr

theorem rel_assocRightB
    (hx : BLex.XP₂.Rel a1 a2 a12 x x') (hy : BLex.XP₂.Rel a2 a3 a23 y y')
    (hl : BLex.XP₂.Rel a12 a3 b l l') :
    BLex.XP₂.Rel a1 a23 b (h.assocRightB x y l) (h.assocRightB x' y' l') :=
  ((h.assocRightB_coherent _ _ _).rel_iff (h.assocRightB_coherent _ _ _) hx hy).mp hl

end OAI.NumberTheory.BSD.LexMod.BoxAssoc
