module

public import OAI.NumberTheory.Langlands.DG.Op
public import OAI.NumberTheory.Langlands.DG.ShiftH
public import OAI.NumberTheory.Langlands.DG.DGCat.TR
import OAI.NumberTheory.Langlands.DG.DGCat.Cone.Out

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

def Shift.op {X : C.Obj} {n} (s : C.Shift X (-n)) : C.op.Shift X.op n where
  obj := s.obj.op
  to_ := s.from_
  from_ := sign (-n * - -n) • s.to_
  to_deg := s.from_deg
  from_deg := by exact (show Deg n s.to_ by simpa using s.to_deg).smul _
  d_to := s.d_from
  left_inv := by
    rw [map_smul, LinearMap.smul_apply, C.op_comp (X := X.op) (Y := s.obj.op) (Z := X.op)
      s.to_deg s.from_deg, smul_smul, mul_comm (- -n), sign_sq, one_smul]
    exact s.left_inv
  right_inv := by
    rw [map_smul, C.op_comp (X := s.obj.op) (Y := X.op) (Z := s.obj.op)
      s.from_deg s.to_deg, smul_smul, sign_sq, one_smul]
    exact s.right_inv

def opZ (C : DGCat) {X Y} (f : C.Z X Y) : C.op.Z Y.op X.op := f

namespace Cone

variable {X Y : C.Obj} {f : C.Z X Y} (c : C.Cone f) (s : C.Shift c.obj (-1))

def fiberZ : C.Z s.obj X :=
  ⟨-C.comp c.q s.from_,(C.comp_deg c.q_deg s.from_deg).neg,by
    show (C.hom _ _).d _ = _
    rw [map_neg, C.d_comp _ c.q_deg, c.d_q, s.d_from]
    simp⟩

@[instance_reducible]
def op : C.op.Cone (C.opZ f) :=
  let i := c.fiberZ s
  let p := -C.comp s.to_ c.j
  let j := C.comp c.p s.from_
  let q := -C.comp s.to_ c.i.1
  have hi : Deg 0 i.1 := i.2.1
  have hp : Deg 0 p := (C.comp_deg s.to_deg c.j_deg).neg
  have hj : Deg (-1) j := C.comp_deg c.p_deg s.from_deg
  have hq : Deg 1 q := (C.comp_deg s.to_deg c.i.2.1).neg
  { obj := s.obj.op
    i := C.opZ i
    p := p
    j := j
    q := q
    p_deg := hp
    j_deg := hj
    q_deg := hq
    d_j := by
      change (C.hom _ _).d j = C.opComp i.1 f.1
      rw [C.opComp_eq hi f.2.1]
      dsimp [i,j,fiberZ]
      rw [C.d_comp _ c.p_deg, c.d_p, s.d_from]
      simp [C.assoc]
    pi := by
      change C.opComp p i.1 = C.id _
      rw [C.opComp_eq hp hi]
      dsimp [p,i,fiberZ]
      simp only [sign_zero, one_smul, map_neg, LinearMap.neg_apply, neg_neg]
      rw [C.assoc, ← C.assoc s.from_, s.left_inv, C.id_comp, c.qj]
    qj := by
      change C.opComp q j = C.id _
      rw [C.opComp_eq hq hj]
      dsimp [q,j]
      rw [map_neg, C.assoc, ← C.assoc s.from_, s.left_inv, C.id_comp, c.pi]
      simp
    pj := by
      change C.opComp p j = 0
      rw [C.opComp_eq hp hj]
      dsimp [p,j]
      rw [map_neg, C.assoc, ← C.assoc s.from_, s.left_inv, C.id_comp, c.pj]
      simp
    qi := by
      change C.opComp q i.1 = 0
      rw [C.opComp_eq hq hi]
      dsimp [q,i,fiberZ]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      rw [C.assoc, ← C.assoc s.from_, s.left_inv, C.id_comp, c.qi]
      simp
    total := by
      change C.opComp i.1 p + C.opComp j q = C.id _
      rw [C.opComp_eq hi hp, C.opComp_eq hj hq]
      dsimp [p,q,i,j,fiberZ]
      simp
      rw [add_comm, C.assoc, C.assoc s.to_, ← map_add, ← C.assoc, ← C.assoc c.j,
        ← LinearMap.add_apply, ← map_add, c.total, C.id_comp, s.right_inv] }

theorem fiberZ_eq [Stable C] :
    (s.trans (C.shift s.obj 1)).isoZero.hom ≫ C.S.map (C.π (c.fiberZ s)) = - c.boundary := by
  let t : C.Shift c.obj 0 := s.trans (C.shift s.obj 1)
  change C.π ⟨t.to_, t.to_deg, t.d_to⟩ ≫ (C.shiftF 1).h.map _ =
    - C.π (c.boundaryZ _)
  rw [Strict.h_map_π, ← π_zcomp, ← map_neg]
  apply congrArg _
  apply Subtype.ext
  change C.comp (((C.shift s.obj 1).moveLin (C.shift X 1)) (c.fiberZ s).1)
    (C.comp (C.shift s.obj 1).to_ s.to_) = -C.comp (C.shift X 1).to_ c.q
  rw [Shift.moveLin_formula _ _ (c.fiberZ s).2.1, mul_zero, sign_zero, one_smul,
    C.assoc, C.assoc, ← C.assoc (Shift.from_ _), Shift.left_inv, C.id_comp]
  dsimp [fiberZ]
  rw [map_neg, LinearMap.neg_apply, map_neg, C.assoc, s.left_inv, C.comp_id]

end Cone

instance [Stable C] : Stable C.op where
  zero := by obtain ⟨X,h⟩ := Stable.zero (C := C); exact ⟨X.op,h⟩
  cone {X Y} f := by
    let c := C.cone (X := Y.unop) (Y := X.unop) f
    exact ⟨c.op (C.shift _ _)⟩
  shift X n := ⟨(C.shift X.unop (-n)).op⟩

variable [Stable C]

theorem Tri.op {X Y Z : C.Obj} {f : X ⟶ Y} {g : Y ⟶ Z} (h : C.Tri f g) :
    C.op.Tri (C.opHom g) (C.opHom f) := by
  obtain ⟨_,h⟩ := h.full
  obtain ⟨g',c,e,rfl,-,he⟩ := h.rotate
  let s := C.shift c.obj (-1)
  let d : c.obj ≅ C.S.obj s.obj := (s.trans (C.shift _ 1)).isoZero
  let i : X ≅ s.obj := C.S.preimageIso (e.symm ≪≫ d)
  refine ⟨C.opZ g', c.op s, C.opIso i, rfl, ?_⟩
  change C.opHom (C.π (c.fiberZ s)) ≫ C.opHom i.hom = _
  rw [← opHom_comp]
  apply congrArg _
  apply C.S.map_injective
  dsimp only [i]
  rw [C.S.map_comp, Functor.preimageIso_hom, C.S.map_preimage, Iso.trans_hom, Category.assoc]
  change _ ≫ (s.trans (C.shift _ 1)).isoZero.hom ≫ _ = _
  rw [c.fiberZ_eq, ← he, Preadditive.comp_neg,
    Iso.symm_hom, Iso.inv_hom_id_assoc, neg_neg]

theorem Tri.unop {X Y Z : C.op.Obj} {f : X ⟶ Y} {g : Y ⟶ Z} (h : C.op.Tri f g) :
    C.Tri (C.unopHom g) (C.unopHom f) := by
  have eq {U V : C.op.Obj} (f : U ⟶ V) :
      C.unopop.h.map (C.op.opHom f) = C.unopHom f := by
    obtain ⟨f,rfl⟩ := C.op.π_surjective f
    rfl
  rw [← eq, ← eq]
  exact C.unopop.exact h.op

end DGCat
end OAI.NumberTheory.Langlands.DG
