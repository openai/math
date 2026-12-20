module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateRight

/-!
# Tensoring the projector system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Projections

local notation "G" => W.gv P
local notation "a₀" => W.ract P

def right (π : Projections W E) (Y : W.N.Ob) : Projections W E :=
  fun A B w v g b => π A B w v g b * (W.νη.ob Y).id

theorem Sharp.right {d : State W P E} {c : ℝ} {π : Projections W E} (h : π.Sharp d)
    (v : d.Valid c) (Y : W.N.Ob) :
    (π.right Y).Sharp (d.right Y) := by
  let Z := W.νη.ob Y
  have proj {A l} (hA : Width A) (hl : Row l) (B w g b) :
      ((π.right Y) A B w l g b).ProjOn ((G (.slot B w)).ob ((d.right Y).ob A))
        ((d.right Y).cut A B w l g b) := by
    have p := h.proj hA hl B w g b
    change (_ * Z.id).ProjOn ((G _).ob (d.ob A ⋆[a₀] Y)) _
    rw [W.ob_gv_star]
    exact {
      toOn := p.toOn.mul ⟨rfl,rfl⟩
      idem := by rw [← Arr.comp_mul_id (p.tgt.trans p.src.symm),p.idem]
      im := by rw [Arr.im_mul,Ob.im_id,p.im]; rfl }
  refine ⟨proj,fun s => ⟨fun hA hl _ _ _ _ =>
    proj (offset_width hA) ⟨_,hl⟩ ..,?_⟩,?_⟩
  · intro A l hA hl B w g b
    change (π.window s A B w l g b * Z.id).ker = _
    rw [Arr.ker_mul_id, (h.correct s).ker hA hl]
    rfl
  · intro σ A l hA hl B w g b
    have p := h.proj hA hl B w g b
    have p' := h.proj (hA.ren σ) (hl.ren σ.inj) B w g b
    have on := (G (.slot B w)).arr_on ((v.respects (Set.mem_univ σ)).on hA)
    let k := (G (.slot B w)).arr (d.perm σ A ⋆[a₀] Y.id)
    change k ⊚ (_ * Z.id) = (_ * Z.id) ⊚ k
    dsimp only [k,Z]
    rw [gv_right, ← Arr.comp_mul_id (p.tgt.trans on.src.symm),
      ← Arr.comp_mul_id (on.tgt.trans p'.src.symm), h.equiv σ hA hl]

end Projections
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
