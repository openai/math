module
public import OAI.NumberTheory.BSD.C06.Split.Wire
public import OAI.NumberTheory.BSD.C06.Match.Wire
public import OAI.NumberTheory.BSD.C08.Slot.LabelDefs
import OAI.NumberTheory.BSD.C06.Split.Slot
import OAI.NumberTheory.BSD.C08.Slot.Pair
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C08.Slot.TransferLabel
import OAI.NumberTheory.BSD.C08.Slot.TransferOps

/-!
# Removing the spectator

If a label is a coboundary after adding a positive spectator, the
splitting label ignores that spectator: two copies coincide after
multiplying with a common label at an extra vertex. Hence it descends
eventwise after applying any functor with the descent property.
-/

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage

variable {K : Type} [Group K] [MeasurableSpace K] [StandardBorelSpace K]
variable [MeasurableMul₂ K] [MeasurableInv K]
variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol]
variable {X Y S A : C.Obj} {z : Label (X ⊗ₒ X).Cut K}

private theorem ignores (p : Slot X Y) (hY : 0 < Y.vol)
    {u : Label Y.Cut K} (hu : u.coboundary = (p.tens p).label z)
    (q r : Slot Y A) (h : q.comp p = r.comp p) :
    q.label u = r.label u := by
  have eq (s : Slot Y A) :
      Label.MulRel ((s.label u).left Y)
        (((s.comp p).tens p).label z)
        (u.right A) := by
    have e := ((Label.coboundary_eq_iff u).mp hu).slot (s.tens (.id Y))
    rwa [Slot.label_tens_left, Slot.label_tens_right, Slot.id_label, ← Slot.comp_label,
      ← Slot.tens_comp, Slot.id_comp] at e
  apply Label.left_injective hY
  have eq₁ := eq q
  rw [h] at eq₁
  exact eq₁.left_eq.trans (eq r).left_eq.symm

attribute [local instance] Stage.tensorFlat_of_vol

private theorem descend_local (hXS : 0 < (X ⊗ₒ S).vol)
    {u : Label (X ⊗ₒ S).Cut K}
    (hu : u.coboundary = ((Slot.left X S).tens (Slot.left X S)).label z)
    (hd : ∀ B, (u.ev B).HasDescent) :
    z.IsSplit := by
  let p := Slot.left X S
  have e := ignores p hXS hu (Slot.edge12 X S S) (Slot.edge13 X S S) (by simp [p])
  have hs (B) : (u.ev B).scatter = 0 := by
    rw [Obj.Cut.scatter, ← Slot.edge12_cut, ← Slot.edge13_cut,
      ← Slot.ev_label, ← Slot.ev_label, e, dist_self]
  have hS : 0 < S.vol := pos_of_mul_pos_right
    ((TensorVol.vol_tens X S) ▸ hXS) X.vol_nonneg
  have hmem (B) : u.ev B ∈ Set.range p.cut := by
    obtain ⟨U, h⟩ := hd B
    rw [hs B, ← Slot.left_cut] at h
    exact ⟨U, dist_le_zero.mp (nonpos_of_mul_nonpos_right h hS)⟩
  obtain ⟨v, hv⟩ := p.isCutHom.exists_label (p.cut_injective hXS) u (fun B _ => hmem B)
  change p.label v = u at hv
  refine ⟨v, (p.tens p).label_injective (by rw [TensorVol.vol_tens]; exact mul_pos hXS hXS) ?_⟩
  rw [← Label.coboundary_slot, hv]
  exact hu

variable {D : Stage} [D.Full] [D.Tensor] [D.TensorVol]
variable {F : AddFun C D} [F.Exact] [F.Vol] [F.Monoidal]

private theorem remove_left (hd : F.Descends) (hXS : 0 < (X ⊗ₒ S).vol)
    (hs : (((Slot.left X S).tens (Slot.left X S)).label z).IsSplit) :
    (((F.root X).tens (F.root X)).label z).IsSplit := by
  obtain ⟨u, hu⟩ := hs
  let a := F.root X
  let b := F.root S
  let l := a.tens b
  have hv : 0 < (F.obj X ⊗ₒ F.obj S).vol := by simpa using hXS
  refine descend_local hv (u := l.label u) ?_ (fun B => ?_)
  · have hp := a.relSlot_left b
    exact (l.rel_label u).coboundary.congr_eq ((hp.tens hp).label ((a.tens a).rel_label z)) hu
  rw [AddFun.Link.ev_label]
  exact hd _ _ _

/-- Split after spectator → split after map with descent. -/
public theorem remove (hd : F.Descends) (p : Slot X Y) (hY : 0 < Y.vol)
    (hs : ((p.tens p).label z).IsSplit) :
    (((F.root X).tens (F.root X)).label z).IsSplit := by
  have hp : (Slot.iso p.fac).comp (Slot.left X p.aux) = p := by
    rw [Slot.iso_comp_left, p.of_fac]
  have he : (Slot.iso p.fac.symm).comp p = Slot.left X p.aux :=
    calc
      _ = (Slot.iso p.fac.symm).comp ((Slot.iso p.fac).comp (Slot.left X p.aux)) :=
        congrArg _ hp.symm
      _ = _ := by simp
  apply remove_left (S := p.aux) hd (by rw [TensorVol.vol_tens, ← p.vol]; exact hY)
  simpa only [← Slot.comp_label, ← Slot.tens_comp, he] using hs.slot (.iso p.fac.symm)

end OAI.NumberTheory.BSD.C08.Split
