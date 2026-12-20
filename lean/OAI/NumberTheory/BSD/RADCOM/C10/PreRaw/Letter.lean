module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Gateway
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Live
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Translate
import OAI.NumberTheory.BSD.RADCOM.HMat.BlockDiag

/-!
# Fixing a letter

A slot interval is the letter. Indexing conventions on words and active
slots. Horizontal realization on the letter induced from the slots.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]

structure Letter (E : Engine) where
  C : Type
  σ : Type
  [fc : Fintype C]
  [nc : Nonempty C]
  [fs : Fintype σ]
  [ds : DecidableEq σ]
  [ns : Nonempty σ]
  a : σ ↪ C
  β : Beta
  X : E.D.G.Ob
  s : E.P C
  g : HMat σ
  h : E.S.Entry β X a s.y s.s g

namespace Letter
attribute [instance] fc nc fs ds ns

variable {E : Engine} (L : Letter E)

theorem on : L.s.On L.X :=
  ⟨⟨L.h.slice,L.h.host⟩,L.h.obj⟩

theorem live : E.Live L.s L.a :=
  ⟨L.on.toGood,L.h.lo,L.h.hi⟩

abbrev Mode := WaveMode E.G E.ι (QCol L.σ)

def cfg (m : L.Mode) : L.C → E.Mode :=
  fun i => m.map id (fun x => pad L.a x i ())

abbrev probe (m : L.Mode) := m.effective E.U Quat.translate

theorem at_cfg (m) : E.At L.a (L.cfg m) (L.probe m) := by
  cases m with
  | blank => exact E.atBlank _
  | H x => exact E.atH _ x
  | V x z =>
    change Cfg.probe .. = _ * Quat.translate x (z.lim E.U)
    rw [Quat.translate, ← QMat.mul_assoc]
    exact QMat.ext fun i j => (QMat.mul_scalar_apply ..).symm

theorem isH {m : L.Mode} (h : m.IsH) (i) : (L.cfg m i).IsH := (m.isH_map ..).mpr h

def offset (m) := -L.g.quad (L.probe m)

def realize : Realize E.G E.F E.L (QCol L.σ) where
  blank := E.pack L.s (L.cfg .blank) (L.offset .blank)
  H x := E.pack L.s (L.cfg (.H x)) (L.offset (.H x))
  V x z := E.obj L.s (L.cfg (.V x z)) (L.offset (.V x z))

theorem obj (m : L.Mode) : L.realize.obj m = E.obj L.s (L.cfg m) (L.offset m) := by
  have k (h : m.IsH) := L.live.tgt (L.at_cfg m) (L.isH h) (L.offset m)
  cases m with
  | blank | H => exact k trivial
  | V => rfl

theorem pack {m : L.Mode} (h : m.IsH) :
    L.realize.pack m = E.pack L.s (L.cfg m) (L.offset m) := by
  cases m with
  | blank | H => rfl
  | V => exact False.elim h

theorem offset_blank : L.offset .blank = 0 := by
  simp [offset, probe]

theorem valid : L.realize.Valid L.X where
  blank := by
    change (E.pack L.s 0 (L.offset .blank)).NL
    rw [offset_blank]
    exact L.live.nl
  form m := by
    rw [L.obj]
    exact L.h.obj ▸ L.live.form (L.at_cfg m) _

variable (I : Type) [Fintype I]

abbrev W := L.X.word I
abbrev P := E.P (I × L.C)
abbrev tile := Slots.tileEmbed I L.a
abbrev center : HMat (I × L.σ) := HMat.blockDiag fun _ => L.g

variable {I} {J K : Type} [Fintype J] [Fintype K]

def configs (m : I → L.Mode) : I × L.C → E.Mode :=
  fun z => L.cfg (m z.1) z.2

abbrev coord (m : I → L.Mode) := combine (L.probe ∘ m)

def shifts (m : I → L.Mode) := -(L.center I).quad (L.coord m)

private theorem slot {σ : Type} [Finite σ] (x : QCol (I × σ)) (i : I) :
    QMat.slot σ i * x = separate x i :=
  QMat.ext (QMat.select_mul_apply (Prod.mk i) x)

theorem quad (x : I → QCol L.σ) :
    (L.center I).quad (combine x) = ∑ i, L.g.quad (x i) := by
  simp [center, HMat.quad_blockDiag, slot]

theorem shifts_sum (m : I → L.Mode) : L.shifts m = ∑ i, L.offset (m i) := by
  simp [shifts, coord, quad, offset]

theorem shifts_unary (m : Unit → L.Mode) : L.shifts m = L.offset (m ()) := by
  simp [shifts_sum]

theorem shifts_rename (e : J ≃ I) (m : I → L.Mode) : L.shifts m = L.shifts (m ∘ e) := by
  simp only [shifts_sum]; rw [← Equiv.sum_comp e]; rfl

theorem shifts_split (e : J ⊕ K ≃ I) (m : I → L.Mode) :
    L.shifts m = L.shifts (m ∘ e ∘ Sum.inl) + L.shifts (m ∘ e ∘ Sum.inr) := by
  simp only [shifts_sum]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

theorem pad_tile (x : QCol (I × L.σ)) (p : I × L.C) (k : Unit) :
    pad (L.tile I) x p k = pad L.a (separate x p.1) p.2 k := by
  have h : QMat.select (L.tile I) = QMat.blockDiag (fun _ => QMat.select L.a) :=
    (QMat.blockDiag_select (fun (_ : I) i => L.a i)).symm
  suffices separate (pad (L.tile I) x) p.1 = pad L.a (separate x p.1) from
    congrArg (fun z => z p.2 k) this
  unfold pad
  rw [h, QMat.adj_blockDiag, ← slot, ← QMat.mul_assoc, QMat.slot_mul_blockDiag,
      QMat.mul_assoc, slot]

theorem at_tile (c : I × L.C → E.Mode) (x) :
    E.At (L.tile I) c x ↔ ∀ i, E.At L.a (c ∘ Prod.mk i) (separate x i) := by
  unfold Engine.At
  constructor
  · intro h i
    refine QMat.ext fun j k => ?_
    exact (congrArg (fun z => z (i,j) k) h).trans (L.pad_tile x (i,j) k)
  · intro h
    refine QMat.ext fun p k => ?_
    rw [pad_tile]
    exact congrArg (fun z => z p.2 k) (h p.1)

theorem at_configs (m : I → L.Mode) :
    E.At (L.tile I) (L.configs m) (L.coord m) :=
  (L.at_tile ..).mpr fun i => L.at_cfg (m i)

theorem isH_configs {m : I → L.Mode} (h : ∀ i, (m i).IsH) (p) :
    (L.configs m p).IsH :=
  L.isH (h p.1) p.2

theorem configs_H (x : I → QCol L.σ) :
    L.configs (fun i => .H (x i)) = allH (pad (L.tile I) (combine x)) := by
  funext p
  unfold allH; rw [pad_tile]; rfl

theorem configs_V (x : I → QCol L.σ) :
    L.configs (fun i => .V (x i) 1) = allV (pad (L.tile I) (combine x)) := by
  funext p
  unfold allV; rw [pad_tile]; rfl

theorem shifts_blank : L.shifts (fun _ : I => .blank) = 0 := by
  simp [shifts_sum, offset_blank]

theorem shifts_H (x : I → QCol L.σ) :
    L.shifts (fun i => .H (x i)) = -(L.center I).quad (combine x) := rfl

theorem shifts_V (x : I → QCol L.σ) :
    L.shifts (fun i => .V (x i) 1) = -(L.center I).quad (combine x) := by
  have h : L.probe ∘ (fun i => .V (x i) 1) = x := by
    funext i; simp [probe]
  rw [shifts, coord, h]

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
