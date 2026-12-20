module

public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Spectators, padding and scalable mass

Add to a context a spectating desk as the left factor.
Weight is preserved provided the spectator is valid and its
pin matrix left invertible, and mass multiplies.

* Padding with unused anchors.
* Scaling mass by any factor in (0,1), using a one-pin spectator.
* `Pins.Legal.scalable`: at fixed legal covariance there are
  contexts of every sufficiently small positive mass.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {I J K : Type} [Finite I]

namespace PinSum
variable [Finite J] [Finite K]

variable {A : Pins I} {B : Pins J} {C : Pins K}
    {e : PinEmb A C} {f : PinEmb B C} (h : PinSum e f)

theorem floor (ha : A.base.PosDef) (hb : B.base.PosDef) :
    C.floor = h.anc.block A.floor B.floor :=
  HMat.ext (QMat.inv_eq_of_mul_eq_one (h.base_inv ha.mul_inv hb.mul_inv))

omit [Finite K] in
include h in
/-- Including the right summand, independence is exactly independence
of the pins on the left. -/
theorem free_right_iff :
    f.Free ↔ ∃ R : QMat A.J I, R * A.mat = 1 := by
  have hz : 1 - (QMat.select f.pin).adj * QMat.select f.pin =
      (QMat.select e.pin).adj * QMat.select e.pin :=
    sub_eq_iff_eq_add.mpr h.pin.resolution.symm
  constructor
  · rintro ⟨T, -, hT⟩
    refine ⟨QMat.select e.pin * T * (QMat.select e.anc).adj, ?_⟩
    rw [QMat.mul_assoc, ← e.compat, ← QMat.mul_assoc,
      QMat.mul_assoc _ T, hT, hz, ← QMat.mul_assoc (QMat.select e.pin),
      QMat.select_mul_adj e.pin.injective, QMat.one_mul, QMat.select_mul_adj e.pin.injective]
  · rintro ⟨R,hR⟩
    refine ⟨(QMat.select e.pin).adj * R * QMat.select e.anc, ?_, ?_⟩
    · rw [QMat.mul_assoc, h.anc.orthogonal, QMat.mul_zero]
    · rw [QMat.mul_assoc, h.mat, Split.left_qblock, ← QMat.mul_assoc, QMat.mul_assoc _ R,
        hR, QMat.mul_one, hz]

end PinSum

variable {P : Pins I} {X : HMat I}

namespace Desk.Sum

theorem seen_right {a b d : Desk} (u : Sum a b d)
    (ha : a.P.base.PosDef) (hb : b.P.base.PosDef)
    (f : I ↪ b.I) :
    d.seen (f.trans u.right.anc) = b.seen f := by
  rw [seen_trans, seen, u.pinSum.floor ha hb, Split.select_right]
  rfl

theorem weighs_right {a : Desk} {b d : Ctx P} (u : Sum a b.toDesk d.toDesk)
    (h : b.incl.trans u.right.toPinEmb = d.incl)
    (ha : a.P.base.PosDef) (hr : ∃ R : QMat a.P.J a.I, R * a.P.mat = 1)
    (wb : b.Weighs X) :
    d.Weighs X := by
  rw [Ctx.weighs_iff, ← h, PinEmb.trans_anc, u.seen_right ha wb.pos]
  exact ⟨u.pinSum.base_posDef ha wb.pos, wb.free.trans (u.pinSum.free_right_iff.mpr hr),
    wb.seen⟩

theorem len_core (s : Kit) [s.AtomLaw] {a b d : Desk} (u : Sum a b d) :
    len (d.core s) = len (a.core s) * len (b.core s) := by
  rw [u.core s, Cut.len_mul (a.core_le s) (b.core_le s)]

end Desk.Sum

namespace Ctx
variable [Fintype J]

/-- Pad with unused anchors; supplied colors need not agree
(use recoloring before invoking `pad_sum`). -/
@[expose, instance_reducible]
def pad (c : Ctx P) (f : c.I ↪ J) (σ : J ↪ ℕ) : Ctx P where
  I := J
  shade := σ
  P := c.P.map f
  paint := c.paint
  incl := c.incl.trans (c.P.mapEmb f)

@[simp] theorem pad_incl_anc (c : Ctx P) (f : c.I ↪ J) (σ : J ↪ ℕ) :
    (c.pad f σ).incl.anc = c.incl.anc.trans f := rfl

@[simp] theorem pad_incl_pin (c : Ctx P) (f : c.I ↪ J) (σ : J ↪ ℕ) :
    (c.pad f σ).incl.pin = c.incl.pin := rfl

theorem Weighs.pad {c : Ctx P} (w : c.Weighs X) (f : c.I ↪ J) (σ : J ↪ ℕ) :
    (c.pad f σ).Weighs X := by
  rw [weighs_iff, pad_incl_anc, Desk.seen_trans]
  refine ⟨c.P.base_map_pos _ w.pos, w.free.trans (c.P.free_mapEmb f), ?_⟩
  change ((c.P.map f).floor.select f).select c.incl.anc = X
  rw [c.P.floor_map_select f w.pos]
  exact w.seen

theorem pad_sum (c : Ctx P) (f : c.I ↪ J) {σ : J ↪ ℕ}
    (h : f.trans σ = c.shade) :
    ∃ (a : Desk) (u : Desk.Sum a c.toDesk (c.pad f σ).toDesk),
      c.incl.trans u.right.toPinEmb = (c.pad f σ).incl ∧ a.P.base.PosDef := by
  classical
  let g := offEmb f
  let a : Desk := {
    I := { j // j ∉ Set.range f }
    shade := g.trans σ
    P := .empty _
    paint := show Empty ↪ ℕ from .ofIsEmpty
  }
  let u : Desk.Sum a c.toDesk (c.pad f σ).toDesk := {
    left := {
      anc := g
      pin := show Empty ↪ _ from .ofIsEmpty
      compat := QMat.ext fun _ j => Empty.elim j
      shade_eq _ := rfl
      paint_eq j := Empty.elim j
    }
    right := {
      toPinEmb := c.P.mapEmb f
      shade_eq i := DFunLike.congr_fun h i
      paint_eq _ := rfl
    }
    anc := (split_offEmb f).symm
    pin := ⟨fun i => Empty.elim i, fun i => .inr ⟨i,rfl⟩⟩
  }
  refine ⟨a,u,rfl,?_⟩
  change (Pins.empty a.I).base.PosDef
  rw [Pins.base_empty]
  exact HMat.posDef_one

end Ctx

/-! ## Scaling -/

variable (s : Kit) [s.RankLaw]

namespace Desk

/-- One independent spectator pin tuning mass arbitrarily. -/
private theorem exists_tuner (b : Desk) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ a : Desk, Sep a.shade b.shade ∧ Sep a.paint b.paint ∧
      a.P.base.PosDef ∧ (∃ R : QMat a.P.J a.I, R * a.P.mat = 1) ∧
      len (a.core s) = r := by
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
    ((continuous_id'.pow s.a).continuousOn)
    (show r ∈ Set.Ioo _ _ from ⟨by simpa [s.pos.ne'] using hr, by simpa using hr'⟩)
  obtain ⟨u,hu⟩ := exists_sep (κ := Unit) b.shade
  obtain ⟨v,hv⟩ := exists_sep (κ := Unit) b.paint
  let y := Real.sqrt (1 - x)
  have hy : 0 < y := Real.sqrt_pos.mpr (sub_pos.mpr hx')
  have hy2 : y ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx'.le)
  let a : Desk := { I := Unit, shade := u, P := ⟨Unit, y • 1⟩, paint := v }
  have he : a.P.base = x • (1 : HMat Unit) := by
    change 1 - (y • (1 : QMat Unit Unit)).cov = _
    have h1 : (1 : QMat Unit Unit).cov = 1 := HMat.ext (by simp)
    rw [QMat.cov_smul, h1, hy2, sub_smul, one_smul, sub_sub_cancel]
  have hp : a.P.base.PosDef := by rw [he]; exact HMat.posDef_one.smul hx
  refine ⟨a, hu.symm, hv.symm, hp, ⟨y⁻¹ • (1 : QMat Unit Unit), ?_⟩, ?_⟩
  · change (y⁻¹ • (1 : QMat Unit Unit)) * (y • (1 : QMat Unit Unit)) = 1
    rw [QMat.smul_mul, QMat.one_mul, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
  · rw [s.len_core _ hp]
    suffices a.P.base.det = x from congrArg (· ^ s.a) this
    rw [he, HMat.det_smul, abs_of_pos hx]
    simp

end Desk

variable [s.AtomLaw]

theorem Ctx.Weighs.scale {b : Ctx P} (wb : b.Weighs X) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    ∃ (a : Desk) (c : Ctx P) (u : Desk.Sum a b.toDesk c.toDesk),
      b.incl.trans u.right.toPinEmb = c.incl ∧ c.Weighs X ∧
      len (c.core s) = r * len (b.core s) := by
  obtain ⟨a,hx,hy,ha,hf,he⟩ := b.exists_tuner s hr hr'
  obtain ⟨_,⟨u⟩⟩ := a.exists_sum _ hx hy
  let c : Ctx P := ⟨_,b.incl.trans u.right.toPinEmb⟩
  exact ⟨a,c,u,rfl,u.weighs_right rfl ha hf wb,
    (u.len_core s).trans (by rw [he])⟩

theorem Pins.Legal.scalable [s.PPRank] {T : Type} [Fintype T]
    {P : Pins T} {X : HMat T} (h : P.Legal X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ c : Ctx P, c.Weighs X ∧ len (c.core s) = t := by
  obtain ⟨b,w⟩ := h.exists_ctx s
  have hp := w.pos_core s
  refine ⟨_,hp,fun t ht ht' => ?_⟩
  obtain ⟨_,c,_,_,wc,e⟩ := w.scale s (div_pos ht hp) ((div_lt_one hp).mpr ht')
  exact ⟨c,wc,e.trans (div_mul_cancel₀ _ hp.ne')⟩

end OAI.NumberTheory.BSD.RADCOM.C10

namespace OAI.NumberTheory.BSD.RADCOM.C10

/-! ## Common padding

Two ambient systems can be padded to the same anchors, identifying the
display and keeping extras private. We record the cross-selector law.
For naked contexts that weigh, it ensures that reader matrices extend
to the common ambient, each killing the other pin matrix (as well as
display coordinates).
-/

variable {I J K : Type} [Finite I]

/-- Put two ambient anchor systems in a common one, meeting exactly on
the display, in matrix form. -/
theorem exists_common_anchors [Finite J] [Finite K] (f : I ↪ J) (g : I ↪ K) :
    ∃ (L : Type) (_ : Fintype L) (u : J ↪ L) (v : K ↪ L),
      f.trans u = g.trans v ∧
      QMat.select u * (QMat.select v).adj = (QMat.select f).adj * QMat.select g := by
  classical
  let L := {j // j ∉ Set.range f} ⊕ K
  let v : K ↪ L := .inr
  let w : {j // j ∉ Set.range f} ↪ L := .inl
  have h := split_offEmb f
  have sp : Sep (g.trans v) w := fun _ _ => Sum.inr_ne_inl
  let u := h.glue _ _ sp
  have hl (i) : u (f i) = v (g i) := h.glue_left _ _ sp i
  have hr := h.glue_right _ _ sp
  refine ⟨L,Fintype.ofFinite L,u,v,Function.Embedding.ext hl,?_⟩
  apply h.row_ext
  · rw [← QMat.mul_assoc, QMat.select_mul,
      show u ∘ f = v ∘ g from funext hl, ← QMat.select_mul, QMat.mul_assoc,
      QMat.select_mul_adj v.injective, QMat.mul_one, ← QMat.mul_assoc,
      QMat.select_mul_adj f.injective, QMat.one_mul]
  · have hw : Split w v := Split.inl_inr ..
    rw [← QMat.mul_assoc, QMat.select_mul,
      show u ∘ offEmb f = w from funext hr, hw.orthogonal, ← QMat.mul_assoc,
      h.symm.orthogonal, QMat.zero_mul]

namespace Ctx

variable {c : Ctx (Pins.empty I)}

theorem naked_free_iff :
    c.incl.Free ↔ ∃ R : QMat c.P.J c.I,
      R * (QMat.select c.incl.anc).adj = 0 ∧ R * c.P.mat = 1 := by
  have hz : QMat.select c.incl.pin = 0 := QMat.ext fun i => Empty.elim i
  rw [PinEmb.Free, hz, QMat.mul_zero, sub_zero]

theorem pad_reader [Fintype J] (hc : c.incl.Free) (d : Ctx (Pins.empty I))
    (u : c.I ↪ J) (v : d.I ↪ J) (σ : J ↪ ℕ)
    (h : QMat.select u * (QMat.select v).adj =
      (QMat.select c.incl.anc).adj * QMat.select d.incl.anc) :
    ∃ R : QMat c.P.J J,
      R * (QMat.select (c.pad u σ).incl.anc).adj = 0 ∧
      R * (c.pad u σ).P.mat = 1 ∧ R * (d.pad v σ).P.mat = 0 := by
  obtain ⟨R,hR,hR'⟩ := naked_free_iff.mp hc
  have hu : R * QMat.select u * (QMat.select u).adj = R := by
    rw [QMat.mul_assoc, QMat.select_mul_adj u.injective, QMat.mul_one]
  have hv : R * QMat.select u * (QMat.select v).adj = 0 := by
    rw [QMat.mul_assoc, h, ← QMat.mul_assoc, hR, QMat.zero_mul]
  refine ⟨R * QMat.select u,?_,?_,?_⟩
  · change R * QMat.select u * (QMat.select (u ∘ c.incl.anc)).adj = 0
    rw [← QMat.select_mul, QMat.adj_mul, ← QMat.mul_assoc, hu, hR]
  · change R * QMat.select u * ((QMat.select u).adj * c.P.mat) = 1
    rw [← QMat.mul_assoc, hu, hR']
  · change R * QMat.select u * ((QMat.select v).adj * d.P.mat) = 0
    rw [← QMat.mul_assoc, hv, QMat.zero_mul]

end Ctx
end OAI.NumberTheory.BSD.RADCOM.C10
