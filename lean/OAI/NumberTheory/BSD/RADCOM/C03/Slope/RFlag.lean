module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagLattice
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorFlag
import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-! Rational finite flags. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

theorem Sheet.Ob.mul_le_tensorFlag {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] [C.Complete] (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) (s t : ℝ) :
    x.atCut s * y.atCut t ≤ (X.tensorFlag Y x y).atCut (s+t) := by
  have h : (X.lFlag Y x).atCut s ⊓ (X.rFlag Y y).atCut t ≤
      (X.tensorFlag Y x y).atCut (s+t) :=
    inf_le_cut_cadd (X.lFlag Y x) (X.rFlag Y y) s t
  rw [atCut_lFlag, atCut_rFlag] at h
  apply le_trans _ h
  exact le_inf (mul_le_mul' le_rfl (y.atCut_le _)) (mul_le_mul' (x.atCut_le _) le_rfl)

namespace Coh

variable {W : Coh} [W.Metric] {X Y : W.G.Ob}
    {A B : W.C.Ob} {x : X.Flag} {y : Y.Flag}

lemma Bundle.rFlag_zero (a : W.Bundle A) (he : W.η.ob A = X) :
    W.RFlag A (0 : X.Flag) where
  bundle := a
  eta := he
  simple := simple_zero
  reg t := by
    subst X
    rw [atCut_zero]
    split
    · exact a.reg_full
    · exact a.reg_bot

lemma rFlag_indic (U : Set.Iic X.full) (h : W.Reg A U) (e : W.η.ob A = X) :
    W.RFlag A (indic U) where
  bundle := h.bundle
  eta := e
  simple := simple_ind _
  reg t := by
    subst X
    rw [atCut_indic]
    split_ifs
    · exact h.bundle.reg_full
    · exact h
    · exact h.bundle.reg_bot

lemma RFlag.dil (h : W.RFlag A x) {t : ℝ} (ht : 0 ≤ t) : W.RFlag A (dil t x) := by
  rcases ht.eq_or_lt with e | ht
  · subst t
    simpa using h.bundle.rFlag_zero h.eta
  exact ⟨h.bundle, h.eta, h.simple.dil _, fun s => by rw [atCut_dil ht]; exact h.reg _⟩

lemma RFlag.shift (h : W.RFlag A x) (t : ℝ) : W.RFlag A (shift x t) :=
  ⟨h.bundle, h.eta, h.simple.shift _, fun s => by rw [atCut_shift]; exact h.reg _⟩

private lemma basis (a : W.Bundle A) (he : W.η.ob A = X) :
    IsBasisLattice {U : Set.Iic X.full | W.Reg A U} where
  bot_mem := a.reg_bot
  top_mem := by subst X; exact a.reg_full
  supClosed := fun _ h _ k => Reg.sup h k
  infClosed := fun _ h _ k => Reg.inf h k

lemma RFlag.cadd (h : W.RFlag A x) {x' : X.Flag} (h' : W.RFlag A x') :
    W.RFlag A (cadd x x') := by
  have hh := SimpleOn.cadd (x := x) (y := x')
    ⟨h.simple, h.reg⟩ ⟨h'.simple, h'.reg⟩ (basis h.bundle h.eta).toIsSublattice
  exact ⟨h.bundle, h.eta, hh.simple, hh.mem⟩

lemma Bundle.dense_rFlag [W.Dense] (a : W.Bundle A) (he : W.η.ob A = X) :
    _root_.Dense {x : X.Flag | W.RFlag A x} := by
  subst X
  have d : _root_.Dense {U : Set.Iic (W.η.ob A).full | W.Reg A U} := by
    rw [Subtype.dense_iff]
    intro U le
    have h := Dense.visible (show W.Host A U from ⟨a, le⟩)
    refine closure_mono ?_ h.mem_closure
    exact fun X (h : W.Reg A X) => ⟨⟨X,h.le⟩, h, rfl⟩
  refine ((basis a rfl).dense_simpleOn (X := (W.η.ob A).Flag) d).mono ?_
  exact fun x hx => ⟨a, rfl, hx.1, hx.2⟩

variable [W.Strict]

lemma RFlag.lFlag (h : W.RFlag A x) (b : W.Bundle B) (he : W.η.ob B = Y) :
    W.RFlag (A * B) (X.lFlag Y x) where
  bundle := h.bundle.mul b
  eta := by rw [W.η.ob_mulT, h.eta, he]
  simple := (X.via_lFlag Y).simple h.simple
  reg t := by subst Y; rw [Ob.atCut_lFlag]; exact (h.reg t).mul b.reg_full

lemma RFlag.rFlag (h : W.RFlag B y) (a : W.Bundle A) (he : W.η.ob A = X) :
    W.RFlag (A * B) (X.rFlag Y y) where
  bundle := a.mul h.bundle
  eta := by rw [W.η.ob_mulT, he, h.eta]
  simple := (X.via_rFlag Y).simple h.simple
  reg t := by subst X; rw [Ob.atCut_rFlag]; exact a.reg_full.mul (h.reg t)

lemma RFlag.tensor (h : W.RFlag A x) (k : W.RFlag B y) :
    W.RFlag (A * B) (X.tensorFlag Y x y) :=
  (h.lFlag k.bundle k.eta).cadd (k.rFlag h.bundle h.eta)

end Coh
end OAI.NumberTheory.BSD.RADCOM
