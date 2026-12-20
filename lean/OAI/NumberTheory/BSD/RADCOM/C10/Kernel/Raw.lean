module
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.OfSky
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cat
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Eliminate a base and anchor perturbations

A joint plug with-anchor raw volume reduces to the prior base determinant
(raised to the center parameter) times residual volume at the inverse
precision. This works also with perturbations on the anchor block and
individual block (including a shortening). Here we use the canonical
joint with pin list prepended to the spread slots; compare the PP joint
API later to work with other numberings.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open C09 Function

section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

namespace Pins

/-- With perturbation T on anchors, base raw block in pins then anchors. -/
def frame (P : Pins I) (T : HMat I) : HMat (P.J ⊕ I) :=
  .block 1 P.mat.adj (1 + T)

variable {P : Pins I} {T : HMat I}

lemma frame_schur (P : Pins I) (T : HMat I) :
    HMat.schur 1 P.mat.adj (1 + T) = P.base + T := by
  unfold base HMat.schur
  rw [add_sub_right_comm]
  congr 2
  apply HMat.ext
  simp

lemma frame_pos (h : (P.base + T).PosDef) : (P.frame T).PosDef := by
  rw [frame, HMat.posDef_block_iff, frame_schur]
  exact ⟨HMat.posDef_one, h⟩

lemma frame_det (P : Pins I) (T : HMat I) :
    (P.frame T).det = (P.base + T).det := by
  rw [frame, HMat.det_block HMat.posDef_one.isUnit, HMat.det_one, one_mul, frame_schur]

lemma inverse_frame_lr (h : (P.base + T).PosDef) :
    (P.frame T)⁻¹.lr = (P.base + T)⁻¹ := by
  exact (HMat.PosDef.lr_inv_block (frame_pos h)).trans (congrArg Inv.inv (frame_schur ..))

lemma frame_elim (h : (P.base + T).PosDef) (V : QMat I K) (D : HMat K) :
    (P.frame T).schur (.vcat 0 V) D = D - (P.base + T)⁻¹.pull V := by
  rw [HMat.schur, ← inverse_frame_lr h]
  congr 1
  generalize (P.frame T)⁻¹ = M
  hblock

end Pins

namespace Atom

/-- Raw matrix with offsets on the anchor and individual blocks. -/
def rawOffset (A : Atom I) (a : ℕ) (T : HMat I) (E : HMat A.K) :
    HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  .block (.block (1 + T) A.spr.mat 1) (A.asks.vcat 0) (A.indD a + E)

lemma rawOffset_add (A : Atom I) (a : ℕ) (T : HMat I) (E : HMat A.K) :
    A.rawOffset a T E = A.raw a + .block (.block T 0 0) 0 E := by
  simp only [rawOffset, raw, rawWith, HMat.add_block, add_zero]

lemma rawOffset_zero (A : Atom I) (a : ℕ) :
    A.rawOffset a 0 0 = A.raw a := by
  rw [rawOffset, raw, rawWith, add_zero, add_zero]

/-- Spread order: pins, anchors, other spreads. -/
def frameEquiv (I J K : Type) :
    (J ⊕ I) ⊕ K ≃ I ⊕ J ⊕ K :=
  (Equiv.sumCongr (Equiv.sumComm J I) (.refl K)).trans (.sumAssoc I J K)

variable {L : Type} [Fintype L]

private lemma shuffle (X : HMat I) (U : QMat I J) (V : QMat I K)
    (W : QMat I L) (D : HMat L) :
    (HMat.block (.block X (U.hcat V) 1) (W.vcat 0) D).select
      (Sum.map (frameEquiv I J K) id) =
    (HMat.block (.block 1 U.adj X) (.vcat 0 (V.hcat W)) (.block 1 0 D)).select
      (Equiv.sumAssoc _ _ _) := by
  unfold frameEquiv
  hblock

lemma rawOffset_withPins (A : Atom I) (P : Pins I) (t : P.J ↪ Shade)
    (a : ℕ) (T : HMat I) (E : HMat A.K) :
    ((A.withPins P t).rawOffset a T E).select
      (Sum.map (frameEquiv I P.J A.spr.J) id) =
    (HMat.block (P.frame T) (.vcat 0 A.cols) (.block 1 0 (A.indD a + E))).select
      (Equiv.sumAssoc _ _ _) :=
  shuffle _ P.mat A.spr.mat A.asks _

lemma frame_res (A : Atom I) {P : Pins I} (a : ℕ) {T : HMat I} (E : HMat A.K)
    (h : (P.base + T).PosDef) :
    (P.frame T).schur (.vcat 0 A.cols) (.block 1 0 (A.indD a + E)) =
      A.res a (P.base + T)⁻¹ + .block 0 0 E := by
  rw [Pins.frame_elim h, res, sub_add_eq_add_sub, HMat.add_block, add_zero, add_zero]

end Atom

namespace Kit

variable (s : Kit) [s.OfSky]

lemma vol_reindex_left
    (B : Edges K Packet) (D : HMat (I ⊕ K)) (f : J ≃ I) :
    s.vol B (D.select (Sum.map f id)) = s.vol B D :=
  s.vol_reindex B D f (.refl K)

omit [Fintype I] [Fintype K] in
lemma block_zero :
    (HMat.block 0 0 0 : HMat (I ⊕ K)) = 0 := by hblock

lemma vol_offset_withPins
    (A : Atom I) (P : Pins I) (t : P.J ↪ Shade)
    {T : HMat I} (h : (P.base + T).PosDef) (E : HMat A.K) :
    s.vol A.bg ((A.withPins P t).rawOffset s.a T E) =
      (P.base + T).det ^ s.a * s.vol A.bg (A.res s.a (P.base + T)⁻¹ + .block 0 0 E) := by
  rw [← s.vol_reindex_left _ _ (Atom.frameEquiv I P.J A.spr.J), Atom.rawOffset_withPins,
      s.vol_elim, A.frame_res s.a E h, (Pins.frame_pos h).detP_eq, Pins.frame_det]

/-- Anchor perturbation on an atom with pins prepended. -/
lemma vol_pert_withPins
    (A : Atom I) (P : Pins I) (t : P.J ↪ Shade)
    {T : HMat I} (h : (P.base + T).PosDef) :
    s.vol A.bg ((A.withPins P t).raw s.a + .block (.block T 0 0) 0 0) =
      (P.base + T).det ^ s.a * s.vol A.bg (A.res s.a (P.base + T)⁻¹) := by
  rw [← Atom.rawOffset_add, s.vol_offset_withPins A P t h]
  rw [block_zero, add_zero]

lemma vol_withPins
    (A : Atom I) (P : Pins I) (t : P.J ↪ Shade) (h : P.base.PosDef) :
    s.vol A.bg ((A.withPins P t).raw s.a) =
      P.base.det ^ s.a * s.vol A.bg (A.res s.a P.floor) := by
  rw [← Atom.rawOffset_zero, s.vol_offset_withPins A P t (by simpa)]
  rw [block_zero, add_zero, add_zero]; rfl

lemma vol_offset_pins
    (P : Pins I) (t : P.J ↪ Shade) {T : HMat I} (h : (P.base + T).PosDef) :
    s.vol (P.atom t).bg ((P.atom t).rawOffset s.a T 0) = (P.base + T).det ^ s.a := by
  let : IsEmpty (P.atom t).K := inferInstanceAs (IsEmpty Empty)
  rw [s.vol_all_spread, Atom.rawOffset, HMat.ul_block]
  change (HMat.block (1 + T) P.mat 1).detP ^ s.a = _
  rw [HMat.detP_block', P.frame_schur, HMat.posDef_one.detP_eq, HMat.det_one,
      one_mul, h.detP_eq]

/-- Anchor perturbation on bare pins. -/
lemma vol_pert_pins
    (P : Pins I) (t : P.J ↪ Shade) {T : HMat I} (h : (P.base + T).PosDef) :
    s.vol (P.atom t).bg ((P.atom t).raw s.a + .block (.block T 0 0) 0 0) =
      (P.base + T).det ^ s.a := by
  rw [← Atom.rawOffset_add, s.vol_offset_pins P t h]

lemma vol_pins (P : Pins I) (t : P.J ↪ Shade) (h : P.base.PosDef) :
    s.vol (P.atom t).bg ((P.atom t).raw s.a) = P.base.det ^ s.a := by
  rw [← Atom.rawOffset_zero, s.vol_offset_pins P t (by simpa), add_zero]

end Kit

end

namespace Atom

variable {I I' : Type} [Finite I] [Finite I']

lemma asks_apply (A : Atom I) (i k) : A.asks i k = ((A.ind k).ask i).q := rfl

lemma asks_withPins (A : Atom I) (P : Pins I) (t : P.J ↪ Shade) :
    (A.withPins P t).asks = A.asks := rfl

lemma asks_map (A : Atom I) (f : I ↪ I') :
    (A.map f).asks = (QMat.select f).adj * A.asks := by
  classical
  apply QMat.ext
  intro i k
  rw [asks_apply]
  change (((A.ind k).map f).ask i).q = _
  by_cases h : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := h
    rw [Ind.ask_map, ← QMat.select_mul_apply, ← QMat.mul_assoc,
        QMat.select_mul_adj f.injective, QMat.one_mul, asks_apply]
  · let := Fintype.ofFinite I
    rw [Ind.ask_off _ _ h, Signal.q_zero, QMat.mul_apply_fintype]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have : f j ≠ i := fun e => h ⟨j,e⟩
    simp [QMat.select_apply, this]

lemma cols_map (A : Atom I) (f : I ↪ I') :
    (A.map f).cols = (QMat.select f).adj * A.cols := by
  unfold cols
  rw [asks_map, QMat.mul_hcat]
  rfl

lemma res_map (A : Atom I) (f : I ↪ I') (a : ℕ) (X : HMat I') :
    (A.map f).res a X = A.res a (X.select f) := by
  rw [res, cols_map, res, HMat.pull_mul, HMat.pull_adj]
  rfl

end Atom

end OAI.NumberTheory.BSD.RADCOM.C10
