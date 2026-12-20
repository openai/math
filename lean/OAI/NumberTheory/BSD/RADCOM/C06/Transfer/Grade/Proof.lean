module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Sharp
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.TestFacts
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.GridMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic

/-!
# Quantitative grading and conclusion

Here we prove the price inequalities and finish
`OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading`.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
open Sheet Ob Arr Cut

namespace Row

variable {C : Sheet}

/-- The expected cuts contain the corresponding grades. -/
structure Bound (r : Row C) (X Y Z : C.Cut) : Prop where
  le : Y ≤ r.M.full
  left : r.i.comap Y ≤ X
  right : r.p.map Y ≤ Z

variable {r s : Row C} {X Y Z : C.Cut} {a b c : C.Arr}

theorem Gr.bound (h : r.Gr X Y Z) : r.Bound X Y Z :=
  ⟨h.le, h.left.le, h.right.le⟩

theorem Vert.bound_comap (v : r.Vert s a b c) (h : s.Bound X Y Z) :
    r.Bound (a.comap X) (b.comap Y) (c.comap Z) where
  le := by wt
  left := by
    rwₒ [← comap_comp, ← v.left, comap_comp]
    exact comap_mono _ h.left
  right := by
    rwₒ [← map_le_iff_le_comap, ← map_comp, ← v.right, map_comp, map_comap]
    exact (map_mono _ inf_le_right).trans h.right

theorem bound_bot (r : Row C) : r.Bound ⊥ ⊥ ⊥ :=
  ⟨bot_le, by rw [comap_bot, r.seq.mono.ker], by rw [map_bot]⟩

theorem Vert.bound_ker (v : r.Vert s a b c) : r.Bound a.ker b.ker c.ker :=
  v.bound_comap (bound_bot _)

theorem Bound.meet {ι : Type*} {I : Finset ι} {f g j : ι → C.Cut}
    (h : r.Bound X Y Z)
    (k : ∀ t ∈ I, r.Bound (f t) (g t) (j t)) :
    r.Bound (fmeet X I f) (fmeet Y I g) (fmeet Z I j) where
  le := (fmeet_le_self ..).trans h.le
  left := le_fmeet ((comap_mono _ (fmeet_le_self ..)).trans h.left)
    fun t ht => (comap_mono _ (fmeet_le _ _ ht)).trans (k t ht).left
  right := le_fmeet ((map_mono _ (fmeet_le_self ..)).trans h.right)
    fun t ht => (map_mono _ (fmeet_le _ _ ht)).trans (k t ht).right

theorem Bound.codim [C.Length] (h : r.Bound X Y Z) :
    r.L.codim X + r.R.codim Z ≤ r.M.codim Y := by
  refine (add_le_add (codim_anti _ h.left) (codim_anti _ h.right)).trans_eq ?_
  let q := Length.charge C
  change q r.L.full - q (r.i.comap Y) + (q r.R.full - q (r.p.map Y)) =
    q r.M.full - q Y
  rw [sub_add_sub_comm, r.add_full,
      Gr.add (show r.Gr _ Y _ from ⟨h.le, rfl, rfl⟩)]

variable [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]

theorem Bound.cross (h : r.Bound X Y Z) {N : C.Ob} {U : C.Cut} (hu : U ≤ N.full) :
    (r.map N.tensorRight).Bound (r.L.cross N X U) (r.M.cross N Y U) (r.R.cross N Z U) where
  le := cross_le_full h.le hu
  left := by
    change (r.i * N.id).comap _ ≤ _
    rw [← r.itgt, comap_mul_id_cross (r.itgt.symm ▸ h.le) hu, r.isrc]
    exact cross_mono _ _ h.left le_rfl
  right := by
    change (r.p * N.id).map _ ≤ _
    rw [← r.psrc]
    exact (r.seq.epi.map_mul_cross N.epi_id (r.psrc.symm ▸ h.le) hu).le.trans (by
      rw [r.ptgt, map_id]
      exact cross_mono _ _ h.right inf_le_left)

theorem Bound.cylinder (h : r.Bound X Y Z) (N : C.Ob) :
    (r.map N.tensorRight).Bound (X * N.full) (Y * N.full) (Z * N.full) := by
  simpa only [cross_bot_right] using h.cross (bot_le (a := N.full))

end Row

namespace Setup
variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve} {s : Finset ℕ}
  (D : Setup W P E s) {A : HMat ℕ} {v : QRow ℕ}

section Restriction

/-- Vertical factor of the rectangle. -/
def factor (q : PacketRF W P E) (A : HMat ℕ) (v : QRow ℕ)
    (B C : Box) (w : ℝ) (g : E.dyadic) (y : ℝ) : W.G.Cut :=
  (W.η.arr ((q.rf A).res B C w)).ker ⊔ q.cut A B w v g y

theorem factor_eq (q : PacketRF W P E) {c : ℝ}
    (core : q.Core s c)
    (h : (WallDom.rat s).Valid A) (pd : A.PosDefOn s) (hv : PacketRow s v)
    (B C : Box) (w : ℝ) (g : E.dyadic) (y : ℝ) :
    factor q A v B C w g y =
      (W.η.arr ((q.rf A).res B C w)).comap (q.cut A C w v g y) := by
  have k := core.packet h pd hv
  have on := (rf_valid q A).res B C w
  have f : FanMap (W.η.ob ((q.rf A).S B w)) (W.η.ob ((q.rf A).S C w))
      (W.η.arr ((q.rf A).res B C w)) (A.span s v)
      (q.cut A B w v) (q.cut A C w v) :=
    ⟨by wt, k.fan B w, k.fan C w, k.map_res B C w⟩
  exact (f.comap g y).symm

theorem bound_factor (h : (WallDom.rat s).Valid A) (pd : A.PosDefOn s) (hv : PacketRow s v)
    (hl : D.L.Core s D.cL) (hr : D.R.Core s D.cR)
    (B C : Box) (w : ℝ) (g : E.dyadic) (y : ℝ) :
    (D.gen h B w).Bound
      (factor D.L A v B C w g y)
      (factor D.M A v B C w g y)
      (factor D.R A v B C w g y) := by
  rw [factor_eq _ hl h pd hv, factor_eq _ D.sharp.basic.toCore h pd hv,
    factor_eq _ hr h pd hv]
  exact ((D.vert_res h B C w).map W.η).bound_comap (D.gr h hv C w g y).bound

end Restriction

theorem dbPrice (hl : D.L.Core s D.cL) (hr : D.R.Core s D.cR)
    (jet : ∀ c (g : E.dyadic) z, W.jet E 0 c g z ≤ (W.η.ob (W.unary 0 c)).full)
    (r : DBTest E) (h : r.Valid s) :
    D.L.dbPrice r + D.R.dbPrice r ≤ D.M.dbPrice r := by
  let N := W.η.ob (W.unary 0 r.c)
  suffices ((D.gen h.valid r.B r.w).map N.tensorRight).Bound
    (D.L.dbCut r) (D.M.dbCut r) (D.R.dbCut r) from this.codim
  apply Row.Bound.meet
  · exact ((D.vert_res h.valid _ _ _).map W.η).bound_ker.cylinder N
  · intro x _
    exact (D.bound_factor h.valid h.pd h.row hl hr _ _ _ _ _).cross (jet r.c x.g x.z)

end Setup
/-! ## Grid price

Across the grading rows, every grid kernel grades by the exact
packet grid formulas under monomorphic or epimorphic maps of fan
families. We need only regularity of the middle cut.
-/

theorem Row.Gr.qdeg {W : Coh} {r : Row W.C} {X Y Z : W.G.Cut}
    (h : (r.map W.η).Gr X Y Z) (reg : W.Reg r.M Y) :
    W.qdeg r.L X + W.qdeg r.R Z ≤ W.qdeg r.M Y := by
  have e : W.d r.L + W.d r.R = W.d r.M := r.add_full W.charge
  unfold Coh.qdeg
  rw [sub_add_sub_comm, e, ← h.left, ← h.right]
  refine sub_le_sub le_rfl ?_
  have g : r.Gr _ _ _ := ⟨reg.sat_le, rfl, rfl⟩
  unfold Coh.deg
  change _ ≤ W.charge (W.sat _ ((W.η.arr r.i).comap Y)) + _
  rw [← g.add W.charge, reg.sat_comap r.ion]
  exact add_le_add le_rfl (W.charge_le_deg (by wt) (reg.eta_map_sat r.psrc))

namespace Setup
variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve} {s : Finset ℕ}
  (D : Setup W P E s) {A : HMat ℕ} {v : QRow ℕ}
variable [WallTheory]

theorem gridPrice (r : GridTest E) (h : r.Valid s) :
    D.L.gridPrice s r + D.R.gridPrice s r ≤ D.M.gridPrice s r := by
  let row := D.gen h.valid r.B r.B.mass
  suffices row.Gr (D.L.gridCut s r) (D.M.gridCut s r) (D.R.gridCut s r) from
    this.qdeg (D.sharp.basic.grid_reg h)
  have left := D.sharpL.basic.grid_fam h r.B r.B.mass
  have middle := D.sharp.basic.grid_fam h r.B r.B.mass
  have right := D.sharpR.basic.grid_fam h r.B r.B.mass
  have inclusion := FanFamMap.mk row.ion left middle
    (fun hi g b => (D.gr h.valid (h.row _ hi) _ _ g b).map_i)
  have projection := FanFamMap.mk row.pon middle right
    (fun hi g b => (D.gr h.valid (h.row _ hi) _ _ g b).right.le)
  exact ⟨D.M.gridCut_le s r, inclusion.comap_grid_of_mono row.seq.mono _ _,
    projection.map_grid_of_epi row.seq.epi _ _⟩

theorem price [JetLaw] (r : PRTest E) (h : r.Valid s) :
    D.L.price s r + D.R.price s r ≤ D.M.price s r := by
  cases r with
  | grid r => exact D.gridPrice r h
  | db r =>
    exact D.dbPrice D.sharpL.basic.toCore D.sharpR.basic.toCore
      (fun c g z => (W.reg_jet E 0 c g z).le) r h

end Setup

/-- Across a short exact sequence of projection packets, qualitative
axioms pass to outer terms and total prices can only decrease. -/
public theorem service [WallTheory] [JetLaw] : Grading where
  grade {W} _ _ _ _ _ {P} _ {E s L M R πL πM πR cL cR i p} _
      hi hp seq left right sharp := by
    let D : Setup W P E s :=
      { L, M, R, πL, πM, πR, i, p, cL, cR, hi, hp, seq, left, right, sharp }
    exact ⟨D.sharpL, D.sharpR, D.price⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
