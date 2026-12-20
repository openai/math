module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanRat
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.UnaryAPI

/-!
# Facts for the tests

Grid families, cut bounds and equivalence for the price requirements.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {P : GoodSet} {E : Curve} {s : Finset ℕ} {c : ℝ}

lemma PacketRow.rat_span {v A} (h : PacketRow s v) (a : (WallDom.rat s).Valid A) :
    RatReal (A.span s v) :=
  HMat.EntriesIn.ratReal_span a.2 h.entries s

namespace GridTest.Valid
variable {r : GridTest E} (h : r.Valid s)
include h

lemma a_pos {i} (hi : i ∈ r.I) : 0 < r.a s i := (h.row _ hi).span_pos h.pd

lemma a_rat {i} (hi : i ∈ r.I) : RatReal (r.a s i) := (h.row _ hi).rat_span h.valid

lemma depth_rat {i} (hi : i ∈ r.I) :
    RatReal (PacketGrid.depth (r.a s i) r.n) :=
  (h.a_rat hi).div (((RatReal.ofNat _).pow _).pow _)

end GridTest.Valid

namespace PacketRF

section Grid
variable [W.Zonal] [W.RRegular P] {q : PacketRF W P E} {r : GridTest E}

lemma Laws.gridFam (h : q.Laws s c) (hr : r.Valid s) :
    (q.rf r.A).IsRFPacketFam P r.I (r.a s) (fun i => q.packet r.A (r.v i)) := by
  refine ⟨fun hi => h.packet hr.valid hr.pd (hr.row _ hi),
     fun B w => ⟨bot_le, fun hi => (h.packet hr.valid hr.pd (hr.row _ hi)).fan B w, ?_⟩⟩
  intro i j hi hj ne g d
  rcases hr.shape with n | ⟨diag, f, maps, inj, eq⟩
  · exact (ne (Finset.card_le_one.mp n.le i hi j hj)).elim
  unfold GridTest.a
  rw [eq i hi, eq j hj, hr.pd.span_unitRow (fun _ hij => diag hij) (maps hi)]
  exact (h.fam hr.valid hr.pd diag B w).stable (maps hi) (maps hj) (ne ∘ inj hi hj) g d

lemma Laws.grid_fam (h : q.Laws s c) (hr : r.Valid s) (B w) :
    IsFanFam ⊥ (q.gS r.A B w).full r.I (r.a s) (fun i => q.cut r.A B w (r.v i)) :=
  (h.gridFam hr).fam B w

lemma Basic.grid_reg (h : q.Basic s c) (hr : r.Valid s) :
    W.Reg (q.S r.A r.B r.B.mass) (q.gridCut s r) := by
  refine fmeet_mem (fun _ _ => Coh.Reg.inf) (q.bundle_S ..).reg_full ?_
  intro g _
  refine fjoin_mem (fun _ _ => Coh.Reg.sup) (q.bundle_S ..).reg_bot ?_
  intro i _
  exact h.reg hr.valid (hr.row _ i.property) _ _ _ (hr.depth_rat i.property)

end Grid

lemma gridCut_le [W.Here] [W.RRegular P] (q : PacketRF W P E) (s) (r : GridTest E) :
    q.gridCut s r ≤ (q.gS r.A r.B r.B.mass).full :=
  fmeet_le_self ..

lemma rf_laws [W.Here] [W.RRegular P] (q : PacketRF W P E) (A) : (q.rf A).IsRF P :=
  W.isRF _

variable [W.Coords] [W.RRegular P] (q : PacketRF W P E)

lemma dbPref_le (A B w c u) :
    (q.rf A).dbPref B w c u ≤ ((q.rf A).dbAmbient B w c).full := by
  refine Cut.mul_le_full ?_ le_rfl
  refine Arr.ker_le_full _ |>.trans (le_of_eq ?_)
  exact congrArg Ob.full (W.η.arr_on (((q.rf_laws A).res_hom _ _).on _)).src

lemma dbCut_le (r : DBTest E) :
    q.dbCut r ≤ ((q.rf r.A).dbAmbient r.B r.w r.c).full :=
  (fmeet_le_self ..).trans (q.dbPref_le ..)

lemma dbPrice_nonneg (r : DBTest E) : 0 ≤ q.dbPrice r := Ob.codim_nonneg (q.dbCut_le r)

variable {q}

namespace Core

variable (h : q.Core s c)
include h

lemma rk_dbAmbient {r : DBTest E} (hr : r.Valid s) :
    ((q.rf r.A).dbAmbient r.B r.w r.c).rk = c * r.B.mass * (r.A.restr s).detP * r.c := by
  rw [Table.dbAmbient, Ob.rk_mul]
  change (q.gS r.A r.B r.w).rk * W.r (W.unary 0 r.c) = _
  rw [h.rk_gS hr.valid, W.r_unary, max_eq_left hr.pos.le]

lemma grid_target {r : GridTest E} (hr : r.Valid s) (K) :
    c * (PRTest.grid r).target s K = (q.gS r.A r.B r.B.mass).rk *
      PacketGrid.bound r.B K (r.a s) r.I r.n := by
  rw [h.rk_gS hr.valid, PRTest.target, GridTest.target]
  ring

lemma db_target {r : DBTest E} (hr : r.Valid s) (K) :
    c * (PRTest.db r).target s K = ((q.rf r.A).dbAmbient r.B r.w r.c).rk *
      DiagBound.frac r.B (r.A.span s r.v) r.c r.u r.t r.anchors r.d := by
  rw [h.rk_dbAmbient hr, PRTest.target, DBTest.target]
  ring

lemma priceBound_iff' {K} :
    q.PriceBound s c K ↔
      (∀ ⦃r : GridTest E⦄, r.Valid s →
        q.gridPrice s r ≤ (q.gS r.A r.B r.B.mass).rk *
          PacketGrid.bound r.B K (r.a s) r.I r.n) ∧
      ∀ ⦃A v⦄, (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
      ∀ ⦃t⦄, 0 < t → RatReal t → ∀ B w,
        (q.rf A).PacketDB (A.span s v) (q.packet A v) B w t := by
  constructor
  · intro pb
    constructor
    · intro r hr
      rw [← h.grid_target hr]
      exact pb (r := .grid r) hr
    intro A v a pd hv c' pos rt B w u t anchors d diag tests allowed
    let r : DBTest E := ⟨A, B, w, v, c', u, t, anchors, d, tests⟩
    have hr : r.Valid s := ⟨a, pd, hv, pos, rt, diag, allowed⟩
    refine ⟨q.dbCut r, q.dbCut_le r, fmeet_le_self .., fun _ hi => fmeet_le _ _ hi, ?_⟩
    exact (pb (r := .db r) hr).trans (h.db_target hr K).le
  · rintro ⟨g, b⟩ (r | r) hr
    · rw [h.grid_target hr]
      exact g hr
    · change r.Valid s at hr
      obtain ⟨x, _, hx, rect, lt⟩ := b hr.valid hr.pd hr.row hr.pos hr.rat r.B r.w hr.diag hr.allowed
      have le : x ≤ q.dbCut r := le_fmeet hx rect
      rw [h.db_target hr]
      exact ((Ob.codim_anti _) le).trans lt

end Core

lemma Core.dbPrice_zero (h : q.Core s 0) {r : DBTest E} (hr : r.Valid s) : q.dbPrice r = 0 :=
  le_antisymm ((Ob.codim_le _ _).trans (by rw [h.rk_dbAmbient hr]; simp)) (q.dbPrice_nonneg r)

end PacketRF

/-! ## Single-site grid -/

/-- A singleton grid test. -/
def GridTest.point (A : HMat ℕ) (v : QRow ℕ) (B : Box)
    {n : ℕ} (g : E.grid (2 ^ n)) : GridTest E :=
  ⟨A, B, {0}, fun _ => v, n, {fun _ => g}⟩

variable {n : ℕ} {A : HMat ℕ} {v : QRow ℕ}

lemma GridTest.valid_point (a : (WallDom.rat s).Valid A)
    (pd : A.PosDefOn s) (hv : PacketRow s v) (hn : 0 < n) (B : Box) (g : E.grid (2 ^ n)) :
    (point A v B g).Valid s :=
  ⟨a, pd, fun _ _ => hv, .inl (Finset.card_singleton _), hn⟩

namespace PacketRF.Core

open PacketGrid

lemma gridCut_point [W.Zonal] [W.RRegular P] {q : PacketRF W P E} (h : q.Core s c)
    (a : (WallDom.rat s).Valid A) (hv : PacketRow s v)
    (B : Box) (g : E.grid (2 ^ n)) :
    q.gridCut s (.point A v B g) = q.cut A B B.mass v (label g) (depth (A.span s v) n) := by
  have ae : ({0} : Finset ℕ).attach = {⟨0, by simp⟩} := rfl
  simp only [gridCut, GridTest.point, ker, kerSet, Set.Finite.toFinset_singleton,
    fmeet_singleton, cell, cellKer, ae, fjoin_singleton,
    sup_bot_eq, single, GridTest.a]
  exact inf_eq_left.mpr (h.le a hv ..)

lemma point_bound [W.Coords] [W.RRegular P] {q : PacketRF W P E} {K} (h : q.Core s c)
    (pb : q.PriceBound s c K)
    (a : (WallDom.rat s).Valid A) (pd : A.PosDefOn s) (hv : PacketRow s v)
    (hn : 0 < n) (B : Box) (g : E.grid (2 ^ n)) :
    W.qdeg (q.S A B B.mass) (q.cut A B B.mass v (label g) (depth (A.span s v) n)) ≤
      (q.gS A B B.mass).rk *
        (K * B.nuLo * n * (B.h / B.ell + depth (A.span s v) n)) := by
  have le := (h.priceBound_iff'.mp pb).1 (GridTest.valid_point a pd hv hn B g)
  rw [gridPrice, h.gridCut_point a hv] at le
  simpa only [bound, GridTest.a, GridTest.point, Finset.sum_singleton] using le

end PacketRF.Core
end OAI.NumberTheory.BSD.RADCOM
