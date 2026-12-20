module
public import OAI.NumberTheory.BSD.C10.Match.Caps
public import OAI.NumberTheory.BSD.C10.Loss.Stage
public import OAI.NumberTheory.BSD.C10.Stage.RankTr
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Moving capped endpoints

The endpoint predicate over a rank germ persists under amplifying
and moving along selections. We also give its derivative consequences.
-/

public section
namespace OAI.NumberTheory.BSD.C10
open Filter
open scoped Topology Matrix Matrix.Norms.Frobenius

theorem CapEnds.transport {L M : Type*} {r : L → ℝ} {W : ℝ → Penalty L → ℝ}
    {r' : M → ℝ} {W' : ℝ → Penalty M → ℝ} {a b : L} {c s : ℝ}
    (h : CapEnds r W a b c s) (f : L → M)
    (hf : ∀ u t v, capCost r' W' (f u) t v = capCost r W u t v) :
    CapEnds r' W' (f a) (f b) c s where
  lo := by simp_rw [hf]; exact h.lo
  hi := by simp_rw [hf]; exact h.hi
  sat := by
    intro t v v' ht hv hv'
    rw [hf, hf]
    exact h.sat ht hv hv'

namespace XStage.Caps
variable {I : Idx} {Ω : Sample} {e : Engine} {E F : e.External}
variable {m : QHerm I → ℝ}

section
variable {s t : XStage I Ω} {K T : Formula e s.cfg E} (h : s.Caps m K T)
include h

theorem rank_zero : m 0 = s.rho 0 T - s.rho 0 K :=
  h.rank.self_of_nhds

theorem cap_zero (x : QCol I) :
    CapEnds (s.rho 0) (s.W 0 x) K T (fderiv ℝ m 0 (QHerm.rankOne x)) (e.a * ‖x‖ ^ 2) :=
  h.cap.self_of_nhds x

theorem hasFDerivAt_lo (hm : DifferentiableAt ℝ m 0) :
    HasFDerivAt (fun Z => s.rho Z K) (-(fderiv ℝ m 0)) 0 := by
  apply (hm.hasFDerivAt.const_sub (s.rho 0 T)).congr_of_eventuallyEq
  filter_upwards [h.rank, h.top] with Z hr ht
  rw [hr, ht, sub_sub_cancel]

theorem hasFDerivAt_hi :
    HasFDerivAt (fun Z => s.rho Z T) (0 : QHerm I →L[ℝ] ℝ) 0 :=
  (hasFDerivAt_const ..).congr_of_eventuallyEq h.top

theorem congr {m' : QHerm I → ℝ} (he : m =ᶠ[𝓝 0] m') :
    s.Caps m' K T where
  le := h.le
  rank := he.symm.trans h.rank
  top := h.top
  cap := by
    filter_upwards [h.cap, he.fderiv (𝕜 := ℝ)] with Z hc he
    rw [← he]
    exact hc

theorem transport (f : Formula e s.cfg E → Formula e t.cfg F)
    (hm : Monotone f)
    (hr : ∀ {Z}, t.Legal Z → ∀ V, t.rho Z (f V) = s.rho Z V)
    (hw : ∀ {Z}, t.Legal Z → ∀ x c p, t.W Z x c (Penalty.push p f) = s.W Z x c p) :
    t.Caps m (f K) (f T) where
  le := hm h.le
  rank := by
    filter_upwards [h.rank, t.legal_zero.eventually] with Z he hZ
    rw [hr hZ, hr hZ]; exact he
  top := by
    filter_upwards [h.top, t.legal_zero.eventually] with Z he hZ
    rw [hr hZ, hr t.legal_zero]; exact he
  cap := by
    filter_upwards [h.cap, t.legal_zero.eventually] with Z hc hZ x
    exact (hc x).transport f (capCost_transport f (hr hZ) (hw hZ x))

variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI]

theorem grow (p : E.Slot F) (hv : F.lim.vol = E.lim.vol) :
    s.Caps m (K.grow p) (T.grow p) := by
  have he : F.lim.vol = E.lim.vol * 1 := hv.trans (mul_one _).symm
  refine h.transport _ (Formula.grow_mono p) ?_ ?_
  · intro Z _ V
    rw [rho_grow _ _ _ he, mul_one]
  · intro Z hZ x c P
    rw [W_grow _ hZ _ _ he, mul_one]

theorem tr [DSL] (f : s.Emb t) :
    t.Caps m (K.tr f.hom) (T.tr f.hom) :=
  h.transport _ (Formula.tr_mono f.hom) f.rho_tr f.W_tr

end

theorem lift [e.Good] [e.N.Master] [e.Queryable] [QueryAPI] [DSL]
    {S : XSystem e Ω} {i j : S.Sel} {K T : S.Tpl i I E}
    (h : (S.space i I).Caps m K T) (g : i ≤ j) :
    (S.space j I).Caps m (S.lift g K) (S.lift g T) :=
  (h.tr (S.stepPow g I)).grow (S.liftSlot g I E) (by simp only [XSystem.total_vol])

end XStage.Caps
end OAI.NumberTheory.BSD.C10
