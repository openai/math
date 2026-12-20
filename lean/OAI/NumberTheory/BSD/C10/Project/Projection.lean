module
public import OAI.NumberTheory.BSD.C10.Project.Hatch
public import OAI.NumberTheory.BSD.C10.Stage.Supply
public import OAI.NumberTheory.BSD.C10.Sec.Ranks
public import OAI.NumberTheory.BSD.C09.Vol.Master
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.DSL.RankInstall
import OAI.NumberTheory.BSD.C09.Quaternion.Det

set_option autoImplicit false

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Matrix Quaternion Matrix.Norms.Frobenius RealInnerProductSpace
open OAI.NumberTheory.ShaFiniteness Stage Transport OAI.NumberTheory.HeckeWeil.AR
open scoped Transport.External

namespace OAI.NumberTheory.BSD.C10
namespace PConfig.Hatch

variable {e : Engine} {p q : PConfig} {f : p.Emb q}
  (g : Hatch f) (x : Exit g.install.pack) {E : e.P.External}

/-- Project along a hatch exit. -/
def drop (U : Formula e p.cfg E) : Formula e q.cfg (E ⊗ₓ e.out x) :=
  (U.tr g.over.hom).exitMap g.install.face x

section
variable [e.Coherent] [FormulaLaws]

theorem drop_mono : Monotone (g.drop x (E := E)) :=
  fun _ _ h => Formula.exitMap_mono _ _ (Formula.tr_mono _ h)

theorem drop_sup (U V : Formula e p.cfg E) :
    g.drop x (U ⊔ V) = g.drop x U ⊔ g.drop x V := by
  simp only [drop, Formula.tr_sup, Formula.exitMap_sup]

theorem drop_le (U : Formula e p.cfg E) :
    g.drop x U ≤ (U.tr f.hom).cyl (e.out x) := by
  rw [drop, g.hom, ← Formula.tr_tr]
  exact (Formula.exit_gc _ _ _ _).mpr
    (Formula.tr_le_exitPull g.install.face x (U.tr f.hom))

end

variable {g}

namespace Exposes

variable {Y : QHerm q.A} {r : ℝ} {X : QHerm p.A}

/-- Choosing once the exit of this size, reusable across samples. -/
theorem exists_exit (h : g.Exposes Y r X) (hy : q.OK Y) :
    ∃ x : Exit g.install.pack, x.aux = fun _ => r := by
  have ex := g.install.exists_exit hy h.pd
  rw [h.res, ← QHerm.diagonal_const,QHerm.diag_diagonal] at ex
  exact ex

theorem critical (h : g.Exposes Y r X) (hx : x.aux = fun _ => r) :
    g.install.res Y = .diagonal x.aux := by
  rw [hx, h.res, ← QHerm.diagonal_const]
  rfl

section
variable (e) [e.Coherent]

theorem vol_pos (h : g.Exposes Y r X) (hx : x.aux = fun _ => r) :
    0 < (e.out x).lim.vol := by
  rw [g.install.vol_critical e x (h.critical x hx)]
  exact pow_pos h.pd.det_pos _

theorem vol_one (h : g.Exposes Y 1 X) (hx : x.aux = fun _ => 1) :
    (e.out x).lim.vol = 1 := by
  rw [g.install.vol_critical e x (h.critical x hx), h.res, one_smul, QHerm.det_one, one_pow]

end

theorem rank_drop [e.Good] [e.N.Master] [DSL] (h : g.Exposes Y r X)
    (hy : q.OK Y) (hx : x.aux = fun _ => r) (U : Formula e p.cfg E) :
    q.rank Y (g.drop x U) = p.rank X U * (e.out x).lim.vol := by
  rw [drop, g.install.rank_exitMap_critical hy x (h.critical x hx),
    ← g.install.vol_critical e x (h.critical x hx),
    g.over.rank_tr (g.install.ok_up hy h.pd), h.up, mul_comm]

end Exposes
end PConfig.Hatch

namespace XStage

variable {I : Idx} {Ω : Sample}

structure Recall (s : XStage I Ω) (e : Engine) (T : QHerm I) where
  t : XStage I Ω
  emb : s.Emb t
  keeps : s.Keeps t emb.emb
  F : e.External
  mem (σ : Supply e) : σ.Has F
  vol : F.lim.vol = 1
  map {E} : Formula e s.cfg E → Formula e t.cfg (E ⊗ₓ F)
  sup {E} (U V : Formula e s.cfg E) : map (U ⊔ V) = map U ⊔ map V
  le {E} (U : Formula e s.cfg E) : map U ≤ (U.tr emb.hom).cyl F
  rank {Z} (h : t.Legal Z) (x : Ω) {E} (U : Formula e s.cfg E) :
    t.p.rank (t.varX Z x) (map U) = s.p.rank (s.varX (T + Z) x) U

theorem Recall.mono {s : XStage I Ω} {e : Engine} {T : QHerm I}
    (r : s.Recall e T) (E) : Monotone (r.map (E := E)) := by
  intro a b h
  rw [← sup_eq_right, ← r.sup, sup_eq_right.mpr (@h)]

/-- Return positive-semidefinite variation. -/
theorem recall (s : XStage I Ω) (e : Engine) [e.Good] [e.N.Master]
    [DSL] (T : QHerm I) (hT : 0 ≤ T) :
    Nonempty (s.Recall e T) := by
  obtain ⟨t,f,g,hk,h,_⟩ := s.recallHatch (C := fun _ => s.B) continuous_const hT
  inhabit Ω.pts
  obtain ⟨x,hx⟩ := (h 0 default).exists_exit (t.legal_zero default)
  have hv := (h 0 default).vol_one e x hx
  refine ⟨⟨t, f, fun hs => hk hs hs.B, e.out x, fun σ => σ.out x, hv, g.drop x,
    g.drop_sup x, g.drop_le x, ?_⟩⟩
  intro Z hz w E U
  rw [(h Z w).rank_drop x (hz w) hx, hv, mul_one, add_comm T, s.varX_add]

end XStage
end OAI.NumberTheory.BSD.C10
