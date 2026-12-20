module
public import OAI.NumberTheory.BSD.C10.Project.Snapshot
import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.C10.Project.Rays
import OAI.NumberTheory.BSD.C10.Loss.Stage
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Recovery on a stage: stopping-point calculation

Start with a Decouple step, with remaining variation length l.
A `Brake` holds the endpoint rank (at l) as of an earlier endpoint d,
and is sharp along [0,d]. Choose a point where trace is high enough.

Result: shifted snapshot. Separate hatch arguments construct the
brake and restore an actual snapshot.
-/

set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Transport Filter Topology Set
open scoped Matrix Quaternion Matrix.Norms.Frobenius
open scoped Transport.External

namespace OAI.NumberTheory.BSD.C10

open Project

variable {I : Idx} {Ω : Sample} {e : Engine} {E : e.External}

namespace Formula

variable {c : Cfg} {G H : e.External}

@[expose] public def roll (U : Formula e c ((E ⊗ₓ G) ⊗ₓ H)) : Formula e c (E ⊗ₓ (G ⊗ₓ H)) :=
  U.map (E.assoc G H).hom

public theorem roll_cyl_cyl (U : Formula e c E) :
    ((U.cyl G).cyl H).roll = U.cyl (G ⊗ₓ H) := by
  rw [roll, ← grow_iso, ← grow_left, ← grow_left, ← grow_left]
  rw [← grow_comp, ← grow_comp]
  congr 1
  simp

public theorem roll_sup (U V : Formula e c ((E ⊗ₓ G) ⊗ₓ H)) :
    (U ⊔ V).roll = U.roll ⊔ V.roll := by
  simp only [roll, ← grow_iso, grow_sup]

public theorem roll_le {U V : Formula e c ((E ⊗ₓ G) ⊗ₓ H)} (h : U ≤ V) :
    U.roll ≤ V.roll := by
  rw [← sup_eq_right, ← roll_sup, sup_eq_right.mpr h]

public theorem cyl_le_cyl_brake {U V : Formula e c E} (h : U ≤ V) :
    U.cyl G ≤ V.cyl G := by
  rw [← grow_left, ← grow_left]
  exact grow_mono _ h

end Formula
namespace XStage

variable (r : XStage I Ω)

@[expose] public section

theorem rho_roll {G H : e.External} (Z) (U : Formula e r.cfg ((E ⊗ₓ G) ⊗ₓ H)) :
    r.rho Z U.roll = r.rho Z U :=
  r.rho_iso Z U (E.assoc G H)

theorem Sharp.roll {r} {G H : e.External} {U : Formula e r.cfg ((E ⊗ₓ G) ⊗ₓ H)}
    {Q} (h : (r : XStage I Ω).Sharp U Q) :
    r.Sharp U.roll Q :=
  h.iso (E.assoc G H)

theorem scalar_legal_brake {a : ℝ} (ha : 0 ≤ a) : r.Legal (a • 1) :=
  r.legal_of_nonneg (smul_nonneg ha QHerm.pd_one.nonneg)

structure Brake (W : Formula e r.cfg E) (l d : ℝ) where
  t : XStage I Ω
  f : r.Emb t
  keeps : r.Keeps t f.emb
  G : e.External
  mem (S : Supply e) : S.Has G
  vol : G.lim.vol = 1
  U : Formula e t.cfg (E ⊗ₓ G)
  le : U ≤ (W.tr f.hom).cyl G
  endpoint : t.rho (d • 1) U = r.rho (l • 1) W
  sharp {a : ℝ} (ha : a ∈ Icc 0 d) :
    ∃ Q, (t.shift _ (t.scalar_legal_brake ha.1)).Sharp U Q

/-- Shifted snapshot. -/
structure Stop (κ s : ℝ) (V : Formula e r.cfg E) (b : ℝ) where
  t : XStage I Ω
  a : ℝ
  ha : a ∈ Icc 0 s
  f : r.p.Emb t.p
  keeps : r.Keeps t f
  B : t.B.submatrix f.anc id = r.B
  X (x) : (t.X x).submatrix f.anc = r.varX (a • 1) x
  G : e.External
  mem (S : Supply e) : S.Has G
  vol : G.lim.vol = 1
  U : Formula e t.cfg (E ⊗ₓ G)
  Q : QHerm I
  sharp : t.Sharp U Q
  trace : -b ≤ (1 - 2 * κ) * Q.trace
  bound (W : Formula e r.cfg E) :
    2 * t.rho 0 (U ⊔ (W.tr f.hom).cyl G) - t.rho 0 U - r.rho 0 W ≤ r.rhoDist V W + s * b

end

namespace Brake

variable [DSL] [e.Good] [e.N.Master]
variable {r} {W : Formula e r.cfg E} {l d : ℝ} (j : r.Brake W l d)

theorem start : j.t.rho 0 j.U ≤ r.rho 0 W := by
  refine (j.t.rho_mono _ j.le).trans_eq ?_
  rw [rho_cyl, j.vol, mul_one, j.f.rho_tr j.t.legal_zero]

theorem lower {a} (ha : a ∈ Icc 0 d) :
    r.rho (l • 1) W ≤ j.t.rho (a • 1) j.U := by
  rw [← j.endpoint]
  exact j.t.rho_antitone j.U (j.t.scalar_legal_brake ha.1)
    (smul_le_smul_of_nonneg_right ha.2 QHerm.pd_one.nonneg)

theorem point (hd : 0 < d) :
    ∃ a, ∃ ha : a ∈ Icc 0 d, ∃ Q,
      (j.t.shift _ (j.t.scalar_legal_brake ha.1)).Sharp j.U Q ∧
      r.rho (l • 1) W - r.rho 0 W ≤ d * Q.trace := by
  have hc : ContinuousOn (fun a => j.t.rho (a • 1) j.U) (Icc 0 d) :=
    (j.t.rho_continuousOn j.U).comp (by fun_prop) (fun _ ha => j.t.scalar_legal_brake ha.1)
  obtain ⟨a,ha,h⟩ := choose_point hd hc
  have ha' := Ico_subset_Icc_self ha
  obtain ⟨Q,hQ⟩ := j.sharp ha'
  refine ⟨a, ha', Q, hQ, ?_⟩
  rw [j.endpoint, zero_smul] at h
  refine le_trans (sub_le_sub_left j.start _) (h ?_)
  simp only [add_smul]
  simpa only [QHerm.inner_one, shift_rho] using hQ.deriv QHerm.pd_one.nonneg

end Brake
end XStage

namespace Project

open XStage

variable {r : XStage I Ω} {κ C u s w : ℝ}
    (D : Decouple.Step e r E κ C u κ s w) (V : Formula e r.cfg E)

variable [DSL] [e.Good] [e.N.Master]

theorem step_upper :
    D.t.rho 0 (D.J V) ≤ r.rho 0 V + s * κ * E.lim.vol := by
  have h := Ω.mean_mono (g := fun x => r.p.rank (r.X x) V + s * κ * E.lim.vol)
    (D.t.rank_continuous_zero (D.J V))
    ((r.rank_continuous_zero V).add continuous_const) (D.upper V)
  simpa only [rho_zero, Sample.mean_add, Sample.mean_const] using h

variable [QueryAPI] [e.Queryable]

theorem step_lower (hl : 0 ≤ (1 - κ) * s) :
    r.rho 0 V + 2 * s * κ * E.lim.vol - s * r.cost κ C u w V ≤
      D.t.rho (((1 - κ) * s) • 1) (D.J V) := by
  let f (u : ℝ) (x : Ω) := ∑ i, r.p.F (r.X x) (r.B * QCol.e i) V u u
  have hc (u) : Continuous (f u) := continuous_finsetSum _ fun i _ => by
    simpa only [varX_zero] using r.F_continuous_sample r.legal_zero (QCol.e i) V u u
  have hm (u) : Ω.mean (f u) = r.totalF V u := by
    simp only [f,totalF,F_eq,Sample.mean_sum,varX_zero]
  have h := Ω.mean_mono (f := fun x => r.p.rank (r.X x) V -
    s * ((1 + κ) * f u x + C * (f w x - f u x)) - s * κ * E.lim.vol)
    (((r.rank_continuous_zero V).sub (continuous_const.mul
      ((continuous_const.mul (hc u)).add (continuous_const.mul ((hc w).sub (hc u)))))).sub
        continuous_const)
    (D.t.rank_continuous (D.t.scalar_legal_brake hl) (D.J V)) (D.lower V)
  simp only [Sample.mean_sub, Sample.mean_const_mul, Sample.mean_add, hm,
    Sample.mean_const] at h
  refine le_of_eq_of_le ?_ h
  rw [cost, bill, rho_zero]
  ring

variable (j : D.t.Brake (D.J V) ((1 - κ) * s) ((1 - 2 * κ) * s))

omit [QueryAPI] [e.Queryable] in
theorem step_join {a : ℝ} (ha : 0 ≤ a) (W : Formula e r.cfg E) :
    j.t.rho (a • 1)
      (j.U.roll ⊔ (W.tr (D.emb.trans j.f.emb).hom).cyl (D.G ⊗ₓ j.G)) ≤
    r.rho 0 (V ⊔ W) + s * κ * E.lim.vol := by
  refine (j.t.rho_antitone _ j.t.legal_zero (smul_nonneg ha QHerm.pd_one.nonneg)).trans ?_
  rw [← Formula.roll_cyl_cyl, ← Formula.roll_sup, rho_roll]
  refine le_trans ?_ (step_upper D (V ⊔ W))
  let Y := ((D.J (V ⊔ W)).tr j.f.hom).cyl j.G
  have h : j.t.rho 0 Y = D.t.rho 0 (D.J (V ⊔ W)) := by
    unfold Y
    rw [rho_cyl, j.vol, mul_one, j.f.rho_tr j.t.legal_zero]
  rw [← h]
  refine j.t.rho_mono _ (sup_le (j.le.trans ?_) ?_)
  · exact Formula.cyl_le_cyl_brake (Formula.tr_mono _ (D.mono le_sup_left))
  · exact Formula.cyl_le_cyl_brake
      (Formula.tr_mono j.f.hom ((D.le W).trans (D.mono le_sup_right)))

include j in
theorem stop (hk : 0 < κ) (hk' : 2 * κ < 1) (hs : 0 < s) :
    Nonempty (r.Stop κ s V (r.cost κ C u w V)) := by
  have hl := step_lower D V (by cash only [hk',hs])
  obtain ⟨a,ha,Q,hQ,htr⟩ := j.point (mul_pos (sub_pos.mpr hk') hs)
  have keeps : r.Keeps D.t D.emb := D.split
  refine ⟨{
    t := j.t.shift _ (j.t.scalar_legal_brake ha.1)
    a := κ * s + a
    ha := by constructor <;> cash only [ha.1,ha.2,hk,hs]
    f := D.emb.trans j.f.emb
    keeps := Keeps.shift (keeps.trans j.keeps) _
    B := by rw [← D.B,← j.f.B]; rfl
    X := ?_
    G := D.G ⊗ₓ j.G
    mem := fun S => (D.amp S).tens (j.mem S)
    vol := by rw [External.tens_lim,TensorVol.vol_tens,D.vol,j.vol,mul_one]
    U := j.U.roll
    Q := Q
    sharp := hQ.roll
    trace := by cash only [hs,hk,hl,step_upper D V,htr,E.lim.vol_nonneg]
    bound := ?_ }⟩
  · intro x
    change ((j.t.varX _ x).submatrix j.f.anc).submatrix D.emb.anc = _
    rw [j.f.varX, add_smul, varX_add, varX, QHerm.submatrix_add, D.X, ← D.B]
    rfl
  · intro W
    rw [shift_rho,shift_rho,add_zero,rho_roll,rhoDist]
    cash only [hl,j.lower ha,step_join D V j ha.1 W]

end Project

variable (e) [DSL] [QueryAPI] [Decouple] [e.Good] [e.N.Master] [e.Queryable]

public theorem snapshots_of_brake_restore
    (brake : ∀ {I Ω} (r : XStage I Ω) {E} (V : Formula e r.cfg E)
      {l d : ℝ}, 0 < d → d < l → Nonempty (r.Brake V l d))
    (restore : ∀ {I Ω} {r : XStage I Ω} {E} {V : Formula e r.cfg E}
      {κ s b}, r.Stop κ s V b → Nonempty (r.Snapshot κ s V b)) :
    Snapshots e := by
  intro I κ hk hk'
  obtain ⟨C,hC,h⟩ := Decouple.recover e I ⟨hk,by cash only [hk']⟩
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro u hu
  filter_upwards [h u hu κ hk, self_mem_nhdsWithin] with s h hs
  obtain ⟨w,hw,h⟩ := h
  refine ⟨w,hw,?_⟩
  intro Ω r E V
  have hs : 0 < s := hs
  obtain ⟨D⟩ := h Ω r E
  obtain ⟨j⟩ := brake D.t (D.J V) (l := (1 - κ) * s)
    (mul_pos (sub_pos.mpr hk') hs) (by cash only [hk,hs])
  obtain ⟨g⟩ := stop D V j hk hk' hs
  exact restore g

end OAI.NumberTheory.BSD.C10
