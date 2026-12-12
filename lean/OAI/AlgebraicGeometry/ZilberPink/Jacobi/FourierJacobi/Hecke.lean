module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Dilation

/-!
# Comparing series values by Hecke translates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

/-- Rational translations. -/
abbrev Wrat := {g : J.P // g ∈ J.P.pts ℚ ∧ c.lev g = 1}

def W1 : c.Wrat := ⟨1,(J.P.pts ℚ).one_mem,map_one _⟩

lemma wr_real (r : c.Wrat) : r.val ∈ J.P.pts ℝ :=
  QGrp.mem_pts_iff.mpr fun σ _ => QGrp.mem_pts_iff.mp r.property.1 σ (.rat _)

lemma wr_moves (r : c.Wrat) : r.val ∈ J.moves := c.dom.W_moves r.property.2 (c.wr_real r)

lemma wr_I (r : c.Wrat) : c.I r.val ∈ B.moves := c.dom.IW_moves r.property.2 (c.wr_real r)

lemma wr_m (r : c.Wrat) : c.m r.val = 1 := by rw [← c.grp.m_lev,r.property.2,map_one]

variable [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] (F : Forms c.venue)

lemma ball_ratio {j x z g} (h : (x,z) ∈ c.tube) (ne : c.ball F j x (e z) ≠ 0)
    (hg : g ∈ J.moves) (hb : c.I g ∈ B.moves) (hq : g ∈ J.P.pts ℚ) (i) :
    ∃ a : ℂ, IsAlgebraic (fld (c.venue.p (c.arc x z))) a ∧
      c.ball F i (J.act g x) (e (c.m g * z)) = a • (c.A F g *ᵥ c.ball F j x (e z)) := by
  have n : F.f j (c.arc x z) ≠ 0 := by
    rw [← c.ball_carry F j h]
    exact c.A_ne F _ ne
  obtain ⟨a,ha,v⟩ := F.ratio ⟨_,hb⟩ (c.I.pts ℚ ⟨g,hq⟩).property _ j i n
  have t : c.A F g⁻¹ *ᵥ F.f i (B.act (c.I g) (c.arc x z)) = a • F.f j (c.arc x z) := by
    change F.L.R (B.P.mat (c.I g⁻¹)) *ᵥ _ = _
    rw [map_inv]
    exact v
  obtain ⟨d,r⟩ := c.dom.arc_act hg hb h
  refine ⟨a,ha,?_⟩
  rw [c.ball_e F i d,c.ball_e F j h,loose,loose,r,
    mulVec_mulVec,← map_mul,← c.n_conj,map_mul,← mulVec_mulVec,
    ← mulVec_smul, ← mulVec_smul,← t]
  rw [mulVec_mulVec (M:=c.A F g),← map_mul,mul_inv_cancel,map_one,one_mulVec]

def bars (y v) (p : c.Wrat × F.ι) :=
  c.solo F (J.act p.1.val (c.zero y)) (c.A F p.1.val *ᵥ v) p.2

lemma bars_one (y v i) :
    c.bars F y v (c.W1,i) = c.solo F (c.zero y) v i := by
  simp only [bars,W1,PointedDomain.act_one,map_one,one_mulVec]

lemma bars_scaled {j y v z u}
    (b : c.basisVec F (c.zero y) v)
    (h : (c.zero y,z) ∈ c.tube)
    (s : c.ball F j (c.zero y) (e z) = u • v) (ne : u ≠ (0:ℂ))
    (r : c.Wrat) (i n) :
    ∃ a, IsAlgebraic (fld (c.venue.p (c.arc (c.zero y) z))) a ∧
      c.bars F y v (r,i) (e z ^ (4^n)) = a * u := by
  obtain ⟨a,ha,t⟩ := c.ball_ratio F h (s.trans_ne (smul_ne_zero ne b.2))
    (J.moves.mul_mem (c.wr_moves r) (c.dil_moves n))
    (by rw [map_mul]; exact B.moves.mul_mem (c.wr_I r) (c.Idil_moves n))
    ((J.P.pts ℚ).mul_mem r.property.1 (c.dil_rat n)) i
  obtain ⟨k,kd⟩ := c.weight F b
  have kd' : c.A F (c.dil n) *ᵥ v = ((2:ℂ)^n)^k • v := kd (dt n)
  rw [map_mul,c.wr_m,one_mul,c.m_dil,
    show (4:ℂ)^n = ((4^n:ℕ):ℂ) by norm_cast, e_nat,
    PointedDomain.act_mul (c.wr_moves r) (c.dil_moves n),c.dil_fix,s,map_mul,
    mulVec_smul,← mulVec_mulVec,kd',mulVec_smul] at t
  refine ⟨a * ((2:ℂ)^n)^k,ha.mul ?_,?_⟩
  · simpa only [map_zpow₀,map_pow,map_ofNat] using (isAlgebraic_algebraMap
      (R:=fld (c.venue.p (c.arc (c.zero y) z))) (A:=ℂ) ((2^n)^k))
  · simp only [bars,solo,Function.comp_apply,t,map_smul,
      needle_self (c.A_ne F _ b.2),smul_eq_mul,mul_one]
    ring

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
