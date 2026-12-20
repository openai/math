module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.InputTask
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.WidthAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.BridgeAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAssociated
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Sites
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Tri
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-!
# Supplying CouplingInput

Use bilateral torsion sites and literal walls; apply the ordinary
width kernels through the finite-level bridge.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Filter

namespace MakeInput

variable {T : Tower} [T.Bridge] {c : Color} {s : Finset ℕ}
variable {A B G : HMat ℕ} {D : ℕ}

structure At (s : Finset ℕ) (D : ℕ) (A : HMat ℕ) : Prop where
  std : (D^2 • A).Standard True color
  support : (D^2 • A).On s

theorem eventually_at (hc : ∀ i ∈ s, color i = c) (ha : (WallDom.rat s).Valid A) :
    ∀ᶠ D in divFilter, At s D A := by
  filter_upwards [(ha.allowed hc).eventually_doubled_sq] with D h
  exact ⟨h.standard, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ha.on.smul _⟩

theorem sub_std (ha : At s D A) (hb : At s D B) :
    (D^2 • (A-B)).Standard True color := by
  rw [smul_sub]
  exact ha.std.sub hb.std

theorem pd (d : 0 < D) (h : A.PosDefOn s) : (D^2 • A).PosDefOn s := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact h.smul (by positivity)

theorem dim [Curve.WidthRank] (hc : ∀ i ∈ s, color i = c) (ha : (WallDom.rat s).Valid A)
    (hp : A.PosDefOn s) :
    ∀ᶠ D in divFilter,
      ↑(Module.finrank KB (T.level D A)) = ((D : ℕ) : ℝ) ^ (2 * s.card) * (A.restr s).det := by
  filter_upwards [divFilter.eventually_pos, eventually_at hc ha] with D d a
  rw [(T.levelEquiv d a.std).finrank_eq]
  refine (Curve.WidthRank.finrank T.E kbI a.std a.support (pd d hp)).trans ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, HMat.smul_restr, HMat.det_smul]
  simp [Nat.card_eq_fintype_card, pow_mul]

/-- Lift a kernel decomposition through the bridge. -/
theorem decomposition (d : 0 < D) (ha : At s D A) (hb : At s D B) (hg : At s D G)
    {x u v : T.X.Fn} (hu : u ∈ (T.levelLine D B).sects) (hv : v ∈ (T.levelLine D G).sects)
    (h : ∃ a ∈ (T.E.width kbI color (D^2 • A - D^2 • B)).sects,
      ∃ b ∈ (T.E.width kbI color (D^2 • A - D^2 • G)).sects, x = u*a + v*b) :
    ∃ a ∈ T.level D (A-B), ∃ b ∈ T.level D (A-G),
      T.ofLevel D A x = T.ofLevel D B u * a + T.ofLevel D G v * b := by
  rw [← smul_sub, ← smul_sub] at h
  obtain ⟨a, h₁, b, h₂, rfl⟩ := h
  have b' := sub_std ha hb
  have g' := sub_std ha hg
  refine ⟨_, T.ofLevel_mem d b' a, _, T.ofLevel_mem d g' b, ?_⟩
  rw [← T.ofLevel_mul d hb.std b' hu h₁, ← T.ofLevel_mul d hg.std g' hv h₂]
  rw [add_sub_cancel, add_sub_cancel, map_add]

theorem cover [Curve.WidthKernel] [T.Levels] (hc : ∀ i ∈ s, color i = c)
    (ha : (WallDom.rat s).Valid A) (hb : (WallDom.rat s).Valid B)
    (hg : (WallDom.rat s).Valid G) (hp : A.PosDefOn s) :
    ∀ᶠ D in divFilter, ∀ u ∈ T.level D B, ∀ v ∈ T.level D G, T.Bpf u v →
      ∀ h ∈ T.level D (A + B + G),
      ∃ f ∈ T.level D (A + B), ∃ g ∈ T.level D (A + G), h = v * f + u * g := by
  filter_upwards [divFilter.eventually_pos, eventually_at hc ((ha.add hb).add hg),
    eventually_at hc hb, eventually_at hc hg] with D d a b g u hu v hv bp h hh
  have hp' : (D^2 • (A+B+G) - D^2 • B - D^2 • G).PosDefOn s := by
    rw [← smul_sub, ← smul_sub, sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
    exact pd d hp
  have m := T.levelSection_mem D B u
  have n := T.levelSection_mem D G v
  have z := decomposition d a b g m n (Curve.WidthKernel.bpf a.std b.std g.std a.support b.support
    g.support hp' m n ((T.levelSection_bpf hu hv).mpr bp) (T.levelSection_mem _ _ h))
  rw [T.ofLevel_levelSection hu, T.ofLevel_levelSection hv, T.ofLevel_levelSection hh,
      add_sub_cancel_right, show A+B+G-B = A+G by abel] at z
  obtain ⟨x,xm,y,ym,e⟩ := z
  exact ⟨y,ym,x,xm,e.trans (add_comm _ _)⟩

-- Clear denominators once per row (using 1 on integral rows).

abbrev IntRow (c : Color) (v : QRow ℕ) :=
  v.Integral True (fun _ => c) color

open Classical in
def denom (c : Color) (v : QRow ℕ) : ℕ :=
  if IntRow c v then 1 else Classical.epsilon fun n => 0 < n ∧ IntRow c (n • v)

def row (c : Color) (v : QRow ℕ) : QRow ℕ := denom c v • v

theorem clear (hc : ∀ i ∈ s, color i = c)
    {v} (h : (WallDom.rat s).Ray v) : 0 < denom c v ∧ IntRow c (row c v) := by
  unfold row denom
  split
  · simp [*]
  · exact Classical.epsilon_spec ((divFilter.eventually_pos.and
      (h.coeff hc).eventually_integral).exists)

def thickness (c : Color) (p : Wall ℤ) : ℚ :=
  (Classical.epsilon fun r : ℚ => (r : ℝ) = p.t) / (denom c p.v : ℚ)^2

variable {p q : Wall ℤ}

theorem thickness_cast (c : Color) (r : RatReal p.t) :
    (thickness c p : ℝ) = p.t / (denom c p.v : ℝ)^2 := by
  unfold thickness
  push_cast
  rw [Classical.epsilon_spec r]

theorem thick_nonneg (c : Color) (hp : (WallDom.rat s).Step p) : 0 ≤ thickness c p := by
  rw [← Rat.cast_nonneg (K := ℝ), thickness_cast c hp.scalar]
  exact div_nonneg hp.nonneg (sq_nonneg _)

theorem reweight (hc : ∀ i ∈ s, color i = c)
    (hp : (WallDom.rat s).Step p) :
    thickness c p • (row c p.v).sq = p.wt := by
  have d := (clear hc hp.ray).1
  rw [row, ← Nat.cast_smul_eq_nsmul ℝ, QMat.sq_smul, ← Rat.cast_smul_eq_qsmul ℝ,
    thickness_cast c hp.scalar, smul_smul, div_mul_cancel₀ _ (by positivity)]
  rfl

theorem thick_add (c : Color) (hp : (WallDom.rat s).Step p)
    (hq : (WallDom.rat s).Step q) (same : p.Same q) :
    thickness c (p + q) = thickness c p + thickness c q := by
  apply Rat.cast_injective (α := ℝ)
  have r := (WallDom.rat_closed s).step_add hp hq
  rw [Rat.cast_add, thickness_cast c r.scalar, thickness_cast c hp.scalar,
    thickness_cast c hq.scalar, ← same.1, ← add_div]
  rfl

-- Wall sections

structure Sites (T : Tower) (c : Color) where
  pt : ℤ → (c.curve T.E).Point KB
  inj : Function.Injective pt
  zero : pt 0 = 0
  neg (j) : pt (-j) = -pt j
  tors (j) : IsOfFinAddOrder (pt j)

namespace Sites

variable (S : Sites T c)

/-- Literal wall at given denominator. -/
def wall (p : Wall ℤ) (D : ℕ) : T.X.Fn :=
  LitMult.wall T.E c (row c p.v) (S.pt p.j) (thickness c p) D

def sigma (D : ℕ) (p : Wall ℤ) : T.A := T.ofLevel D p.wt (S.wall p D)

theorem mem (hc : ∀ i ∈ s, color i = c) (hp : (WallDom.rat s).Step p) :
    ∀ᶠ D in divFilter, S.sigma D p ∈ T.level D p.wt := by
  filter_upwards [divFilter.eventually_pos, eventually_at hc hp.wt] with D d a
  exact T.ofLevel_mem d a.std _

variable [LitMult.Arithmetic]

omit [T.Bridge] in
theorem wall_mem (hc : ∀ i ∈ s, color i = c) (hp : (WallDom.rat s).Step p) :
    ∀ᶠ D in divFilter, S.wall p D ∈ (T.levelLine D p.wt).sects := by
  rw [← reweight hc hp]
  exact (LitMult.good_wall _ (clear hc hp.ray).2 (S.tors p.j) (thick_nonneg c hp)).mem

theorem sigma_zero (hc : ∀ i ∈ s, color i = c) (hp : (WallDom.rat s).Step p) (h : p.t = 0) :
    ∀ᶠ D in divFilter, S.sigma D p = 1 := by
  have e : thickness c p = 0 := by
    apply Rat.cast_injective (α := ℝ)
    rw [thickness_cast c hp.scalar, h, zero_div, Rat.cast_zero]
  filter_upwards [divFilter.eventually_pos,
    LitMult.wall_zero T.E (clear hc hp.ray).2 (S.tors p.j)] with D d ht
  rw [sigma, Wall.wt_zero h, wall, e, ht]
  exact T.ofLevel_one d

theorem sigma_add (hc : ∀ i ∈ s, color i = c) (hp : (WallDom.rat s).Step p)
    (hq : (WallDom.rat s).Step q) (same : p.Same q) :
    ∀ᶠ D in divFilter, S.sigma D (p+q) = S.sigma D p * S.sigma D q := by
  filter_upwards [divFilter.eventually_pos, eventually_at hc hp.wt, eventually_at hc hq.wt,
    S.wall_mem hc hp, S.wall_mem hc hq,
    LitMult.wall_add T.E (clear hc hp.ray).2 (S.tors p.j) (thick_nonneg c hp) (thick_nonneg c hq)]
    with D d a b x y add
  unfold sigma
  rw [← T.ofLevel_mul d a.std b.std x y, same.wt_add]
  apply congrArg
  unfold wall
  rw [thick_add c hp hq same, ← same.1, ← same.2]
  exact add

theorem sigma_alt (hc : ∀ i ∈ s, color i = c) (hp : (WallDom.rat s).Step p)
    (hq : (WallDom.rat s).Step q) (alt : p.Alt q) :
    ∀ᶠ D in divFilter, T.Bpf (S.sigma D p) (S.sigma D q) := by
  filter_upwards [divFilter.eventually_pos, eventually_at hc hp.wt, eventually_at hc hq.wt,
    S.wall_mem hc hp, S.wall_mem hc hq,
    LitMult.eventually_bpf_wall T.E (clear hc hp.ray).2 (S.tors p.j) (S.tors q.j)
      (thick_nonneg c hp) (thick_nonneg c hq) (S.inj.ne alt.2)] with D d a b x y bp
  apply (T.ofLevel_bpf d a.std b.std x y).mpr
  unfold wall
  rw [← alt.1]
  exact bp

-- Triangle

/-- Multiplicity. -/
def ord (c : Color) (p : Wall ℤ) (D : ℕ) := LitMult.k (thickness c p) D

omit [LitMult.Arithmetic] in
theorem ord_cast (hp : (WallDom.rat s).Step p) (hv : IntRow c p.v) :
    ∀ᶠ D in divFilter, (ord c p D : ℝ) = p.t * D^2 := by
  filter_upwards [LitMult.eventually_k_real (thick_nonneg c hp)] with D h
  rw [ord, h, thickness_cast c hp.scalar, denom, ite_eq_left hv]
  simp

omit [T.Bridge] in
theorem associated (hp : (WallDom.rat s).Step p) (hv : IntRow c p.v) :
    ∀ᶠ D in divFilter, Associated (S.wall p D)
      ((T.E.row kbI c color p.v).comap ((c.curve T.E).zAt (S.pt p.j).toProj) ^ ord c p D) := by
  have rr : row c p.v = p.v := by rw [row, denom, ite_eq_left hv, one_smul]
  unfold wall
  rw [rr, ← LitMult.param_eq]
  exact LitMult.wall_associated T.E hv (S.tors p.j) (thick_nonneg c hp)

structure Geometry (e : Tri) (D : ℕ) : Prop where
  sum : ord c e.p D + ord c e.q D = ord c e.r D
  left : Associated (S.wall e.p D)
    ((T.E.axisAt KB c color e.i).comap ((c.curve T.E).zAt (S.pt e.k).toProj) ^ ord c e.p D)
  right : Associated (S.wall e.q D)
    ((T.E.axisAt KB c color e.j).comap ((c.curve T.E).zAt (S.pt (-e.k)).toProj) ^ ord c e.q D)
  diag : Associated (S.wall e.r D)
    ((T.E.axisAt KB c color e.i + T.E.axisAt KB c color e.j).comap
      ((c.curve T.E).zAt ((S.pt e.k).toProj + (S.pt (-e.k)).toProj)) ^ ord c e.r D)

omit [T.Bridge] in
theorem geometry (e : Tri) (hi : color e.i = c) (hj : color e.j = c) :
    ∀ᶠ D in divFilter, S.Geometry e D := by
  have p : IntRow c (QMat.unitRow e.i) := by rw [← hi]; exact QMat.Graded.unitRow _
  have q : IntRow c (QMat.unitRow e.j) := by rw [← hj]; exact QMat.Graded.unitRow _
  have r : IntRow c e.r.v := p.add q
  filter_upwards [ord_cast e.step_p p, ord_cast e.step_q q, ord_cast e.step_r r,
    S.associated e.step_p p, S.associated e.step_q q, S.associated e.step_r r]
    with D a b d x y z
  constructor
  · apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_add, a, b, d, ← add_mul, show e.p.t + e.q.t = e.r.t from add_sub_cancel _ _]
  · rw [← T.E.row_unitRow_any kbI]
    exact x
  · rw [← T.E.row_unitRow_any kbI]
    exact y
  · rw [← T.E.row_unitRow_any kbI, ← T.E.row_unitRow_any kbI, ← T.E.row_add kbI q,
      ← Curve.Point.toProj_add, S.neg, add_neg_cancel, ← S.zero]
    exact z

variable [Curve.WidthKernel]

theorem triangle (e : Tri) (hi : color e.i = c) (hj : color e.j = c) :
    ∀ᶠ D in divFilter, ∀ h ∈ T.level D (e.A - e.r.wt),
      ∃ f ∈ T.level D (e.A - e.p.wt), ∃ g ∈ T.level D (e.A - e.q.wt),
        S.sigma D e.r * h = S.sigma D e.p * f + S.sigma D e.q * g := by
  have hc : ∀ i ∈ e.z, color i = c := e.single hi hj
  filter_upwards [divFilter.eventually_pos, S.geometry e hi hj, eventually_at hc e.valid,
    eventually_at hc e.step_p.wt, eventually_at hc e.step_q.wt, eventually_at hc e.step_r.wt,
    S.wall_mem hc e.step_p, S.wall_mem hc e.step_q, S.wall_mem hc e.step_r]
    with D d geo a p q r x y z h hh
  have hs := T.levelSection_mem D (e.A - e.r.wt) h
  have m := T.mul_levelLine r.std (sub_std a r) z hs
  have prod := T.ofLevel_mul d r.std (sub_std a r) z hs
  rw [add_sub_cancel] at m prod
  rw [T.ofLevel_levelSection hh] at prod
  unfold sigma
  rw [← prod]
  have res : (D^2 • e.A - D^2 • e.p.wt - D^2 • e.q.wt).PosDefOn e.z := by
    rw [← smul_sub, ← smul_sub]
    exact pd d e.residual
  apply decomposition d a p q x y
  exact Curve.WidthKernel.triangle a.std p.std q.std a.support p.support q.support res
    (nsmul_nonneg e.nonneg_p _) (nsmul_nonneg e.nonneg_q _) x y m e.ne e.left e.right hi hj
    geo.sum.le geo.left geo.right (dvd_mul_of_dvd_left geo.diag.symm.dvd _)

theorem specs [Curve.WidthRank] [T.Levels] :
    T.CouplingSpecs c S.sigma where
  level_le _ _ := .of_forall fun _ => T.level_le ..
  exhaust _ _ := T.eventually_level
  mul _ _ _ := .of_forall fun _ _ hu _ hv => T.mul_level hu hv
  dim := dim
  cover hc a b g hp _ _ := cover hc a b g hp
  wall := S.mem
  zero := S.sigma_zero
  add := S.sigma_add
  alt := S.sigma_alt
  triangle hi hj ne k t rat pos lt := S.triangle ⟨_,_,ne,k,t,rat,pos,lt⟩ hi hj

end Sites
end MakeInput

public theorem couplingInputTheory [UnaryCover] [LitMult.Arithmetic]
    [Curve.WidthKernel] [Curve.WidthRank] :
    CouplingInputTheory where
  input T _ _ _ := {
    exists_specs c := by
      obtain ⟨pt,inj,zero,neg,tors⟩ := (c.curve T.E).exists_sites KB
      let S : MakeInput.Sites T c := ⟨pt,inj,zero,neg,tors⟩
      exact ⟨_, S.specs⟩
  }

end OAI.NumberTheory.BSD.RADCOM.C05
