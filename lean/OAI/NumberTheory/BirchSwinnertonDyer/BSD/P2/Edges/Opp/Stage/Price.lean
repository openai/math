module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Polygon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Defect


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp

open SharedCat
variable {O : H.Arith}
namespace Stage

/-- The fixed data in restriction. -/
structure Patch (S : Stage O) where
  f : Profile
  g : Profile
  hf : f.Phase S.F
  hg : g.Phase S.F
  x : ℝ
  y : ℝ
  hx : 0 < x
  hy : 0 < y

namespace Patch

variable {S : Stage O} (P : S.Patch)

def a := P.x + P.f.mu
def b := P.y + P.g.mu
def c := P.f.nu + P.g.nu

def joint (i j : ℝ) := S.slot i P.f ⊞ₑ S.slot j P.g

def J (l : Profile) := S.tri P.a P.b l ⊓ P.joint P.a P.b

theorem a_gt : P.f.mu < P.a := lt_add_of_pos_left _ P.hx
theorem b_gt : P.g.mu < P.b := lt_add_of_pos_left _ P.hy
theorem a_pos : 0 < P.a := P.hf.mu_nonneg.trans_lt P.a_gt
theorem b_pos : 0 < P.b := P.hg.mu_nonneg.trans_lt P.b_gt
theorem c_nn : 0 ≤ P.c := add_nonneg P.hf.nu_nonneg P.hg.nu_nonneg

variable [S.Laws] [S.Local] {l : Profile} {i j d e : ℝ}

theorem rat_joint (i j) : Ratl (P.joint i j) :=
  (S.rat_slot _ P.hf).plus (S.rat_slot _ P.hg)

theorem rat_J (hl : 0 ≤ l) : Ratl (P.J l) :=
  (S.free_tri _ _ hl).rat.inf (P.rat_joint ..)

variable [Gigs O]

omit [S.Local] [Gigs O] in
private lemma translated (z : TimeAxis) (i j) :
    S.Shift z (P.joint i j) (S.slot i (P.f.right z) ⊞ₑ S.slot j (P.g.right z)) :=
  (S.shift_slot _ _ P.hf).plus (S.shift_slot _ _ P.hg)

theorem upper_cost (s : Split P.a i d) (t : Split P.b j e)
    (hl : l.Phase S.F) (h : 0 < cod (S.tri d e l))
    (hi : P.f.mu ≤ i) (hj : P.g.mu ≤ j) :
    cost (P.J l) + cost (P.joint i j) ≤ cost (P.joint P.a P.b) := by
  obtain ⟨H,hk⟩ := Two.through_tri s.right t.right hl h
  have r := (tendsto_nhdsWithin_iff (s := Set.Ici 0)).mpr
    ⟨H.defect s t P.hf P.hg hi hj,Eventually.of_forall (fun _ => Link.defc_nonneg ..)⟩
  suffices cost (P.J l) - cost (P.joint P.a P.b) + cost (P.joint i j) ≤ 0 by
    linarith only [this]
  refine ge_of_tendsto ((polygon_small ⊥ (P.joint i j)).comp r) (Eventually.of_forall fun n => ?_)
  let z := band n
  have x := P.translated z P.a P.b
  have y := P.translated z i j
  have fr := S.free_tri P.a P.b hl.nonneg
  have b := (H.integral s t).bound (x.rat (P.rat_joint ..)) fr (H.kill s t hl hk)
    (y.rat (P.rat_joint ..)) (H.sends s t (P.hf.right _) (P.hg.right _)) z.R_pos
    ((S.shift_bot z).sigma_scale y (P.rat_joint i j).band_bot)
  rw [((S.shift_free _ fr).inf x).cost_eq (P.rat_J hl.nonneg),x.cost_eq (P.rat_joint ..),
    y.cost_eq (P.rat_joint ..), ← mul_sub,← mul_add,mul_div_cancel_left₀ _ z.R_pos.ne'] at b
  exact b

variable [S.Affine]

omit [Gigs O] in
theorem cost_joint (hi : P.f.mu < i) (hj : P.g.mu < j) :
    cost (P.joint i j) = (i-P.f.mu)*(j-P.g.mu)*P.c +
      (j-P.g.mu)*S.E P.f + (i-P.f.mu)*S.E P.g := by
  rw [joint, cost_plus (S.rat_slot _ P.hf) (S.rat_slot _ P.hg),
    S.cost_slot P.hf hi, S.cost_slot P.hg hj,
    S.cod_slot _ P.hf.nonneg,S.cod_slot _ P.hg.nonneg,
    posPart_of_nonneg (sub_nonneg.mpr hi.le),posPart_of_nonneg (sub_nonneg.mpr hj.le), c]
  ring

theorem upper (hl : l.Phase S.F) (hd : 0 < d) (he : 0 < e)
    (hx : d < P.x) (hy : e < P.y) (h : 0 < cod (S.tri d e l)) :
    cost (P.J l) ≤ P.c * (P.x*e+P.y*d-d*e) + e*S.E P.f + d*S.E P.g := by
  have i : P.f.mu < P.a-d := by unfold a; linarith only [hx]
  have j : P.g.mu < P.b-e := by unfold b; linarith only [hy]
  have le := P.upper_cost
    (Split.make (sub_add_cancel ..).symm (P.hf.mu_nonneg.trans_lt i) hd)
    (Split.make (sub_add_cancel ..).symm (P.hg.mu_nonneg.trans_lt j) he) hl h i.le j.le
  rw [P.cost_joint i j, P.cost_joint P.a_gt P.b_gt] at le
  unfold a b at *
  linear_combination le

/-! ### Local comparison via Duplication -/

def w (z : TimeAxis) := P.a + z.R*P.b

def merged (z : TimeAxis) := S.slot (P.w z) (combine z P.f P.g)

omit [Gigs O] [S.Affine] in
theorem rat_merged (z : TimeAxis) : Ratl (P.merged z) := S.rat_slot _ (phase_combine z P.hf P.hg)

omit [S.Local] [Gigs O] [S.Laws] in
theorem cost_merged (z : TimeAxis) :
    cost (P.merged z) = P.c*(P.x + z.R*P.y) + S.E (combine z P.f P.g) := by
  have eq : P.w z - (combine z P.f P.g).mu = P.x + z.R*P.y := by
    rw [w,a,b,mu_combine]; ring
  have pos := add_pos P.hx (mul_pos z.R_pos P.hy)
  rw [merged,S.cost_slot (phase_combine z P.hf P.hg) (sub_pos.mp (eq.symm ▸ pos)),eq,
    nu_combine,c,mul_comm]

variable {z : TimeAxis} (N : S.Needle z)

abbrev Room := S.T P.a ⧓ S.T P.b

omit [S.Affine] in
/-- Lower cost bound on any asymptotically-full grades, in the form
used on a sequence witnessing low per-cell costs. -/
theorem lower_pulse {C : Series P.Room}
    (hc : ∀ n, P.J (N.pulse n) ≤ C n)
    (small : Tendsto (fun n => dirDist (C n) (P.J (N.pulse n)) / N.m n) atTop (𝓝 0))
    {r : ℝ} (low : ∀ n, Ratl (C n) ∧ cost (C n) / N.m n ≤ r) :
    cost (P.merged z) ≤ r := by
  let F := N.frame P.a P.b
  let x (_ : ℕ) := P.joint P.a P.b
  have eq : res F C = res F x := by
    refine le_antisymm (dirDist_nonpos.mp ?_) (F.le_res (Eventually.of_forall hc))
    refine (F.dr C x).le (show N.m.Goes _ _ from small.mono_left ultra_le) ?_
    exact Eventually.of_forall fun n =>
      (dirDist_mono_left inf_le_right _).trans (dirDist_anti_right _ inf_le_right)
  have s : Spread z (P.w z) P.a P.b := ⟨P.a_pos,P.b_pos,rfl⟩
  rw [← (N.dup s).pure.pay (P.rat_merged z),merged,
    N.chart_slot s P.hf P.hg P.a_gt P.b_gt]
  change cost (res F x) ≤ r
  rw [← eq]
  exact (cost_res F C r (Eventually.of_forall fun n =>
    ⟨(low n).1,(div_le_iff₀' (N.m.pos n)).mp (low n).2⟩)).2

end Patch
end Stage
end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
