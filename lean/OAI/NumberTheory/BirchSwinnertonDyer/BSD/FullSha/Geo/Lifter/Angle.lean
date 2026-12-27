module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Lifter.Driver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks.Stair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Zone

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 Filter

universe u

open _root_.CategoryTheory CategoryTheory P2.H BoardMat

attribute [-simp] End.one_def End.mul_def

namespace Lifter

variable {A : Arith.{u}} [Shifts A]
variable {k : Knob} {s : Stage k} {K : Level} {Y : Type} {b : BinGame s K Y}
variable {d : Grain} {menu : Type} {M : A.C} {X : Axis}

/-!
# Angled lattices

Rescale probe blocks on the lab axis to compensate slanted bounds
in a comparison. The HN filtration of this lattice recovers the
offset score with exactly the chosen pitch and amplitude. We exploit
the freedom to place the cost of the rescaling at any distribution
of places. It depends on the comparison.
-/

lemma strength_pos (s : Stage k) : 0 < strength s := by unfold strength; positivity

/-- How the amplitude is distributed across places. The slanted
slope must be negligible in total so this is possible. -/
structure Angle (μ : Mesh s) (h : Tariff K) where
  a : Tariff K
  lower (v) : 8 * h v ≤ a v
  nn : 0 ≤ h
  total : a.total = strength s * s.arcRate

namespace Angle

variable {μ : Mesh s} {h : Tariff K} (g : Angle μ h)

lemma exists_of_small (hh : 0 ≤ h) (t : 8*h.total ≤ strength s * s.arcRate) :
    Nonempty (Angle μ h) := by
  let x := strength s * s.arcRate - 8*h.total
  refine ⟨⟨(8:ℝ) • h + Tariff.infinity K x, fun v => ?_, hh, ?_⟩⟩
  · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact le_add_of_nonneg_right (Tariff.infinity_nonneg _ (sub_nonneg.mpr t) v)
  · simp [x]

lemma nonneg : 0 ≤ g.a := fun v => (mul_nonneg (by norm_num) (g.nn v)).trans (g.lower _)

/-- Rescaling tariff. -/
def rate (i : μ.ι) : Tariff K := (1 - μ.x i) • g.a

lemma rate_nn (i) : 0 ≤ g.rate i := fun v =>
  mul_nonneg (sub_nonneg.mpr (μ.top i)) (g.nonneg v)

/-- Corrected tariff for lattice-to-lattice transport. -/
def fare (β : Tariff K) : Tariff K := β + μ.ε • g.a

lemma fare_nn {β} (hh : 0 ≤ β) : 0 ≤ g.fare β :=
  add_nonneg hh (fun v => mul_nonneg μ.pos.le (g.nonneg v))

lemma fare_total {β} (hh : β.total ≤ strength s * s.P ^ (-3 * d.c k)) :
    (g.fare β).total ≤ 2 * strength s * s.P ^ (-3 * d.c k) := by
  rw [fare, Tariff.total_add, Tariff.total_smul, g.total]
  linarith [mul_le_mul_of_nonneg_left (μ.finer d) (strength_pos s).le]

/-- The key estimate: after correcting rates by a mesh-step allowance
the lower-triangular slanted bound becomes a clean componentwise bound. -/
lemma component {B : BoardMat X.lab K} {β γ : Tariff K} (hl : Lower B)
    (hs : Slanted B (β - γ) h) (i j : μ.ι) :
    Bound (((μ.ray K i).sideL X * B) * (μ.ray K j).sideL X)
      ((g.rate j + g.fare β) - (g.rate i + γ)) := by
  classical
  filter_upwards [hl,hs] with n hl hs v q t
  unfold Mesh.ray
  rw [sideL_project,sideL_project,mul_project_apply,project_mul_apply]
  split_ifs with e f
  · subst i j
    by_cases z : q.1.val < t.1.val
    · rw [hl _ _ z,map_zero]; positivity
    have e₀ : 0 ≤ (q.1.val:ℝ) - t.1.val :=
      sub_nonneg.mpr (Nat.cast_le.mpr (not_lt.mp z))
    apply (hs ..).trans
    rw [slant,Real.exp_le_exp]
    simp only [rate, fare, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (g.lower v) e₀,
      mul_le_mul_of_nonneg_right (μ.approx n q.1 t.1) (g.nonneg v)]
  all_goals rw [map_zero]; positivity

end Angle

namespace Run

variable [Neutral M] {μ : Mesh s} {P : Simulator K probe M}
variable {p : Packet d b menu} (r : Run μ p P)

variable {h : Tariff K} (g : Angle μ h)

/-- The angled lattice. -/
def lat (_r : Run μ p P) (g : Angle μ h) : Subobject M :=
  (P.blocks μ.cell).stair (fun i => (g.rate i).depth A)

lemma full : liftCut (r.lat g) = ⊤ := Blocks.liftCut_stair ..

lemma split : r.rig.sites.Split (r.lat g) := by
  refine Blocks.split_stair_of_commute _ _ _ (fun i j => ?_)
  rw [commute_iff_eq]
  apply Simulator.solid_ext
  rw [map_mul,map_mul]
  exact ((r.still_site j).blocks i).eq

lemma pitch :
    ∃ c, tone (r.lat g) = ((μ.pilot P b).off.toScore.scale (strength s)).shift c := by
  refine ⟨-(strength s * s.arcRate), ?_⟩
  ext t : 1
  rw [level_tone (r.full g), level_pitch,lat, Blocks.ge_stair, Score.level_shift,
    Score.level_scale _ (strength_pos s), SimpleScore.level_toScore]
  change _ = ((P.blocks μ.cell).off μ.w).level _
  rw [Blocks.off,Blocks.level_score, Blocks.off,Blocks.level_score]
  apply congrArg
  ext i
  simp only [_root_.Set.mem_ofPred_eq]
  rw [Tariff.depth_cost _ (g.rate_nn i),Angle.rate,Tariff.total_smul,
    g.total, Mesh.w]
  rw [div_le_iff₀ (strength_pos s)]
  constructor <;> intro t <;> linarith

abbrev onto : RIso M (r.lat g) := (RIso.lattice _ (r.full g)).symm

abbrev adapt : RHom M M ≃+* RHom (A := A) (r.lat g) (r.lat g) :=
  (r.onto g).conj

lemma clock {β γ : Tariff K} {B : BoardMat p.axis.lab K}
    (bp : 0 ≤ β) (gp : 0 ≤ γ) (hl : Lower B) (hs : Slanted B (β - γ) h) :
    Carries ((g.fare β).depth A) (γ.depth A) (r.adapt g (r.S.eval B)).gen := by
  apply (P.blocks μ.cell).carries_stair _ (P.blocks μ.cell) _
  intro j i
  have fp := g.fare_nn bp
  rw [← Tariff.depth_add A (g.rate_nn j) fp, ← Tariff.depth_add A (g.rate_nn i) gp]
  change Carries _ _
    ((μ.pilot P b).blocks.rat.p i * r.S.eval B * (μ.pilot P b).blocks.rat.p j).gen
  have ray (i) : Moderate (μ.ray K i) := moderate_project _
  have mb := moderate_slanted g.nn hs
  rw [μ.pilot_p, μ.pilot_p, ← r.align (ray i), ← r.align (ray j),
    ← r.S.eval_mul ((ray i).sideL _) mb, ← r.S.eval_mul (((ray i).sideL _).mul mb) ((ray j).sideL _)]
  exact r.S.carries (add_nonneg (g.rate_nn _) fp) (add_nonneg (g.rate_nn _) gp)
    (g.component hl hs i j)

/-- Slanted bounds give debt bounds *in every meter*. -/
lemma fee {β γ : Tariff K} {B : BoardMat p.axis.lab K}
    (bp : 0 ≤ β) (gp : 0 ≤ γ) (hl : Lower B) (hs : Slanted B (β - γ) h)
    (m : Meter A) :
    (r.adapt g (r.S.eval B)).debt m 0 (γ.depth A) ≤ m.cost ((g.fare β).depth A) := by
  apply (RHom.debt_source_le _ _ ((g.fare β).depth A).nonneg _).trans
  rw [RHom.debt_of_carries _ _ (r.clock g bp gp hl hs), zero_add, Meter.cost_zero, sub_zero]
  apply mul_le_of_le_one_left (m.cost_nonneg _)
  apply (RHom.rank_le_source _).trans
  rw [← (r.onto g).mass_eq, r.m_one]

lemma pole_auto {β : Tariff K} {B : BoardMat p.axis.lab K} {v : FPlace K}
    (bp : 0 ≤ β) (hb : UnitAt B v) (hl : Lower B) (hs : Slanted B β h) :
    (r.adapt g (r.S.auto B).hom).pole ⊤ ≤ (g.fare β).total := by
  rw [r.S.auto_hom (moderate_slanted g.nn hs) hb]
  simpa only [Tariff.depth_zero, RHom.debt_self, Meter.top_cost, Tariff.depth_cost _ (g.fare_nn bp)]
    using r.fee g bp (γ := 0) le_rfl hl (by simpa) ⊤

lemma pole_ratio {β : Tariff K} {B C : BoardMat p.axis.lab K} {v : FPlace K}
    (bp : 0 ≤ β) (bu : UnitAt B v) (cu : UnitAt C v) (bl : Lower B) (cl : Lower C)
    (bs : Slanted B β h) (cs : Slanted C β h) :
    (r.adapt g (r.S.auto C * (r.S.auto B)⁻¹).hom).pole ⊤ ≤ 2 * (g.fare β).total := by
  have e := ((r.onto g).conjIso (r.S.auto B)).pole_inv
  rw [RIso.conjIso_inv,RIso.conjIso_hom] at e
  rw [RIso.mul_hom,map_mul,two_mul]
  exact (RHom.pole_mul_le ..).trans (add_le_add (r.pole_auto g bp cu cl cs)
    (e.le.trans (r.pole_auto g bp bu bl bs)))

private lemma patch {β : Tariff K} {B : BoardMat p.axis.lab K} {v : IPlace K}
    (bp : 0 ≤ β) (hp : 0 ≤ h) (good : p.GoodMul B v β h) :
    ∃ β' : Tariff K, 0 ≤ β' ∧ β' (.infinite v) = β (.infinite v) ∧
      Slanted B (β' - Tariff.infinity K (3*s.L*strength s)) h := by
  classical
  obtain ⟨⟨l,bd⟩,lw,t⟩ := good
  let γ := Tariff.infinity K (3*s.L*strength s)
  let a := ((l + γ) ⊔ 0).erase (.infinite v)
  have nn : 0 ≤ a := by
    intro w
    by_cases e : w = .infinite v
    · simp [a,e]
    · dsimp [a]
      rw [Finsupp.erase_ne e]
      exact le_sup_right
  have eqn : (β + a) (.infinite v) = β (.infinite v) := by simp [a]
  refine ⟨β + a, add_nonneg bp nn, eqn, ?_⟩
  filter_upwards [bd,lw,t] with n bd lw t w i j
  by_cases e : w = .infinite v
  · subst w; rw [Finsupp.sub_apply,eqn,Tariff.infinity_infinite]; exact t _ _
  by_cases z : i.1.val < j.1.val
  · rw [lw _ _ z,map_zero]; exact Real.exp_nonneg _
  apply (bd ..).trans
  rw [slant,Real.exp_le_exp,Finsupp.sub_apply]
  apply le_add_of_le_of_nonneg
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_sub_iff_add_le, Finsupp.add_apply]
    apply le_add_of_nonneg_of_le (bp w)
    unfold a
    rw [Finsupp.erase_ne e]
    exact le_sup_left
  · apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast not_lt.mp z)) (hp w)

/-- A far multiplier pays its local share, even into the tightened target. -/
lemma local_fee {β : Tariff K} {B : BoardMat p.axis.lab K} {v : IPlace K}
    (bp : 0 ≤ β) (good : p.GoodMul B v β h) :
    (r.adapt g (r.S.eval B)).debt (A.shiftAt K (.infinite v)).zone 0 (buffer A s) ≤
      (A.shiftAt K (.infinite v)).zone.cost ((g.fare β).depth A) := by
  obtain ⟨β',nn,q,t⟩ := patch bp g.nn good
  have np : 0 ≤ 3*s.L*strength s := by have := strength_pos s; positivity
  rw [buffer, ← Tariff.depth_infinity A K np]
  apply (r.fee g nn (Tariff.infinity_nonneg K np) good.2.1 t _).trans
  rw [Tariff.depth_zone_cost _ (g.fare_nn nn), Tariff.depth_zone_cost _ (g.fare_nn bp)]
  simp [Angle.fare,q]

end Run

end Lifter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
