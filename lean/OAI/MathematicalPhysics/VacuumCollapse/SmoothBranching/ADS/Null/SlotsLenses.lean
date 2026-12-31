module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsBands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Cutting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitFresco
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolLift

/-!
# Analysis of filters and passing through the Hessian

## Building the selectors

In particular, the connection component can be renormalized even
at a high escape cutoff. For the cutoff operators, when averaging with
the reflected conjugate, we can cancel off the pure reflection and
are left conjugating by an order zero matrix. As the mask's symbol
is scalar this does not affect it.

Deep locality (retaining very strong time locality through the
diagonalization) here follows because we just apply a bounded number
of fixed-profile smooth transitions from `FlashGate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Ultra.Auction

section
namespace Lenses

open Micro Ultra RM Action
open scoped Matrix

variable [Request] [Design] [Scene] {I J : Type} {p : Hy ℝ}

variable [Fintype I] [Fintype J] [RoughCore.Filtration]
variable {O : Hy (COp Ix.State I)} {a : Hy (FSym Ix.State I)}

theorem cap (hp : Ev (1 ≤ p))
    (c : Ev (∀ j i, O.get j i ≠ 0 → p / 16 ≤ lam i.1))
    (t : Ev (∀ j i, O.get j i ≠ 0 → j.1.1 = i.1.1))
    (r : ∀ s : ℝ, 0 ≤ s → Smooth .base (p ^ (-s)) s O) : Topper p O := by
  have z : Smooth .base 1 0 O := (r 0 le_rfl).mono (by aprice [hp])
  exact ⟨hp, c, t, r, z, z.tt le_rfl⟩

theorem selector [Glide.FocusTheory] (hp : Ev (1 ≤ p))
    (c : Ev (∀ j i, O.get j i ≠ 0 → p / 16 ≤ lam i.1))
    (u : Ev (∀ j i, O.get j i ≠ 0 → lam i.1 ≤ 16 * p))
    (t : Ev (∀ j i, O.get j i ≠ 0 → j.1.1 = i.1.1))
    (f : Focus .base 1 p O a)
    (sup : Ev (∀ y ξ, a y ξ ≠ 0 → rad ξ ∈ Set.Icc (p / 2) (2 * p))) :
    Selector p O a :=
  ⟨cap hp c t (fun s _ => (f.zoom s).smooth.mono (by aprice [hp])), u, f, f.snap hp, sup⟩

/-! Track column support changes with no time expense. -/

section
omit [Fintype I] [Fintype J] [RoughCore.Filtration]

def Follows (O : Hy (COp Ix.State I)) (Q : Hy (COp Ix.State J)) :=
  Ev (∀ j i, Q.get j i ≠ 0 → ∃ k, O.get k i ≠ 0 ∧ j.1.1 = k.1.1)

variable {K : Type} {Q : Hy (COp Ix.State J)}

theorem Follows.mul {X : PerOp J K} {m} (h : Follows O Q) (g : Station m X) :
    Follows O (X ⊚ Q) := by
  obtain ⟨f, -, e⟩ := g.coherent
  filter_upwards [h] with _ h j i d
  obtain ⟨k, a, b⟩ := exists_of_mul_ne d
  obtain ⟨l, c, d⟩ := h _ _ b
  refine ⟨l, c, Eq.trans ?_ d⟩
  dsimp at e
  rw [e, fiberOp_get] at a
  split at a
  · assumption
  · exact absurd rfl a

omit [Request] [Design] [Scene]

theorem follows_self (O : Hy (COp Ix.State I)) : Follows O O :=
  .of_forall fun j _ h => ⟨j, h, rfl⟩

theorem Follows.scale {Y : Hy (COp Ix.State J)} {c : Hy ℝ}
    (h : Follows O Q) (e : Ev (c • Q = Y)) : Follows O Y := by
  filter_upwards [h, e] with _ h e j i d
  exact h _ _ fun a => d (by rw [← e, MatOp.smul_get, a, smul_zero])

end

section
variable {Q : Hy (COp Ix.State J)}
omit [Fintype I] [Fintype J] [RoughCore.Filtration] in
theorem Follows.column (d : Follows O Q) (h : Topper p O) :
    Ev (∀ j i, Q.get j i ≠ 0 → p / 16 ≤ lam i.1) := by
  filter_upwards [d, h.column] with _ d h j i e
  obtain ⟨k, a, -⟩ := d _ _ e
  exact h _ _ a

omit [Fintype I] [Fintype J] [RoughCore.Filtration] in
theorem Follows.time (d : Follows O Q) (h : Topper p O) :
    Ev (∀ j i, Q.get j i ≠ 0 → j.1.1 = i.1.1) := by
  filter_upwards [d, h.time] with _ d h j i e
  obtain ⟨k, a, b⟩ := d _ _ e
  exact b.trans (h _ _ a)

omit [Fintype I] in
theorem Follows.top (d : Follows O Q) (h : Topper p O)
    (r : ∀ s : ℝ, 0 ≤ s → Smooth .base (p ^ (-s)) s Q) : Topper p Q :=
  cap h.one_le (d.column h) (d.time h) r

theorem extract [Glide.FocusTheory] (h : Selector p O a)
    {X : PerOp I J} {m} (t : Station m X) {b : Hy (FSym I J)}
    (f : Principal .base 1 m X b) (g : Ev (FrameHomog m b))
    (c : Hy ℝ) (hc : c ≲ p ^ (-m))
    {s : Hy (FSym Ix.State J)}
    (e : Ev (c • (X ⊚ O) = Q)) (u : Ev (∀ y ξ, c • (b y ξ * a y ξ) = s y ξ)) :
    Selector p Q s := by
  have d := ((follows_self O).mul t).scale e
  refine selector h.one_le (d.column h.toTopper) ?_ (d.time h.toTopper) ?_ ?_
  · filter_upwards [d, h.upper] with _ d h j i e
    obtain ⟨k, a, -⟩ := d _ _ e
    exact h _ _ a
  · refine (((f.mul_focus g h.focus h.one_le).smul (fun [_] => (c : ℂ))).mono ?_).congr ?_ ?_
    · simp only [Complex.norm_real, Real.norm_eq_abs]
      aprice [h.one_le, hc]
    · simpa using e
    · filter_upwards [u] with _ u
      funext y ξ
      simpa using u y ξ
  · filter_upwards [h.support, u] with _ h u y ξ d
    exact h _ _ fun w => d (by rw [← u, w, Matrix.mul_zero, smul_zero])

end
end Lenses
end

section
open Ultra RM Action Lenses

public theorem provideExtraction [Request] [Design] [Scene] [KitSym] [RawKit] [KitSymOK]
    [ExtractionGloss] [RawStation] [StationAPI] [SymbolAPI] [RoughAPI] [GlideAPI] :
    ExtractionBandsAPI where
  phase h := extract h RawStation.phase ExtractionGloss.phase
    (.of_forall fun y ξ d => (KitSymOK.phase0.self_of_nhds y.2 ξ d).2)
    1 (by aprice [h.one_le]) (.of_forall (one_smul ..)) (.of_forall fun _ _ => one_smul ..)
  conn {p} _ _ h := extract h RawStation.conn ExtractionGloss.conn
    (.of_forall fun y ξ d => (KitSymOK.conn.self_of_nhds y.2 ξ d).2)
    p (by aprice [h.one_le]) (.of_forall rfl) (.of_forall fun _ _ => rfl)
  frame _ _ {p} _ _ h j := by
    classical
    refine extract h (station_frameOp j) (principal_frameOp _ j) ?_
      p⁻¹ (by aprice [h.one_le]) (.of_forall rfl) ?_
    · refine .of_forall fun y ξ d r _ => ?_
      simp [← smul_assoc, Complex.real_smul, mul_left_comm]
    · refine .of_forall fun y ξ => ?_
      simp [div_eq_mul_inv, ← smul_assoc, Complex.real_smul]
      rw [mul_comm _ (_ * _)]
  top_phase h := ((follows_self _).mul RawStation.phase).top h fun s hs =>
    (RawStation.phase.smooth.mul (h.regular s hs)).adjust (by aprice []) (by simp)
  top_conn {p} _ h := (((follows_self _).mul RawStation.conn).scale (c := p) (.of_forall rfl)).top
    h fun s hs =>
      ((RawStation.conn.smooth.mul (h.regular (s + 1) (by positivity))).rsmul p).adjust
        (by aprice [h.one_le]) (by linarith)
  top_frame_conn h j := (((follows_self _).mul RawStation.conn).mul (station_frameOp j)).top h
    fun s hs => ((station_frameOp j).smooth.mul
      (RawStation.conn.smooth.mul (h.regular s hs))).adjust (by aprice []) (by linarith)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.provideExtraction

/-! ## The reflected cutoffs themselves -/

section
namespace Lenses

open Ultra RM Action Years
open scoped Matrix ContDiff

abbrev Mask := ℝ → ℝ → ℝ
abbrev Op := COp Ix.State Ix.State

def pr [Period] (f : Mask) : Op :=
  MatOp.diag fun i => f (lam i.1) (tau i.1.1)

def mtx (y : ESU) := viaStateMat .wall y.2

local notation "M" => matrixOp mtx
local notation "W" => reflectState Reflection.wall
local notation "F" => mirrorOp (I := Ix.State)

section
variable [Period]

theorem comm (f : Mask) : pr f ⊚ F = F ⊚ pr f := by
  apply MatOp.ext
  intro j i
  rw [MatOp.mul_get, MatOp.mul_get]
  -- use action on unit
  rw [pr, MatOp.diag_ap, mirrorOp_apply]
  rw [← MatOp.ap_unit, mirrorOp_apply, ← MatOp.ap_unit, MatOp.diag_ap]
  exact mul_left_comm ..

variable [MirrorOK] [BaseAPI]

theorem matrix_eq : M = W ⊚ F := by
  rw [MirrorOK.state.factor, flipOp_wall, colFin_mirrorOp.mul_assoc, mirrorOp_mul_self,
    MatOp.mul_one]
  rfl

theorem act (f : Mask) : M ⊚ pr f ⊚ M† = W ⊚ pr f ⊚ W := by
  rw [matrix_eq, MatOp.dag_mul, dag_mirrorOp, MirrorOK.state.dag,
    (MirrorOK.state.rowFin _).mul_assoc, ← (MirrorOK.state.colFin _).mul_assoc (pr f),
    comm, rowFin_mirrorOp.mul_assoc, ← rowFin_mirrorOp.mul_assoc F,
    mirrorOp_mul_self, MatOp.one_mul]

end

variable [Request] [Design] [Scene] {p : Hy ℝ}

section
variable [BaseAPI] [MirrorOK] {f : Hy Mask}

theorem focal [SymbolAPI] [Glide.FocusTheory]
    {a : Hy (ESU → V 4 → ℝ)}
    (hp : Ev (1 ≤ p)) (h : Focus .base 1 p (pr f) (fun y ξ => a y ξ • 1)) :
    Focus .base 1 p (cutOp f) (fun y ξ => a y ξ • 1) := by
  have u : Principal .base 1 0 M (fun y _ => mtx y) :=
    (MirrorOK.state.coef _).principal_matrixOp
  have d := h.mul_principal u.dag (.of_forall fun _ _ _ _ _ => by simp) hp
  have r : Focus .base 1 p (W ⊚ pr f ⊚ W) (fun y ξ => a y ξ • 1) := by
    refine ((u.mul_focus (.of_forall fun _ _ _ _ _ => by simp) d hp).mono
      (by aprice [hp])).congr (.of_forall (act _)) ?_
    apply Ev.of_forall; intro; funext y ξ
    simp [mtx, MirrorOK.state.fiber_adj, MirrorOK.state.fiber_inv]
  refine (((h.add r).smul (2 : ℂ)⁻¹).mono ?_).congr (.of_forall rfl) ?_
  · simp; aprice []
  · apply Ev.of_forall; intro; funext y ξ
    simp [← two_smul ℂ]

theorem polished [RoughAPI] {A : Hy ℝ} {s} (h : Smooth .base A s (pr f)) :
    Smooth .base A s (cutOp f) := by
  have u : Smooth .base 1 0 M := (MirrorOK.state.coef _).smooth_matrixOp
  have r : Smooth .base A s (W ⊚ pr f ⊚ W) :=
    ((u.mul (h.mul u.dag)).adjust (by aprice []) (by simp)).congr (.of_forall (act _))
  exact ((h.add r).smul (2 : ℂ)⁻¹).mono (by simp; aprice [])

end

/-! ### Masks -/

def ann (p : ℝ) : Mask := fun l _ => bumpBand (l / p)
def wide (p : ℝ) : Mask := fun l _ => ventProfile (l / p)
def last (p : ℝ) : Mask := fun l _ => 1 - bumpLow (2 * l / p)
def tempo (p : ℝ) : Mask := fun _ t => 1 - bumpLow (64 * t / p)

section
omit [Request] [Design] [Scene]

structure SideRing (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : ∃ L : ℝ, 1 ≤ L ∧ ∀ x : ℝ, 0 ≤ x → f x ≠ 0 → 1 / L ≤ x ∧ x ≤ L

theorem SideRing.positive {f} (h : SideRing f) :
    ∃ g, RingCut g ∧ ∀ x, 0 ≤ x → g x = f x := by
  obtain ⟨L, a, b⟩ := h.supp
  have l : 0 < L := by positivity
  refine ⟨fun x => f x * Real.smoothTransition (x * L),
    ⟨h.smooth.mul (Real.smoothTransition.contDiff.comp (contDiff_id.mul contDiff_const)),
      L, a, fun x d => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨d, e⟩ := mul_ne_zero_iff.mp d
    have hx : 0 ≤ x := by
      by_contra! g
      exact e (Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg g.le l.le))
    simpa using b x hx d
  · by_cases d : f x = 0
    · simp [d]
    · dsimp; rw [Real.smoothTransition.one_of_one_le ((div_le_iff₀ l).mp (b x hx d).1), mul_one]

variable [CutAPI]

theorem side_band : SideRing bumpBand where
  smooth := bumpBand_smooth
  supp := by
    refine ⟨2, one_le_two, fun x hx d => ?_⟩
    obtain ⟨a, b⟩ := bumpBand_support (x := x) zero_lt_one (by simpa)
    simpa [abs_of_nonneg hx] using And.intro a.le b.le

theorem side_vent : SideRing ventProfile where
  smooth := (bumpLow_smooth.comp (contDiff_id.div_const _)).sub
    (bumpLow_smooth.comp (contDiff_id.mul contDiff_const))
  supp := by
    refine ⟨2 ^ 31, one_le_pow₀ one_le_two, fun x hx d => ?_⟩
    obtain ⟨a, b⟩ := Cutting.vent_support (x := x) zero_lt_one (by simpa)
    simpa [abs_of_nonneg hx] using And.intro a.le b.le

end

section
variable [Glide.FocusTheory] [MirrorOK] [BaseAPI] [SymbolAPI]

theorem focal_mask {f g : ℝ → ℝ} (hf : SideRing f) (hg : ContDiff ℝ ∞ g)
    (hp : Ev (1 ≤ p)) {b : Hy Mask}
    (h : Ev (∀ x t, b x t = f (x / p) * g (t / p))) :
    Focus .base 1 p (cutOp b) (fun _ ξ => b (rad ξ) (-ξ 0) • 1) := by
  obtain ⟨k, hk, e⟩ := hf.positive
  apply focal hp
  refine (focus_lam_mul hk hg hp).congr ?_ ?_
  · filter_upwards [hp, h] with _ a d
    unfold pr
    congr 1; funext i
    rw [d, e _ (div_nonneg (lam_pos _).le (by positivity))]
  · filter_upwards [hp, h] with _ a d
    funext y ξ
    rw [d, e _ (div_nonneg (rad_nonneg _) (by positivity))]

variable [CutAPI]

theorem focal_vent (hp : Ev (1 ≤ p)) :
    Focus .base 1 p (vent p) (ventSym p) :=
  focal_mask (b := wide p) side_vent (g := fun _ => 1) contDiff_const hp
    (.of_forall fun _ _ => (mul_one _).symm)

variable [RoughCore.Filtration]

theorem thin {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Ev (1 ≤ p)) {b : Hy Mask}
    (h : Ev (∀ x t, b x t = bumpBand (x / p) * g (t / p)))
    (t : Ev (ThinCut p (cutOp b))) :
    Selector p (cutOp b) (fun _ ξ => b (rad ξ) (-ξ 0) • 1) := by
  refine selector hp ?_ ?_ ?_ (focal_mask side_band hg hp h) ?_
  · filter_upwards [t] with _ a; exact fun _ _ => a.lower
  · filter_upwards [t] with _ a; exact fun _ _ => a.upper
  · filter_upwards [t] with _ a; exact fun _ _ => a.time
  · filter_upwards [hp, h] with _ hp h y ξ d
    have e : bumpBand (rad ξ / p) ≠ 0 := fun e => d (by rw [h, e, zero_mul, zero_smul])
    simpa only [abs_of_nonneg (rad_nonneg _)] using
      Set.Ioo_subset_Icc_self (bumpBand_support (by positivity) e)

theorem thin_cut (hp : Ev (1 ≤ p)) : Selector p (cut p) (cutSym p) :=
  thin (b := ann p) (g := fun _ => 1) contDiff_const hp
    (.of_forall fun _ _ => (mul_one _).symm) (by filter_upwards [hp] with _ a; exact cut_laws a)

theorem thin_time (hp : Ev (1 ≤ p)) : Selector p (cutT p) (cutTSym p) := by
  refine thin (b := ann p * tempo p) (g := fun x => 1 - bumpLow (64 * x)) (contDiff_const.sub
    (bumpLow_smooth.comp (contDiff_const.mul contDiff_id))) hp ?_ ?_
  · exact .of_forall fun x t => by simp [ann, tempo, mul_div_assoc]
  · filter_upwards [hp] with _ a; exact cutT_laws a

end

section
variable [RoughAPI] [RadialAPI] [CutAPI] [BaseAPI] [MirrorOK]

theorem smooth_last (hp : Ev (1 ≤ p)) (s : ℝ) (hs : 0 ≤ s) :
    Smooth .base (p ^ (-s)) s (cutOp (last p)) := by
  apply polished
  refine (principal_lam_scale (d := p) s (f := fun x => ((1 - bumpLow (2 * x) : ℝ) : ℂ))
    ?_ ?_ ?_ (fun d => False.elim (not_lt_of_ge hs d)) ?_).smooth.congr ?_
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
      (bumpLow_smooth.comp (contDiff_const.mul contDiff_id)))
  · refine ⟨1, 1, fun x hx => ?_⟩
    simp [bumpLow_eq_zero (x := 2 * x) (le_trans (by linarith) (le_abs_self _))]
  · refine fun _ => ⟨1 / 2, by norm_num, fun x a b => ?_⟩
    simp [bumpLow_eq_one (x := 2 * x) (abs_le.mpr (by constructor <;> linarith))]
  · filter_upwards [hp] with _ a; positivity
  · apply Ev.of_forall; intro; simp [pr, last, mul_div_assoc]

omit [RoughAPI] [RadialAPI] [CutAPI] [BaseAPI] [MirrorOK] in
theorem fork :
    Ev (cut p = cutTop p) ∨ Ev (cutOp (last p) = cutTop p) := by
  rw [← ev_or]
  apply Ev.of_forall
  intro; unfold cutTop
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem high [SymbolAPI] [Glide.FocusTheory] (hp : Ev (1 ≤ p)) : Topper p (cutTop p) := by
  apply cap hp
  · filter_upwards [hp] with _ a; exact fun _ _ => (top_laws a).lower
  · filter_upwards [hp] with _ a; exact fun _ _ => (top_laws a).time
  · intro s hs
    rcases fork (p := p) with e|e
    · exact ((thin_cut hp).regular s hs).congr e
    · exact (smooth_last hp s hs).congr e

end

/-! ### Deep locality -/

structure Spot (X : Hy Op) : Prop where
  deep : Deep X
  cost : OMB coarse 1 1 X 1

variable [GalaxyAPI]
namespace Spot
variable {X Y : Hy Op}

theorem one : Spot 1 := ⟨.one, .one⟩
theorem sub (h : Spot X) (k : Spot Y) : Spot (X - Y) := ⟨h.deep.sub k.deep, h.cost.sub k.cost⟩
theorem mul (h : Spot X) (k : Spot Y) : Spot (X ⊚ Y) :=
  ⟨h.deep.mul₀ k.deep h.cost k.cost, by simpa using h.cost.mul k.cost⟩
theorem congr (h : Spot X) (e : Ev (X = Y)) : Spot Y := ⟨h.deep.congr e, h.cost.congr e⟩

theorem cut [MirrorOK] {f : Hy Mask} (h : Spot (pr f)) : Deep (cutOp f) := by
  have w : Spot W := ⟨MirrorOK.state.deep _, .of_mbd (.of_forall (MirrorOK.state.mbd _))⟩
  exact (h.deep.add (w.mul (h.mul w)).deep).smul (by simp; aprice [])

end Spot

variable [FlashGate] [CutAPI]

omit [GalaxyAPI] [FlashGate] in
theorem low {f : Hy Mask} (d : Deep (pr (fun x t => bumpLow (f x t)))) :
    Spot (pr (fun x t => bumpLow (f x t))) := by
  refine ⟨d, .of_mbd (.of_forall ?_)⟩
  intro
  refine .diag zero_le_one fun i => ?_
  obtain ⟨a, b⟩ := bumpLow_mem (f (lam i.1) (tau i.1.1))
  simpa [abs_of_nonneg a] using b

omit [GalaxyAPI] in
theorem low_spot (p : Hy ℝ) (h : 1 ≲ p) : Spot (pr (fun x _ => bumpLow (x / p))) :=
  low (deep_lam_low _ h)

theorem ann_spot (hp : Ev (1 ≤ p)) : Spot (pr (ann p)) := by
  refine ((low_spot p (by aprice [hp])).sub (low_spot (p / 2) (by aprice [hp]))).congr ?_
  apply Ev.of_forall; intro
  rw [pr, pr, pr, ← map_sub]
  congr 1; funext i
  simp [ann, bumpBand, div_div_eq_mul_div, ← mul_div_assoc]
  rw [mul_comm]

theorem wide_spot (hp : Ev (1 ≤ p)) : Spot (pr (wide p)) := by
  refine ((low_spot (p * 2 ^ 30) (by aprice [hp])).sub
    (low_spot (p / 2 ^ 31) (by aprice [hp]))).congr ?_
  apply Ev.of_forall; intro
  rw [pr, pr, pr, ← map_sub]
  congr 1; funext i
  simp [wide, ventProfile, div_div_eq_mul_div, div_mul_eq_mul_div, ← div_div]

theorem last_spot (hp : Ev (1 ≤ p)) : Spot (pr (last p)) := by
  refine (Spot.one.sub (low_spot (p / 2) (by aprice [hp]))).congr ?_
  apply Ev.of_forall; intro
  rw [← MatOp.diag_one, pr, pr, ← map_sub]
  congr 1; funext i
  simp [last, div_div_eq_mul_div]
  rw [mul_comm]

theorem tempo_spot (hp : Ev (1 ≤ p)) : Spot (pr (tempo p)) := by
  have l : Spot (pr (fun _ t => bumpLow (64 * t / p))) := by
    apply low
    refine (deep_transition_ball (fun _ => 64 / p) 0 0 (fun _ => by aprice [hp])).congr ?_
    apply Ev.of_forall; intro
    simp [pr, bumpLow, div_mul_eq_mul_div]
  refine (Spot.one.sub l).congr ?_
  apply Ev.of_forall; intro
  rw [← MatOp.diag_one, pr, pr, ← map_sub]
  congr 1; funext i
  simp [tempo]

theorem time_spot (hp : Ev (1 ≤ p)) : Spot (pr (ann p * tempo p)) := by
  refine ((ann_spot hp).mul (tempo_spot hp)).congr ?_
  apply Ev.of_forall; intro
  rw [pr, pr, pr, MatOp.diag_mul_diag]
  congr 1; funext i
  simp

end Lenses
end

section
open Ultra RM Action Lenses

public theorem provideBands [Request] [Design] [Scene] [MirrorOK] [CutAPI] [BaseAPI]
    [RoughAPI] [RadialAPI] [SymbolAPI] [GlideAPI] [GalaxyAPI] [FlashGate] :
    BandsAPI where
  cut := thin_cut
  cutT := thin_time
  top := high
  vent := focal_vent
  snap_vent hp := (focal_vent hp).snap hp
  deep_cut hp := (ann_spot hp).cut
  deep_cutT hp := (time_spot hp).cut
  deep_vent hp := (wide_spot hp).cut
  deep_top {p} hp := by
    rcases Lenses.fork (p := p) with e|e
    · exact (ann_spot hp).cut.congr e
    · exact (last_spot hp).cut.congr e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.provideBands

/-!
## Passing through the Hessian

The single-scale calculus passes through the Hessian by the two-lane and
piecewise calculi. We include versions of the off-scale estimates for
our particular choices of annuli and buffers.
-/

section
namespace Transit

open Ultra RM Action Set

/-! ### Single-scale and gap facts -/

abbrev Op := COp Ix.State Ix.State

section
variable [Request] [Design] [Scene] {p q A : Hy ℝ} {X Y : Hy Op}

theorem out (hp : Ev (1 ≤ p))
    (h : OMB .base (full (-1)) (full 1) (lamSlice (bandShell p) ⊚ X) A) :
    OMB .base (full (-1)) 1 (lamSlice (bandShell p) ⊚ X) (A / p) := by
  simp only [div_eq_mul_inv]
  refine h.change fun j i d => ?_
  have e : Ev (p / 16 ≤ lam j.1) := by
    filter_upwards [d] with _ d
    rw [lamSlice, MatOp.diag_mul_get] at d
    split at d
    · next h => exact h.1
    · simp at d
  simp [full_apply]
  aprice [hp, e, show Ev (0 < lam i.1) from .of_forall (lam_pos _)]

def Gap (A : Hy ℝ) (X : Hy Op) : Prop :=
  ∀ {S T : Hy (Set ℝ)}, Ev (lamGap S T) →
    OMB .base (full (-1)) (full 1) (lamSlice S ⊚ X ⊚ lamSlice T) A

theorem Gap.high (h : Gap A X) (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q))
    {T : Hy (Set ℝ)} (ht : Ev (T ⊆ Ici (q / 16))) (g : Ev (lamGap (bandShell p) T)) :
    OMB .base 1 1 (lamSlice (bandShell p) ⊚ X ⊚ lamSlice T) (A / (p * q)) := by
  simp only [← div_div]
  simp only [div_eq_mul_inv]
  refine (out hp (h g)).change fun j i d => ?_
  have e : Ev (q / 16 ≤ lam i.1) := by
    filter_upwards [ht, d] with _ h d
    by_contra! w
    have n : lam i.1 ∉ T := fun a => w.not_ge (h a)
    simp [lamSlice, MatOp.diag_mul_get, MatOp.mul_diag_get, n] at d
  simp [full_apply]
  aprice [hq, e]

omit [Request] [Design] [Scene] in
theorem gapHigh {p q : ℝ} (hp : 1 ≤ p) (d : 256 * p ≤ q)
    {T} (h : T ⊆ Ici (q / 16)) : lamGap (bandShell p) T := by
  refine ⟨8 * p, by linarith, .inl ⟨fun x a => ?_, fun x a => ?_⟩⟩
  · exact le_trans a.2.2 (by linarith)
  · exact le_trans (by linarith) (show q / 16 ≤ x from h a)

def left (p : ℝ) := Icc 1 (p / 256)
def right (p : ℝ) := Ici (16 * p)

omit [Request] [Design] [Scene] in
theorem gapLeft {p : ℝ} (hp : 1 ≤ p) : lamGap (bandShell p) (left p) := by
  by_cases h : 1 ≤ p / 256
  · exact ⟨_, h, .inr ⟨fun _ a => a.2, fun _ a => le_trans (by linarith) a.1⟩⟩
  · exact gapHigh hp le_rfl (fun _ a => (h (a.1.trans a.2)).elim)

omit [Request] [Design] [Scene] in
theorem gapRight {p : ℝ} (hp : 1 ≤ p) : lamGap (bandShell p) (right p) :=
  gapHigh hp le_rfl (fun _ a => le_trans (by linarith) (mem_Ici.mp a))

variable [CutAPI]

omit [Request] [Design] [Scene] in
theorem splitVent [Period] {p : ℝ} (hp : 1 ≤ p) :
    lamSlice (left p) ⊚ (1 - vent p) + lamSlice (right p) ⊚ (1 - vent p) = 1 - vent p := by
  refine MatOp.ext fun j i => ?_
  rw [MatOp.add_get, lamSlice, lamSlice, MatOp.diag_mul_get, MatOp.diag_mul_get]
  split
  · next a =>
      have e : lam j.1 ∉ right p := fun b => by linarith [a.2, mem_Ici.mp b]
      simp [e]
  · next a =>
      split
      · simp
      · next b =>
          have l : p / 256 ≤ lam j.1 :=
            le_of_not_gt fun w => a ⟨one_le_lam _, w.le⟩
          have r : lam j.1 ≤ 16 * p := le_of_not_gt fun w => b w.le
          rw [MatOp.sub_get, vent_eq hp (.inr ⟨by linarith, by linarith⟩), MatOp.one_get]
          simp

theorem ventNorm (hp : Ev (1 ≤ p)) :
    OMB .base (full (-1)) (full (-1)) (vent p) 1 := by
  have h : OMB .base 1 1 (vent p) 1 :=
    .of_mbd (by filter_upwards [hp] with _ a; exact (vent_laws a).mbd)
  refine (one_mul (1 : ℝ)) ▸ ?_
  refine h.change fun j i d => ?_
  have e : Ev (1 ≤ lam j.1 ∧ 1 ≤ lam i.1 ∧ lam i.1 ≤ 13 * lam j.1) := by
    filter_upwards [hp, d] with _ a d
    have b := (abs_le.mp ((vent_laws a).gap_lam d)).1
    exact ⟨one_le_lam _, one_le_lam _, by linarith [one_le_lam j.1]⟩
  simp [full_apply]; aprice [e]

theorem Gap.bypass (h : Gap A X) (hp : Ev (1 ≤ p)) :
    OMB .base (full (-1)) (full 1) (lamSlice (bandShell p) ⊚ X ⊚ (1 - vent p)) A := by
  have l : Ev (lamGap (bandShell p) (left p)) := by
    filter_upwards [hp] with _ a; exact gapLeft a
  have r : Ev (lamGap (bandShell p) (right p)) := by
    filter_upwards [hp] with _ a; exact gapRight a
  have w := ((h l).add (h r)).mul (RMB.one.sub (ventNorm hp))
  simp only [mul_one] at w
  refine w.congr ?_
  filter_upwards [hp] with _ a
  simp only [MatOp.add_mul, lamSlice, MatOp.diag_mul_assoc, MatOp.mul_diag_assoc]
  simp only [← MatOp.mul_add]
  congr 2
  exact splitVent a

end

/-! ### Applying Fresco -/

variable [Request] [Design] [Scene]

theorem cycle [CutAPI] [GlideAPI]
    {A : Hy ℝ} {X : Hy Op} {Y : Hy (Bool → Op)}
    {d : Hy (Bool → FSym Ix.State Ix.State)}
    (h : Fresco .base A X Y)
    (hd : ∀ s : Bool, Principal .base A 0 (Y s) (d s))
    (hh : ∀ s : Bool, Ev (FrameHomog 0 (d s)))
    (hw : Ev (∀ x, ESU.z x = 0 → ∀ ξ, ξ ≠ 0 → d true x ξ = d false x ξ)) :
    HessianBands A X (fun x => d (decide (0 ≤ ESU.z x)) x) where
  omb_one := h.omb_one
  omb_neg_one := h.omb_neg_one
  snap p l r n := by simpa using h.snap hd hh hw l r p n
  snap₂ p q pq qp l r n := by
    simpa using h.snap hd hh hw l (r.scale q p (by aprice [qp]) (by aprice [pq])) p n
  gap := h.gap
  vent_gap p := Gap.bypass h.gap p
  vent_gap_l2 p := out p (Gap.bypass h.gap p)
  high_gap p g := Gap.high h.gap p (by
    filter_upwards [p, g] with _ p g; linarith) (.of_forall id)
    (by filter_upwards [p, g] with _ p g; exact gapHigh p g Subset.rfl)
  band_gap p q g := by
    have sub x : bandShell x ⊆ Ici (x / 16) := fun _ h => h.1
    refine Gap.high h.gap p q (.of_forall fun h => h.1) ?_
    filter_upwards [p, q, g] with _ p q g
    rcases g with a|a
    · exact gapHigh p a (sub _)
    · obtain ⟨r, b, c⟩ := gapHigh q a (sub _)
      exact ⟨r, b, c.symm⟩

variable {I J : Type}

omit [Request] [Design] [Scene] in
theorem stageEq [StagePt] (a : ASym I J) :
    stageSym a = fun x => splitSym a (decide (0 ≤ ESU.z x)) x := by
  funext x
  unfold stageSym splitSym
  rw [splitSolder_eq (by simp [onSide])]

theorem wall [Stage] [LiftAPI] [Fintype I] [Fintype J] {a : ASym I J} {m}
    (ha : CompactSym m a) :
    Ev (∀ x, ESU.z x = 0 → ∀ ξ, ξ ≠ 0 → splitSym a true x ξ = splitSym a false x ξ) := by
  filter_upwards [ha.splitMatch] with _ h; exact h [] (by simp)

public theorem provideThrough [CutAPI] [GlideAPI] [Stage] [KitSym] [RawKit] [Vac] [Kit] [Gloss]
    [KitFresco] [KitSymOK] [KitGloss] [GlossChange] [VacGloss] [LiftAPI] :
    ThroughAPI where
  actual := by
    simp only [stageEq]
    exact cycle KitFresco.k KitGloss.k.principal KitSymOK.k.splitHomog (wall KitSymOK.k)
  empty := cycle (d := fun _ => emptySym symK)
    (.smooth VacGloss.k.smooth) (fun _ => VacGloss.k)
    (fun _ => by apply Ev.of_forall; intro; exact KitSymOK.k.emptyHomog)
    (.of_forall fun _ _ _ _ => rfl)
  sub := by
    simp only [stageEq]
    refine cycle KitFresco.k_sub GlossChange.k.principal KitSymOK.k.subHomog ?_
    filter_upwards [wall KitSymOK.k] with _ h x a ξ b
    exact congrArg (· - _) (h x a ξ b)
  u_snap p l r n := by
    simp only [stageEq]
    simpa using KitGloss.u.toPaired.snap (by decide) KitGloss.u.principal
      KitSymOK.u.splitHomog (wall KitSymOK.u) l r p n
  u_gap g := by
    have h := KitGloss.u.toPaired.gap g
    rwa [show (0.5 : ℝ) - (2 : ℕ) = -1.5 by norm_num] at h

end Transit
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Transit.provideThrough

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
