module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Venue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Distance

/-!
Reading Taylor coefficients along disk lifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic PowerSeries
open BasisRatio Metric
open Real (exp)
namespace Propagation
open Scene
variable {T : Tower} {S U : DivTable T} {C : Scene T}
  {σ : Emb} {n : ℕ+} {d : ℕ} {M : C.Mark S} {N : C.Mark U} {L : Link T C.τ σ}


abbrev Bun (T : Tower) (n : ℕ+) (σ : Emb) := (T.line n).bc σ
abbrev ref (T : Tower) (n : ℕ+) (σ : Emb) : (Bun T n σ).Section :=
  (T.liftSection n T.R).bc σ
abbrev arm (U : DivTable T) (n : ℕ+) (σ : Emb) : (Bun T n σ).Section :=
  (U.sec n).bc σ

/-- A ride over the scene. -/
structure Ride (C : Scene T) (L : Link T C.τ σ) (n : ℕ+) where
  g : C.D → ((T.X n).bc σ).pts ℂ
  lifts : (L.access C).Lift g

/-- Coherent marking. -/
structure Aligned (N : C.Mark U) (L : Link T C.τ σ) : Prop where
  radial : Radial N
  sync : L.Sync U

namespace Ride
variable (G : Ride C L n)

def move (l : C.Word) : Ride C L n where
  g := G.g ∘ C.act l
  lifts := ⟨G.lifts.1.comp (C.continuous_act l),
    fun x => (G.lifts.2 _).trans (congrArg _ ((L.access C).act l x))⟩

lemma down (y) : (T.p n).app σ (G.g y) = L.compactMap (C.foot y) :=
  (G.lifts.2 _).trans (L.comm _)

lemma an {p s} (hp : IsPlot C.π p s) {z} (hz : z ∈ s) :
    ((T.X n).bc σ).AnalyticPtAt (G.g ∘ p) z :=
  Tower.lift_analytic G.lifts (hp.cont.continuousAt (hp.isOpen.mem_nhds hz)) (L.analytic (hp.an z hz))

lemma onRef {y} (h : On T.refLow (C.foot y)) : On (ref T n σ) (G.g y) := by
  change On T.refLow ((T.p n).app σ (G.g y))
  rw [G.down]; exact L.ref h

lemma onArm (hs : L.Sync S) {y} (h : On S.low (C.foot y)) : On (arm S n σ) (G.g y) := by
  change On S.low ((T.p n).app σ (G.g y))
  rw [G.down]; exact hs.on h

lemma showRatio (hs : L.Sync S) {y} (h : On T.refLow (C.foot y)) :
    ratio (ref T n σ) (arm S n σ) (G.g y) = ratio T.refLow S.low (C.foot y) := by
  change ratio T.refLow S.low ((T.p n).app σ (G.g y)) = _
  rw [G.down]; exact hs.showRatio h

lemma radial (h : Aligned N L) (a) {z} (hz : z ∈ ball 0 N.r) :
    On (ref T n σ) (G.g (N.d a z)) ∧
      ratio (ref T n σ) (arm U n σ) (G.g (N.d a z)) = z^U.mult a :=
  let ⟨ho,e⟩ := h.radial a z hz
  ⟨G.onRef ho,(G.showRatio h.sync ho).trans e⟩

def Hits (N : C.Mark U) (a : U.Index n) : Prop :=
  G.g (N.d a.base 0) = (T.X n).map σ rfl a.pt

lemma hit (h : Aligned N L) (a : U.I) :
    ∃ b : U.Index n, b.base = a ∧ G.Hits N b := by
  have e : (T.p n).app σ (G.g (N.d a 0)) = U.here σ a := by
    rw [G.lifts.2,U.here_eq]
    exact congrArg _ (Link.visits h.sync N a)
  obtain ⟨b,rfl,hb⟩ := U.fiber_index a e
  exact ⟨b,rfl,hb⟩

lemma thru (h : Aligned N L) (a : U.Index n) :
    ∃ G : Ride C L n, G.Hits N a :=
  let ⟨g,hg,e⟩ := Tower.thru (Link.visits h.sync N) a
  ⟨⟨g,hg⟩,e⟩

lemma unique (H : Ride C L n) {a} (h : G.Hits N a) (h' : H.Hits N a) : G = H := by
  have := Tower.unique G.lifts H.lifts (h.trans h'.symm)
  cases G; cases H; congr

def printRef (s : (Bun T n σ ^ d).Section) := gr (ref T n σ) s ∘ G.g

lemma anRef (h : Aligned N L) (s : (Bun T n σ ^ d).Section) (a) :
    AnalyticOnNhd ℂ (G.printRef s ∘ N.d a) (ball 0 N.r) :=
  fun _ hz => gr_analytic _ (G.an (N.plot a) hz) (G.radial h a hz).1

lemma rescaled (h : Aligned N L) {a} (ha : G.Hits N a) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ (d : ℕ) (s : (Bun T n σ ^ d).Section),
      taylor 0 (G.printRef s ∘ N.d a.base) = PowerSeries.rescale ζ (a.jet σ s) := by
  have h0 := mem_ball_self (x:=(0:ℂ)) N.pos
  obtain ⟨u,hu,hr,hc,ht⟩ := exists_taylor_frame (G.an (N.plot a.base) h0) (G.radial h _ h0).1
  have he : u.coord (arm U n σ) = PowerSeries.X ^ a.mult := by
    rw [hc,taylor_congr (g:=id ^ a.mult) ((isOpen_ball.eventually_mem h0).mono
        fun z hz => (G.radial h _ hz).2),
      taylor_pow analyticAt_id,taylor_id,map_zero,zero_add]
  obtain ⟨ζ,hζ,eq⟩ := a.rescaled σ u (hu.trans ha) hr he
  refine ⟨ζ,?_,fun d s => (ht d s).symm.trans (eq d s)⟩
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one a.pos.ne' |>.mp
  rw [← norm_pow,hζ,norm_one,one_pow]

end Ride

lemma coeff_rescale {ζ : ℂ} (h : ‖ζ‖ = 1) (f : ℂ⟦X⟧) (i : ℕ) :
    ‖(PowerSeries.rescale ζ f).coeff i‖ = ‖f.coeff i‖ := by
  rw [PowerSeries.coeff_rescale,norm_mul,norm_pow,h,one_pow,one_mul]

lemma Ride.norm_coeff (G : Ride C L n) (h : Aligned N L) {a} (ha : G.Hits N a)
    (s : (Bun T n σ ^ d).Section) (i : ℕ) :
    ‖(a.jet σ s).coeff i‖ = ‖(taylor 0 (G.printRef s ∘ N.d a.base)).coeff i‖ := by
  obtain ⟨_,hζ,e⟩ := G.rescaled h ha
  rw [e,coeff_rescale hζ]

structure Correct (N : C.Mark U) (L : Link T C.τ σ) (R : Reading S U) : Prop where
  aligned : Aligned N L
  agrees : R.Agrees σ
  eqn {n : ℕ+} {w : ℚ} {k} (G : Ride C L n) {a} (ha : G.Hits N a) (z : S.Col n w k → ℂ) :
    R.view a z = G.printRef (S.sections σ z) ∘ N.d a.base

def grLinear (y : ((T.X n).bc σ).pts ℂ) (d : ℕ) :
    (Bun T n σ ^ d).Section →ₗ[ℂ] ℂ where
  toFun s := gr (ref T n σ) s y
  map_add' := by
    intros
    unfold gr
    split <;> simp
  map_smul' := by
    intros
    unfold gr
    split <;> simp

lemma Aligned.correct (h : Aligned N L) (S : DivTable T) :
    ∃ R : Reading S U, Correct N L R := by
  choose G hG using fun {n} (a : U.Index n) => Ride.thru h a
  let r : Reading S U := ⟨fun a => LinearMap.pi fun x =>
    (grLinear ((G a).g (N.d a.base x)) _).comp (S.sections σ).toLinearMap⟩
  refine ⟨r,h,fun a z i => ?_,?_⟩
  · exact ((G a).norm_coeff h (hG a) (S.sections σ z) i).symm
  intro n w k g a ha z
  rw [g.unique _ ha (hG a)]
  rfl

open DiskSeries

lemma half_bound {f : ℂ⟦X⟧} {r A : ℝ} (hr : 0 < r) (ha : 0 ≤ A)
    (h : ∀ i, ‖f.coeff i‖ ≤ A / r ^ i) :
    Bound f (r/2) (A*2) := by
  intro n
  refine (size_le_sum ..).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), A * ((1:ℝ)/2)^i := by
      rw [max_eq_right (half_pos hr).le]
      refine Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (h i) (by positivity)).trans ?_
      rw [div_pow,div_pow,one_pow]; exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
      gcongr
      apply (div_le_iff_of_neg (by norm_num : (1:ℝ)/2-1 < 0)).mpr
      linarith [show 0 ≤ ((1:ℝ)/2)^(n+1) by positivity]

lemma Ride.bound (G : Ride C L n) (h : Aligned N L) {a} (ha : G.Hits N a)
    {s : (Bun T n σ ^ d).Section} {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ z ∈ closedBall 0 (N.r/2), ‖G.printRef s (N.d a.base z)‖ ≤ A) :
    Bound (a.jet σ s) (N.r/2/2) (A*2) := by
  refine half_bound (half_pos N.pos) hA (fun i => ?_)
  rw [G.norm_coeff h ha]
  exact norm_coeff_taylor (half_pos N.pos)
    ((G.anRef h s _).mono (closedBall_subset_ball (half_lt_self N.pos))) hb i

lemma foot_continuous (C : Scene T) : Continuous C.foot := (T.j.continuous_app _).comp C.cont

lemma shows_bounded (h : Radial N) (S : DivTable T) : ∀ᶠ B : ℝ in atTop,
    ∀ a, ∀ z ∈ closedBall 0 (N.r/2),
      ‖ratio T.refLow S.low (C.foot (N.d a z))‖ ≤ exp B / 2 := by
  refine eventually_all.mpr fun a => ?_
  have hc : ContinuousOn (ratio T.refLow S.low ∘ (C.foot ∘ N.d a)) (closedBall 0 (N.r/2)) := by
    refine ContinuousOn.mono ?_ (closedBall_subset_ball (half_lt_self N.pos))
    intro z hz
    exact (ratio_continuous _ (h a z hz).1).comp_continuousWithinAt (f:=C.foot ∘ N.d a)
      ((foot_continuous C).comp_continuousOn (N.plot a).cont z hz)
  obtain ⟨A,hA⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn hc
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (A*2))]
    with B hB z hz
  exact (hA z hz).trans ((le_div_iff₀ two_pos).mpr hB)

lemma assay_ev (h : Radial N) (S : DivTable T) {m} (hm : U.Capped m) :
    ∀ᶠ B : ℝ in atTop, ∀ σ (L : Link T C.τ σ), L.Sync U → L.Sync S →
      ∀ n, U.Assay S n σ m B := by
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_exp_atTop.eventually (eventually_ge_atTop 16),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds (half_pos (half_pos N.pos))),
    shows_bounded h S] with B hB h16 hr hv σ L hu hs n
  have hn : Aligned N L := ⟨h,hu⟩
  refine ⟨hB,fun _ => h16,hm,?_,?_⟩
  · intro a g
    rw [DivTable.Index.gen, ← a.jet_bc]
    obtain ⟨G,hG⟩ := Ride.thru hn a
    obtain ⟨A,hA⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn
      ((G.anRef hn (((S.data n).split g).bc σ) a.base).continuousOn.mono
        (closedBall_subset_ball (half_lt_self N.pos)))
    exact ⟨_, (G.bound hn hG (le_max_right A 0)
      (fun z hz => (hA z hz).trans (le_max_left ..))).mono hr⟩
  · intro a
    obtain ⟨G,hG⟩ := Ride.thru hn a
    have e : a.jet σ ((arm S n σ).pow 1) = PowerSeries.map σ (a.cross S) := by
      rw [a.jet_eq, LineBundle.Total.read_pow,pow_one]
      exact a.ev_cross S σ
    rw [← e]
    refine ((G.bound hn hG (half_pos (Real.exp_pos B)).le ?_).mono hr).of_le (by linarith)
    intro z hz
    rw [Ride.printRef,Function.comp_apply,← ratio_pow_one,
      G.showRatio hs (h _ _ (closedBall_subset_ball (half_lt_self N.pos) hz)).1]
    exact hv _ z hz

lemma capped_ev (U : DivTable T) : ∀ᶠ m in atTop, U.Capped m :=
  eventually_all.mpr (fun i => eventually_ge_atTop (U.mult i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
