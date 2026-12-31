module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Positive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI

/-!
# Reading and estimating the compact operators

Bridge for the press. We read derivatives using local Draws, also
after centering on a slab. Algebraic transfer for the compact
operator uses the same polynomial naturality as a priori bounds on
all its derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Bill Ax Cal Ultra Filter Topology MeasureTheory ZoomCalc
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

abbrev XK := KV 4
abbrev MK := Sq 4 K
abbrev FK := SlabFG.Field4

open WAction

/-! ## Polynomial input/output rule -/

namespace Track

open WAction.Raw
abbrev Pair := UIdx × X4

variable (P : EE.Rel K (Pair → ℝ)) (X : XK)

def Slot (g : FK) (G : Hy Field4) :=
  P.jet 1 0 (jet g X) (stackJet fun y => jet (@G y.1) y.2)

/-- Omega and metric jets. -/
structure Back (g : FK) (G : Hy Field4) : Prop where
  z : P.r 0 (omega X) (fun y => omegaR y.2)
  dz : P.vec 1 (dz K omega X) (stackV fun y => dz ℝ omegaR y.2)
  ddz : P.mat 2 (ddz K omega X) (stackM fun y => ddz ℝ omegaR y.2)
  slot : Slot P X g G
  inv : P.mat 0 (g X)⁻¹ (stackM fun y => (@G y.1 y.2)⁻¹)

namespace Back

variable {P X} {g h : FK} {G H : Hy Field4}
variable (a : Back P X g G)
include a

theorem put (s : Slot P X h H) :
    P.jet 1 0 (wjet omega h X) (stackJet fun y => wjet omegaR (@H y.1) y.2) :=
  P.weight (p := 0) a.z a.dz a.ddz s

theorem state :
    P.state 1 0 (data omega 0 g X) (stackState fun y => data omegaR 0 (@G y.1) y.2) :=
  ⟨a.put a.slot, a.inv, P.zero⟩

theorem operator :
    P.mat 2 (WAction.B omega g X) (stackM fun y => WAction.B omegaR (@G y.1) y.2) := by
  unfold WAction.B WAction.T
  rw [stack_T]
  exact P.T .ein a.state

theorem varied (s : Slot P X h H) :
    P.mat 2 (dB omega g h X) (stackM fun y => dB omegaR (@G y.1) (@H y.1) y.2) := by
  unfold WAction.dB WAction.dT
  rw [stack_dT]
  exact P.dT .ein a.state (a.put s)

end Back

/-! ## Two instantiations: jet prices, reads -/

-- Form a Track against dummy symbolic data.

variable (x : Hy X4) {r : ℝ}

def cost (hr : 0 ≤ r) : EE.Rel K (Pair → ℝ) where
  r i _ F := Rapid (stepR r) (stepR (-i * r)) (fun [j : UIdx] y => F (j,y)) x
  mono h hi := h.mono (by eprice [mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hi)) hr])
  add h i := h.add i
  neg h := h.neg
  mul h i := (h.mul i).mono (by push_cast; eprice [])
  zero := Lens.const (by simp; eprice [])
  one := Lens.const (by simp; eprice [])
  half := Lens.const (by simp; eprice [])

variable {x}

theorem rise {a : ℝ} {f : Hy (X4 → ℝ)}
    (h : Rapid (stepR r) (stepR a) f x) (i : Fin 4) :
    Rapid (stepR r) (stepR (a - r)) (Cal.D i f) x :=
  ((Rapid.deriv h (.of_forall (stepR_pos _).ne')).map (ContinuousLinearMap.apply ℝ ℝ
    (Pi.single i 1))).mono (by eprice [])

structure Level (r : ℝ) (f : Hy (X4 → ℝ)) (x : Hy X4) : Prop where
  val : Rapid (stepR r) (stepR (-(0:ℕ) * r)) f x
  step (i : Fin 4) : Rapid (stepR r) (stepR (-(1:ℕ) * r)) (Cal.D i f) x
  two (i j : Fin 4) : Rapid (stepR r) (stepR (-(2:ℕ) * r)) (Cal.D i (Cal.D j f)) x

theorem level {f : Hy (X4 → ℝ)} (h : Rapid (stepR r) 1 f x) :
    Level r f x := by
  have a : Rapid (stepR r) (stepR 0) f x := h.mono (by eprice [])
  exact ⟨a.mono (by push_cast; eprice []),
    fun i => (rise a i).mono (by push_cast; eprice []),
    fun i j => (rise (rise a j) i).mono (by push_cast; eprice [])⟩

theorem coarse (hr : 0 ≤ r) {G : Hy Field4} (h : Rapid (stepR r) 1 G x)
    (lz : Rapid (stepR r) 1 omegaR x) (lo : 1 ≲[thin] (G x).det) :
    Rapid (stepR r) (stepR (-(2:ℕ) * r)) (WAction.B omegaR G) x := by
  have e (k l : Fin 4) : Level r (fun y => G y k l) x := level (h.entry k l)
  have z := level lz
  have a : Back (cost x hr) 0 0 G := {
    z := z.val, dz := z.step, ddz := z.two
    slot := ⟨fun k l => (e k l).val, fun i k l => (e k l).step i,
      fun i j k l => (e k l).two i j⟩
    inv := ?_
  }
  exact Lens.matrix a.operator
  intro k l
  exact ((h.inv_matrix (by simpa [blow])).entry k l).mono (by push_cast; eprice [])

def cursor (x : Hy X4) : EE.Rel K (Pair → ℝ) where
  r _ a f := Reads a (fun [j : UIdx] => f (j,x))
  mono h _ := h
  add h i := h.add i
  neg h := h.neg
  mul h i := h.mul i
  zero := .zero
  one := .one
  half := by
    change Reads EE.half EE.half
    simp [EE.half]
    exact .inv (.ofNat _) (by norm_num)

end Track

/-! ## Reads centered at a translated origin -/

variable {X : XK} {x t : Hy X4}

def Marks (X : XK) (t : Hy X4) {B S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
    (f : XK → B) (F : Hy (X4 → S)) :=
  DrawsAt f (fun y => F (y - t)) X

namespace Marks

variable {B S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
  {g : FK} {G : Hy Field4}

theorem reads {f : XK → B} {F : Hy (X4 → S)} (h : Marks X t f F) (hx : Reads X (x+t)) :
    Reads (f X) (F x) := by simpa using DrawsAt.reads h hx

theorem det (h : Marks X t g G) : Marks X t (fun x => (g x).det) (fun x => (G x).det) :=
  DrawsAt.det h

theorem inv (h : Marks X t g G) (hn : (g X).det ≠ 0) :
    Marks X t (fun x => (g x)⁻¹) (fun x => (G x)⁻¹) :=
  DrawsAt.matrix_inv h hn

theorem entry (h : Marks X t g G) (i j : Fin 4) :
    Marks X t (fun x => g x i j) (fun x => G x i j) := DrawsAt.entry h i j

variable [TransferTheory]

theorem D {f : XK → K} {F : Hy (X4 → ℝ)} (h : Marks X t f F) (i : Fin 4) :
    Marks X t (Cal.D i f) (Cal.D i F) := by
  have r : Reads (Pi.single i 1 : XK) (Pi.single i 1) := by
    intro j
    by_cases hj : j = i
    · simp only [hj, Pi.single_eq_same]; exact .one
    simp only [Pi.single_eq_of_ne hj]; exact .zero
  simpa only [Marks, sub_eq_add_neg, fderiv_comp_add_right] using! DrawsAt.difZ h r

theorem slot (h : Marks X t g G) (hx : Reads X (x+t)) : Track.Slot (Track.cursor x) X g G :=
  ⟨h.reads hx, fun i k l => ((h.entry k l).D i).reads hx,
    fun i j k l => (((h.entry k l).D j).D i).reads hx⟩

end Marks

structure Report (X : XK) (t x : Hy X4) (g : FK) (G : Hy Field4) : Prop where
  hx : Reads X (x+t)
  factor : Marks X t omega omegaR
  metric : Marks X t g G
  unit : (g X).det ≠ 0

namespace Report

variable [TransferTheory] {g h : FK} {G H : Hy Field4} (r : Report X t x g G)
include r

theorem back : Track.Back (Track.cursor x) X g G :=
  ⟨r.factor.reads r.hx, fun i => (r.factor.D i).reads r.hx,
    fun i j => ((r.factor.D j).D i).reads r.hx,
    r.metric.slot r.hx, (r.metric.inv r.unit).reads r.hx⟩

theorem ein : Reads (WAction.B omega g X) (WAction.B omegaR G x) :=
  r.back.operator

theorem vary (s : Marks X t h H) :
    Reads (dB omega g h X) (dB omegaR G H x) :=
  r.back.varied (s.slot r.hx)

open EE.Spot

theorem drain (s : Marks X t h H) :
    Reads (resDiv omega g h X) (resDiv omegaR G H x) := by
  have u := (r.metric.inv r.unit).reads r.hx
  have a := s.reads r.hx
  have z : Reads (dz K omega X) (dz ℝ omegaR x) := r.back.dz
  have b : Reads (EE.pair (g X)⁻¹ (h X)) (EE.pair (G x)⁻¹ (H x)) := by
    unfold EE.pair
    exact .sum fun i _ => .sum fun j _ => .mul (u i j) (a i j)
  unfold resDiv divC
  refine .sub (.add ((r.factor.reads r.hx).smul ?_) (b.smul z))
    (.smul (.ofNat _) (a.mulVec (u.mulVec z)))
  have d : Reads (dm g X) (dm G x) := r.back.slot.first
  have e : Reads (dm h X) (dm H x) := (s.slot r.hx).first
  have c : Reads (christ g X) (christ G x) := by
    intro i j k
    unfold christ EE.christ
    exact .mul (Track.cursor x).half (.sum fun l _ =>
      .mul (u i l) (.sub (.add (d j k l) (d k j l)) (d l j k)))
  intro i
  simp only [divCov, EE.divCov, EE.nabla, Matrix.of_apply]
  exact .sum fun j _ => .sum fun k _ => .mul (u j k)
    (.sub (e j k i) (.sum fun l _ =>
      .add (.mul (c l j k) (a l i)) (.mul (c l j i) (a k l))))

end Report

/-! ## Rapid prices and transfer -/

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {p r : ℝ} {a δ : Hy ℝ} {f : Hy (X4 → Y)}

theorem Lens.iter {k : ℕ∞} (h : Lens k a f x) (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
    ‖iteratedFDeriv ℝ n f x‖ ≲[thin] a :=
  (h.jet n hn).iter (.of_forall le_rfl)

theorem Lens.translate {k : ℕ∞} (h : Lens k a f (x+t)) :
    Lens k a (fun y => f (y+t)) x :=
  .of_iter (h.smooth.mono fun s => s.comp (g := fun y => y+t)
    (.of_contDiff (by fun_prop))) (fun n hn => by
      simpa only [iteratedFDeriv_comp_add_right] using h.iter n hn)

namespace Rapid

theorem translate (h : Rapid δ a f (x+t)) : Rapid δ a (fun y => f (y+t)) x :=
  h.eq (.of_forall fun v => by rw [blow, blow, add_right_comm])

theorem across (h : Rapid δ a f (x + δ • t)) : Lens ⊤ a (blow δ x f) t := by
  have q : Lens ⊤ a (blow δ (x + δ • t) f) (t + -t) := by simpa
  exact q.translate.eq (.of_forall fun v => by
    rw [blow, blow, add_assoc, ← smul_add, add_left_comm t v]; simp)

variable (h : Rapid (stepR r) (stepR p) f x)
include h

theorem smooth : Ev (SmoothNear f x) :=
  h.smoothNear (.of_forall (stepR_pos _).ne')

theorem bound (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≲[thin] stepR (p - n*r) := by
  have e : Ev (‖iteratedFDeriv ℝ n (blow (stepR r) x f) 0‖ =
      |stepR r|^n * ‖iteratedFDeriv ℝ n f x‖) :=
    h.smooth.mono fun s => iter_blow _ _ s
  eprice [h.iter n le_top, e]

theorem finite (n : ℕ) (hr : 0 ≤ r) :
    Lens n (stepR (p - n*r)) f x :=
  .of_iter h.smooth fun k hk => by
    have hn : (k : ℝ) ≤ n := Nat.cast_le.mpr (Nat.cast_le.mp hk)
    eprice [h.bound k, mul_le_mul_of_nonneg_right hn hr]

end Rapid

theorem Rapid.sharp {q : ℝ}
    (h : ∀ v : Hy X4, ‖v‖ ≺[thin] 1 →
      Rapid δ (stepR p) f (x + δ • v) ∧
      ‖f (x + δ • v)‖ ≲[thin] stepR q) :
    Rapid δ (stepR q) f x :=
  Lens.restore (fun v hv => (h v (by simpa using hv)).1.across)
    (fun v hv => (h v (by simpa using hv)).2)

theorem rate {U : Set XK}
    (h : ∀ {X}, X ∈ U → ∀ {x : Hy X4}, Reads X x → Rapid (stepR r) (stepR p) f x) :
    RateZ f U p r :=
  fun _ hm _ hx n => ⟨(h hm hx).smooth.mono
    (fun s => s.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), (h hm hx).bound n⟩

/-- Realizing a symbolic field. -/
structure Stock (p r : ℝ) (g : FK) (G : Hy Field4) : Prop where
  reads {X : XK} {x : Hy X4} (hx : Reads X x) : Reads (g X) (G x)
  rapid {X : XK} {x : Hy X4} (hx : Reads X x) : Rapid (stepR r) (stepR p) G x

section

variable {g : FK} {G : Hy Field4}

theorem Stock.shift {T : XK} (h : Stock p r g G) (ht : Reads T t)
    (hp : ∀ x, g (x + T) = g x) : Stock p r g (fun x => G (x+t)) where
  reads hx := by rw [← hp]; exact h.reads (hx.add ht)
  rapid hx := (h.rapid (hx.add ht)).translate

theorem Stock.marks (h : Stock p r g (fun x => G (x - t))) :
    Marks X t g G :=
  ModelsOn.drawsAt (fun _ _ _ hx => h.reads hx)
    (rate fun _ => h.rapid).tame .univ

theorem stored_stock [TransferTheory] {period : XK} {r' : ℝ}
    (s : Stored p r' period g) (hr : r' ≤ r) (m : Matches g G)
    (hs : Ev (ContDiff ℝ ∞ G)) : Stock p r g G where
  reads hx := m.models trivial hx
  rapid {X} {_} hx := by
    have a := (m.models.mono (Set.subset_univ _)).rate_of_hol
      (m.tame.mono (Set.subset_univ _)) (s.hol X) (fun x _ => s.price x)
    exact rapid_of_rate (hs.mono SmoothNear.of_contDiff)
      (by eprice [hr]) (fun n => (a mem_disc_self hx n).2)

def duplex : M4 →L[ℝ] M4 :=
  LinearMap.toContinuousLinearMap {
    toFun := evenM
    map_add' x y := by simp [evenM]; abel
    map_smul' c x := by simp [evenM, ← smul_add]; exact smul_comm .. }

omit [Zoom] in
theorem duplex_sym (x : M4) : (duplex x).IsSymm := by
  change (evenM x)ᵀ = evenM x
  simp [evenM, add_comm]

theorem even_sym {x : MK} (h : x.IsSymm) : evenM x = x := by
  rw [evenM, h.eq, ← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]

theorem Stock.dual (h : Stock p r g G) :
    Stock p r (fun x => evenM (g x)) (fun x => duplex (G x)) where
  reads hx :=
    .smul (.inv (.ofNat 2) (by norm_num : (2:K) ≠ 0)) (.add (h.reads hx) (fun i j => h.reads hx j i))
  rapid hx := (h.rapid hx).map duplex

theorem Stock.fold (h : Stock p r g G) (hg : ∀ x, (g x).IsSymm) :
    Stock p r g (fun x => duplex (G x)) := by
  simpa only [fun x => even_sym (hg x)] using h.dual

end

open Classical in
def redact (s : Set X4) (G : Field4) : Field4 := fun x => if x ∈ s then 0 else G x

def engrave (η : ℝ) (s : Set X4) (G : Field4) : Field4 :=
  fun x => duplex (realizeRaw η (redact s G) x)

omit [Zoom] in
theorem engrave_zero [FilterTheory] {η : ℝ} {s : Set X4} {x : X4}
    (hp : 0 < η) (hs : Metric.closedBall x (2*η) ⊆ s) (G : Field4) :
    engrave η s G =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.closedBall_mem_nhds x hp] with y hy
  rw [engrave, realizeRaw_local (h := 0) ?_, realizeRaw_zero, Pi.zero_apply,
    map_zero]
  rw [two_mul] at hs
  intro v hv
  exact ite_eq_left (hs ((dist_triangle v y x).trans (add_le_add hv hy)))

theorem engrave_stock [TransferTheory] [FilterTheory]
    {per : XK} {g : FK} {G : Hy Field4} {s : Hy (Set X4)}
    {r' : ℝ} (h : Stored p r' per g) (hr : r' ≤ r) (hp : 0 ≤ r)
    (hsym : ∀ x, (g x).IsSymm) (hm : ModelsOn g G Set.univ)
    (clean : ∀ {X} {x : Hy X4}, Reads X x → Ev (x ∈ s) → g X = 0) :
    Stock p r g (engrave (stepR (r+1)) s G) := by
  have a : ModelsOn g (redact s G) Set.univ := by
    intro X _ x hx
    by_cases b : Ev (x ∈ s)
    · rw [clean hx b]
      exact Reads.zero.congr (b.mono fun e => (ite_eq_left e).symm)
    exact (hm trivial hx).congr ((ultra.eventually_not.mpr b).mono (fun _ e => (ite_eq_right e).symm))
  obtain ⟨m,t⟩ := a.realizedOn (fun x _ => ⟨Set.subset_univ _, h.hol x⟩)
    ((max_le hr hp).trans_lt (lt_add_one _)) (.of_forall (stepR_pos _)) ⟨.rfl,.rfl⟩
  exact (stored_stock h hr ⟨m,t⟩ (.of_forall (realizeRaw_spec _ _).1)).fold hsym

/-! ## At the working height -/

structure Session (d : Day) (r : ℝ) : Prop extends d.Sound where
  high : (10000 : ℝ) ≤ d.k
  rate : r ∈ Set.Icc σG (3 * σG)

theorem read_vector (h : ‖x‖ ≲[thin] 1) : ∃ X : XK, Reads X x :=
  Moderate.exists_norm_value (.of_thin (p := 0) (by simpa))

namespace Session

variable {d : Day} (s : Session d r)
include s

theorem positive : 0 < r := lt_of_lt_of_le (by norm_num) s.rate.1

variable [TransferTheory]

theorem seed_stock : Stock 0 r d.seed.g d.raw.g :=
  (stored_stock s.good.ready.cloth (le_trans (by norm_num) s.rate.1)
    s.good.traces.cloth (s.good.traces.filed.mono fun a => a.cloth.smooth)).dual

theorem seed_small (hx : Reads X x) : Lens 3 1 d.raw.g x := by
  refine Lens.map duplex (Lens.of_iter (s.good.traces.filed.mono fun a =>
    .of_contDiff a.cloth.smooth) (fun n hn => ?_))
  have k : n ≤ 1000 := Nat.cast_le.mp (hn.trans (by decide))
  have m := s.good.traces.cloth
  simpa using (m.models.price_iter_iff m.tame .univ hx).mpr
    (fun _ h => s.good.low.cloth k _ h)

variable {G : Hy Field4}

theorem gap (hg : Stock 0 r d.g G) (hx : Reads X x) :
    Lens 3 (stepR d.k) (fun x => G x - d.raw.g x) x := by
  have a : Rapid (stepR r) (stepR (1.8*d.k)) (fun x => G x - d.raw.g x) x := by
    refine Rapid.sharp (p := 0) fun v hv => ?_
    obtain ⟨_,hy⟩ := read_vector hv.bound
    have e := hx.add ((Reads.mon r).smul hy)
    exact ⟨(hg.rapid e).sub (s.seed_stock.rapid e),
      ((hg.reads e).sub (s.seed_stock.reads e)).price_norm_iff.mp (s.g_near _)⟩
  have hb : d.k ≤ 1.8*(d.k : ℝ) - (3:ℕ) * r := by linarith [s.high, s.rate.2]
  exact (a.finite 3 s.positive.le).mono (by eprice [hb])

theorem metric (hg : Stock 0 r d.g G) (hx : Reads X x) : Lens 3 1 G x :=
  (((s.gap hg hx).mono (by eprice [s.high])).add (s.seed_small hx)).eq
    (.of_forall fun _ => (sub_add_cancel ..).symm)

/-- Sufficient samples for controlling the compact defect. -/
structure Sample (d : Day) (G : Hy Field4) (r : ℝ) (X : XK) (t x : Hy X4) : Prop where
  hx : Reads X (x+t)
  z : Marks X t omega omegaR
  g : Marks X t d.g G
  det : Low 0 (d.g X).det
  rapid : Rapid (stepR r) 1 G x
  factor : Rapid (stepR r) 1 omegaR x
  price : Price d.k (WAction.B omega d.g X)

omit s [TransferTheory] in
theorem Sample.report (h : Sample d G r X t x) : Report X t x d.g G :=
  ⟨h.hx,h.z,h.g,h.det.ne_zero⟩

omit s [TransferTheory] in
theorem Sample.low (h : Sample d G r X t x) : 1 ≲[thin] (G x).det := by
  simpa using (h.g.det.reads h.hx).low_iff.mp h.det

theorem error (h : ∀ v : Hy X4, ‖v‖ ≺[thin] 1 →
    ∃ X, Sample d G r X t (x + stepR r • v)) :
    Lens 1 (stepR (d.k - r)) (WAction.B omegaR G) x := by
  have a : Rapid (stepR r) (stepR d.k) (WAction.B omegaR G) x := by
    refine Rapid.sharp (p := -(2 : ℕ) * r) fun v hv => ?_
    obtain ⟨_,m⟩ := h v hv
    exact ⟨Track.coarse s.positive.le m.rapid m.factor m.low,
      m.report.ein.price_norm_iff.mp m.price⟩
  simpa using a.finite 1 s.positive.le

end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
