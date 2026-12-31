module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PB.Theater
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabAlmanacBenchLAS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBFeedback
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Wave machine preparation tools (Ha, Xg, Ir)

* Narrowing for chambers with pin-crossing geometry.
* Enlarging to a full chamber; radial clearing and ancient uniqueness.
* Feedback criterion with an actuation aperture.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PB

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Ground Ultra Micro WJ
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
## Stability by narrowing (Xg)

For a stationary local wave machine on a chamber with crossing pin geometry,
derive spectral stability, given the transport condition. Use a sequence
of slightly modified operators with narrower cones. Each is nilpotent in
the sense of solution maps on the chamber: narrowed cones ensure finite
lifetime by comparison with a clear approximant from pin geometry.
Pass to the limit by the chamber stability theory (its converse direction,
at rates in a spectral gap). See also PB feedback for chambers with other
traps, requiring actuator stabilization instead.
-/

section
open Cone.Extensions

open _root_.Matrix

/-! ### Crossing geometry -/

variable {f g : V 4 → Mat 4 4} {K : Set (V 3)} {P : ℝ}

/-- Every strict periodic narrowing has finite lifetime. -/
def Pinch (g : V 4 → Mat 4 4) (K : Set (V 3)) (P : ℝ) : Prop :=
  ∀ f : V 4 → Mat 4 4,
    Continuous f → (∀ y, Sliced (f y)) →
    Function.Periodic f (tx P 0) →
    (∀ y ∈ tube K, ∀ v, (Cone.ofSlice (f y)).causal v → v ≠ 0 →
      (Cone.ofSlice (g y)).time v) →
    Lifetime f K

theorem Reach.widen {y z : V 4} (h : Reach f K y z)
    (hs : ∀ x ∈ tube K, ∀ v, (Cone.ofSlice (f x)).causal v →
      (Cone.ofSlice (g x)).causal v) :
    Reach g K y z := by
  obtain ⟨p,hp,hm,h₀,h₁⟩ := h
  refine ⟨p,⟨hp.continuousOn,?_⟩,hm,h₀,h₁⟩
  exact fun b _ _ e hI hb => hp.test_le b e hI fun t ht =>
    ⟨(hb t ht).cdAt, fun v hv => (hb t ht).nonneg v (hs _ (hm (hI ht)) v hv)⟩

theorem frame_wrap (hP : 0 < P) {x} (hx : x ∈ tube K) :
    ∃ i : ℤ, x + i • tx P 0 ∈ frame K 0 P := by
  obtain ⟨i,hi⟩ := (existsUnique_add_zsmul_mem_Ico hP (x 0) 0).exists
  refine ⟨i, ?_, ?_⟩
  · simpa only [tube, mem_preimage, ← Int.cast_smul_eq_zsmul ℝ, sp_add,sp_smul,sp_tx,smul_zero,add_zero] using hx
  · simpa using Ico_subset_Icc_self hi

/-- Crossing in an enclosing pin shell suffices. -/
theorem pinch_of_pin [Geometry.ReachAPI] {a b : ℝ} {p : ℝ → V 4}
    (hp : Geometry.Pinned g a b P p) (hP : 0 < P) (hK : IsCompact K)
    (hs : tube K ⊆ Geometry.shell a b)
    (hg : ∀ y ∈ tube K, Sliced (g y)) :
    Pinch g K P := by
  intro f hc hf ht hn
  obtain ⟨m,hc',h⟩ := hp.clear
  have hw : ∀ᶠ n in atTop, ∀ y ∈ frame K 0 P, ∀ v,
      (Cone.ofSlice (f y)).causal v → ‖v‖ = 1 → (Cone.ofSlice (m n y)).time v := by
    refine (compact_frame hK).eventually_all fun y hy =>
      Cone.eventually_forall_causal_unit (((hc.cone_ofSlice hf).tendsto y).comp tendsto_snd)
        (fun v hv h₁ => ?_)
    exact ((hc' y (hs hy.1)).comp tendsto_fst).eventually_time tendsto_snd
      (hg y hy.1).good (hn y hy.1 v hv (norm_pos_iff.mp (by rw [h₁]; norm_num)))
  obtain ⟨n,hw⟩ := hw.exists
  obtain ⟨hs',ht',hu⟩ := h n
  obtain ⟨D,hD⟩ := Geometry.Tube.flight hs' hP ht' hu
  refine ⟨D,fun y z hz => hD y z (Lor.Causal.mono (Reach.widen hz ?_) hs)⟩
  intro x hx v hv
  by_cases h0 : v = 0
  · rw [h0]; exact Cone.causal_zero _
  have hd := (hs'.regular x (hs hx)).sliced_near.self_of_nhds.good
  obtain ⟨i,hi⟩ := frame_wrap hP hx
  have hb := hw _ hi (‖v‖⁻¹ • v)
  rw [ht.zsmul i, ht'.zsmul i] at hb
  have pos := norm_pos_iff.mpr h0
  have he := hd.time_smul pos (hb (hv.smul (by positivity))
    (by rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ pos.ne']))
  rw [smul_inv_smul₀ pos.ne'] at he
  exact (hd.time_iff_causal.mp he).1

/-! ### Narrow the principal symbol

We just subtract ε times the spatial identity. On dual cones,
nonzero old causal covectors become strictly timelike covectors.
The zeroth column gives a common orientation.
-/

namespace Narrow

def D : Mat 4 4 := diagonal fun i => if i = 0 then 0 else 1

lemma D_zero (i) : D i 0 = 0 := by simp [D,diagonal_apply]

variable {a : Mat 4 4} {ε : ℝ} {p v : V 4}

lemma sliced (ha : GoodA a) : Sliced a⁻¹ :=
  ⟨ha.1.inv, by rw [ha.1.inv_inv, ha.2]; norm_num⟩

lemma time (ha : GoodA a) : (Cone.ofSlice a⁻¹).time (-a.col 0) := by
  simpa only [ha.1.inv_inv] using (sliced ha).inv_col_time

lemma neg (ha : GoodA a) (h : bil a p p ≤ 0) (hn : p ≠ 0) (he : 0 < ε) :
    bil (a - ε • D) p p < 0 := by
  by_cases hz : ∃ i, i ≠ 0 ∧ p i ≠ 0
  · have hd : 0 < bil D p p := by
      rw [bil,D,dotProduct]
      refine Finset.sum_pos' (fun i _ => ?_) ?_
      · rw [mulVec_diagonal]; split
        · simp
        · simpa using mul_self_nonneg (p i)
      · obtain ⟨i,hi,hp⟩ := hz
        refine ⟨i,Finset.mem_univ _,?_⟩
        simpa only [mulVec_diagonal, ite_eq_right hi, one_mul] using mul_self_pos.mpr hp
    rw [bil, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]
    exact sub_neg.mpr (h.trans_lt (mul_pos he hd))
  · push Not at hz
    have eq : p = (p 0) • (Pi.single 0 1 : V 4) := by
      ext i
      by_cases hi : i = 0
      · subst i; simp
      · simp [hi,hz i hi]
    have hp : p 0 ≠ 0 := fun h0 => hn (by rwa [h0, zero_smul] at eq)
    rw [eq, bil_smul_smul, bil_single, Matrix.sub_apply, Matrix.smul_apply,
      D_zero, smul_zero, sub_zero, ha.2]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hp) (by norm_num)

theorem strict (ha : GoodA a) (hb : GoodA (a - ε • D)) (he : 0 < ε)
    (hv : (Cone.ofSlice (a - ε • D)⁻¹).causal v) (hn : v ≠ 0) :
    (Cone.ofSlice a⁻¹).time v := by
  have ga := (sliced ha).good
  have gb := (sliced hb).good
  refine ga.time_iff_forall_mono.mpr (fun p hp hp' => ?_)
  have ht : (Cone.ofSlice (a - ε • D)⁻¹).temporal p := by
    refine (gb.temporal_iff_bil (time hb)).mpr ⟨?_, ?_⟩
    · have g := ga.mono_bil_nonpos hp
      rw [Cone.ofSlice_g, ha.1.inv_inv] at g
      rw [Cone.ofSlice_g, hb.1.inv_inv]
      exact neg ha g hp' he
    · have e : (a - ε • D).col 0 = a.col 0 := by ext; simp [col,D_zero]
      rw [e]; exact ga.mono_dot_pos hp hp' (time ha)
  exact ht v hv hn

variable {I : Type}

def spatial (I : Type) : Ground (LC I ℝ) := fun _ _ => (D,0,0)

def tighten (l : Machine I) (ε : ℝ) : Machine I :=
  { l with lc := l.lc - ε • spatial I }

variable [Fintype I] {l : Machine I} {c : Shop}

lemma layout (h : Service l c 250000) (hP : 0 < P)
    (hp : l.Periodic P) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (tighten l ε).Layout := by
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ frame cube 0 P,
      GoodA ((l.lc.uncurry y).a - ε • D) := by
    refine (compact_frame isCompact_cube).eventually_all (fun y _ => ?_)
    have ht : Tendsto (fun z : ℝ × V 4 => (l.lc.uncurry z.2).a - z.1 • D)
        ((𝓝 0) ×ˢ 𝓝 y) (𝓝 (l.lc.uncurry y).a) := by
      simpa using (((h.lcd (z := y)).continuousAt.fst.tendsto.comp tendsto_snd).sub
        (tendsto_fst.smul (tendsto_const_nhds (x := D))) :
        Tendsto _ ((𝓝 (0 : ℝ)) ×ˢ 𝓝 y) _)
    filter_upwards [ht.eventually (h.layout.good _ _).1.eventually_symm] with z hz
    have hz' : GoodA (l.lc.uncurry z.2).a := h.layout.good _ _
    refine ⟨hz (hz'.1.isSymm.sub ((isSymm_diagonal _).smul _)), ?_⟩
    rw [Matrix.sub_apply, hz'.2, Matrix.smul_apply, D_zero, smul_zero, sub_zero]
  filter_upwards [hall] with ε hε
  refine ⟨h.layout.choice,h.layout.damp,h.layout.k,fun t x => ?_,h.layout.schedule⟩
  obtain ⟨k,hk⟩ := exists_grid_cube x
  obtain ⟨i,hi⟩ := (existsUnique_add_zsmul_mem_Ico hP t 0).exists
  rw [zero_add] at hi
  have g := hε (tx (t+i • P) (x + grid k)) (by
    simpa [frame,tube] using And.intro hk (Ico_subset_Icc_self hi))
  rw [uncurry_tx,hp.lc.zsmul i,Cake_mem_per h.lc t trivial x k] at g
  exact g

omit [Fintype I] in
lemma period (h : l.Periodic P) : (tighten l ε).Periodic P :=
  ⟨h.lc.sub (fun _ => rfl), h.pulse, h.delay⟩

omit [Fintype I] in
lemma time_imp (hl : l.Layout) (h : (tighten l ε).Layout) (he : 0 < ε)
    {x : V 4} (hv : (Cone.ofSlice ((tighten l ε).g x)).causal v) (hn : v ≠ 0) :
    (Cone.ofSlice (l.g x)).time v :=
  strict (hl.good _ _) (h.good _ _) he hv hn

lemma fit (hl : l.Layout) (h : (tighten l ε).Layout) (he : 0 < ε)
    (hf : l.Fit c) : (tighten l ε).Fit c := by
  have past {S} (hp : Shop.Past l.g univ S) : Shop.Past (tighten l ε).g univ S := by
    refine ⟨hp.isClosed, fun x hx ht w hw hb => ?_⟩
    have hg : (Cone.ofSlice ((tighten l ε).g x)).Good :=
      (sliced (h.good _ _)).good
    have hw' : (Cone.ofSlice ((tighten l ε).g x)).time w := ⟨hb,hw⟩
    exact hp.step x hx ht w hw
      (time_imp hl h he (hg.causal_of_time hw') (hg.ne_zero hw')).1
  exact ⟨hf.shop,past hf.out,past hf.inner,hf.sender⟩

theorem similar [RegAPI]
    (he : l.Established P 250000)
    (h : Service l c 250000)
    {e : Hy ℝ} (hn : Near (𝓝 0) e) :
    l.Similar 250000 (tighten l e) := by
  refine ⟨hn.ev (layout h (zero_lt_one.trans_le he.one) he.period),
    he.similar.count,he.similar.span,?_,he.similar.sensor,he.similar.sender⟩
  obtain ⟨r,hr⟩ : (Cake 250000).mem (spatial I) :=
    Iso_mem_cake (k := 300000)
      ((Profile.const _).iso (fun _ => rfl) zero_lt_one)
      (fun _ _ _ _ => rfl) (by norm_num) (by norm_num)
  refine ⟨|-e| * r, ?_, ?_⟩
  · filter_upwards with _
    simpa [tighten] using Cake_valid.smul (-e) hr
  · have ht : Near (𝓝 (|- (0 : ℝ)| * r)) (|-e| * r) :=
      Tendsto.mul (Tendsto.abs (Tendsto.neg hn)) tendsto_const_nhds
    have ht' : Near (𝓝 (0 : ℝ)) (|-e| * r) := by simpa using ht
    exact Budget.little_base.mpr (little_one_iff.mpr (near_zero_iff.mp ht'))

end Narrow

/-! ### Chamber stability -/

variable {I : Type} [Fintype I] [DecidableEq I] {l : Machine I} {c : Shop} {α : ℝ}

/-- Periodic machine with transport control at target rate. -/
structure Cast (l : Machine I) (c : Shop) (P α : ℝ) : Prop where
  theater : Theater c
  accepts : ∃ st, c.Accepts st
  fit : l.Fit c
  est : l.Established P 250000
  cold : ∀ j ∈ Icc 1 40, l.Cold c P j α

omit [DecidableEq I] in
theorem service_continuous {r} (h : Service l c r) : Continuous l.g :=
  continuous_iff_continuousAt.mpr fun _ => h.gcd.continuousAt

omit [DecidableEq I] [Fintype I] in
theorem periodic_g (h : l.Periodic P) : Function.Periodic l.g (tx P 0) := by
  intro z
  rw [Machine.g, uncurry, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero,h.lc]
  rfl

namespace Cast
open scoped FilterAll

variable [LabelAPI] (h : Cast l c P α)
include h

theorem service : Service l c 250000 :=
  Service.of_station h.est h.fit

theorem post : l.Post c P 250000 :=
  h.est.post h.fit h.theater.periodic

variable [He.RenewalAPI]

theorem colder : ∃ β < α, l.Cold c P 1 β ∧ l.Cold c P 32 β ∧ l.Cold c P 40 β := by
  have get := fun j hj => He.RenewalAPI.strict h.est.one h.post.regular (h.cold j hj)
  obtain ⟨a,ha,ha'⟩ := get 1 (by constructor <;> norm_num)
  obtain ⟨b,hb,hb'⟩ := get 32 (by constructor <;> norm_num)
  obtain ⟨d,hd,hd'⟩ := get 40 (by constructor <;> norm_num)
  exact ⟨max a (max b d), max_lt ha (max_lt hb hd),
    ha'.mono (by simp), hb'.mono (by simp), hd'.mono (by simp)⟩

variable [BenchLAS] [RegAPI] [StabilityAPI]
  [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]

open Narrow in
theorem crossing (hp : Pinch l.g (pitch c) P) (hs : Confined l ∅) :
    l.NoTrail c 32 α := by
  -- Choose gap.
  have hr : (32 : ℝ) ≤ 250000 + 1 := by norm_num
  have hP := zero_lt_one.trans_le h.est.one
  obtain ⟨β,hβ,h₁,h₂,h₃⟩ := h.colder
  have clean := (StabilityAPI.spectrum h.post.basic h.accepts h₁ h₂ h₃).clean
  obtain ⟨u,_,hlo,hu,hhi,gap,_⟩ :=
    clean.gaps le_rfl (mul_lt_mul_of_pos_right hβ hP)
  rw [← div_mul_cancel₀ u hP.ne'] at gap
  suffices hz : l.Zero c P 32 (u/P) by
    apply (h.post.zero_iff (by norm_num) hr).mp
    exact eq_bot_iff.mpr ((Green.past_anti Shop.state_valid
      (by rw [div_mul_cancel₀ _ hP.ne']; exact (hu.trans hhi).le)).trans_eq hz)
  -- Use converse persistence at this rate.
  obtain ⟨e,he⟩ := exists_near (𝓝[>] (0 : ℝ))
  have he' : Ev (0 < e) := he.ev self_mem_nhdsWithin
  have hm := similar h.est h.service (he.mono nhdsWithin_le_nhds)
  have hf : Ev ((tighten l e).Fit c) :=
    filter_all _i => Narrow.fit h.est.layout ¡(hm.layout) ¡he' h.fit
  refine StabilityAPI.converse h.post (by norm_num) hr
    (h₂.mono ((lt_div_iff₀ hP).mpr hlo).le) gap
    (hm.upper h.est (hf.mono Machine.Fit.erase) hr) (hm.ready h.est hf) ?_
  filter_upwards [he',hf,hm.established h.est (.of_forall (period h.est.period))]
    with _ he hf hm
  -- The narrow chamber has nilpotent solution propagation.
  have h' := Service.of_station hm hf
  have hl := hp _ (service_continuous h') (fun _ => h'.sliced) (periodic_g hm.period)
    (fun _ _ _ hv hn => time_imp h.est.layout hm.layout he hv hn)
  exact hl.power h.theater h' hs (hm.post hf h.theater.periodic).stationary hr _

end Cast

end

/-!
## Chamber extensions, radial clearing

During preparation, we will use chambers with outlet radius carefully
chosen to meet actuator location requirements. We show how to
enlarge to the full E cap by propagation in a radial band.

For use also in the reversed I chamber, we first detail the ancient
uniqueness consequence of stability: not requiring a machine solution,
only a solution on the central stage. Such solutions go undetected by
canonicality conditions but we can compare to machine solutions from
each grid time onwards.

We also formalize propagation in a radial band to clear remaining values
in both situations: the E extension, and between a vanishing I collar and
the chosen inlet.
-/

section

variable {I : Type} [Fintype I] {l : Machine I} {c : Shop}
  {r P α : ℝ} {K : Set (V 3)} {w u : Ground (I → ℝ)}

/-! ### Uniqueness on the central stage -/

def Aural (l : Machine I) (c : Shop) : Prop :=
  ∀ i < l.delay.count, footprint (l.delay.sensor i) ⊆ tube (pitch c)

lemma cut_jet [StateAPI] {T : Set ℝ} {t : ℝ} (ht : t ∈ T) (hc : c.Good)
    (hw : w.Class 1 T) (hu : u.Class 1 T)
    (hp : (Phase.gauge 20).mem (w.pair t)) (hq : (c.state 20 t).mem (u.pair t))
    (he : u.pair t = c.cutPair (w.pair t)) :
    EqOn (w.j1 t) (u.j1 t) (closure c.out) := by
  obtain ⟨hx,hy⟩ := (StateAPI.cut_congr hc hp (Shop.state_mem.mp hq).2).mp
    ((Shop.cutPair_of_state hq).trans he).symm
  change EqOn (w t) (u t) _ at hx
  refine EqOn.closure ?_ ((hw.j1 (k := 0)).space ht).continuous
    ((hu.j1 (k := 0)).space ht).continuous
  intro z hz
  refine Prod.ext (hx hz) (funext fun i => ?_)
  rw [hw.grad ht, hu.grad ht]
  cases i using Fin.cases with
  | zero => exact hy hz
  | succ i =>
    rw [derivSlice_succ, derivSlice_succ]
    exact (hx.eventuallyEq_of_mem (hc.out.torOpen.isOpen.mem_nhds hz)).pd_eq

/-- Strong solution on stage, extended jets in phase class
(the extension need not solve). -/
structure Thin (l : Machine I) (c : Shop) (t : ℝ) (w u : Ground (I → ℝ)) : Prop where
  cd (y : V 4) : y 0 ≤ t → sp y ∈ pitch c → ContDiffAt ℝ 2 w.uncurry y
  eqn (y : V 4) : y 0 ≤ t → sp y ∈ pitch c → (l.raw w).uncurry y = 0
  cls : u.Class 2 (Iic t)
  safe (s) : s ≤ t → c.Safe s (u s)
  jets (y : V 4) : y 0 ≤ t → sp y ∈ pitch c → w.j1.uncurry y = u.j1.uncurry y

section
variable [PDE.FinitePropagation] [StateAPI] [RunAPI] {a b t : ℝ}

theorem Theater.compare (hc : Theater c) (h : Service l c r)
    (hs : Aural l c) (ha : l.Aligned a) (hab : a < b) (hb : b ≤ t)
    (hw : Thin l c t w u) (hp : (Phase.gauge 20).mem (u.pair a))
    {v} (hv : l.Sol c 20 (Icc a b) 0 v)
    (he : v.pair a = c.cutPair (u.pair a)) :
    EqOn w.j1.uncurry v.j1.uncurry (frame (pitch c) a b) := by
  have ht {z} (hz : z ∈ frame (pitch c) a b) := hz.2.2.trans hb
  refine l.delay.unique
    (B := {z | z 0 = a ∨ sp z ∈ closure (c.inner 0)})
    (compact_frame hc.compact)
    (fun _ _ => h.layout.good ..)
    (fun _ _ => h.lcd.continuousAt.continuousWithinAt)
    (fun _ _ => h.gcd)
    (fun hi => (h.layout.schedule hi).2) ?_ (fun _ hz => hw.cd _ (ht hz) hz.1)
    (fun _ hz => hv.smooth.at hz.2) ?_ ?_ ?_
  · intro z hz i hi hn s hs' x hx hx'
    have h0 := ((Nat.zero_le _).trans_lt hi).ne'
    obtain ⟨hl, _, hp, hd⟩ := h.layout.schedule h0
    obtain ⟨m, hm⟩ := ha h0
    exact ⟨hs i hi (tx_mem_footprint hx hx'),
      (hd.sender i).first hp (hm.symm ▸ Listens.Icc hl m b) hz.2 hn hs'⟩
  · intro z hz
    refine or_iff_not_imp_right.mpr (fun hn => frame_step hz
      (hz.2.1.lt_of_ne (fun e => hn (.inl e.symm)))
      (hc.past h hz.1 (fun e => hn (.inr e))))
  · intro z hz
    have h₁ := hw.eqn _ (ht hz) hz.1
    have h₂ := h.eq_closure (Delay.window_Icc ha) hv.smooth hv.eqn
      hz.2 continuous_const (hc.subset hz.1)
    rw [uncurry,h.raw] at h₁
    rw [h.raw] at h₂
    exact h₁.trans h₂.symm
  · intro z hz'
    obtain ⟨hz,hh⟩ := hz'
    rw [hw.jets _ (ht hz) hz.1]
    rcases hh with e|e
    · have hs' : Icc a b ⊆ Iic t := fun _ g => g.2.trans hb
      have hl := left_mem_Icc.mpr hab.le
      rw [uncurry, uncurry, e]
      exact cut_jet hl hc.shop
        ((hw.cls.of_le (by decide)).mono hs') hv.class_one hp
        (Shop.state_mem.mpr ⟨hv.fits _ hl,Wave_pair_mem hv.wave hl⟩) he (hc.subset hz.1)
    · exact congrArg Prod.fst
        ((hc.jets_zero (span_Iic t) hw.cls hw.safe (ht hz) e).trans
        (hc.jets_zero (.Icc hab) hv.smooth (fun _ hx => (hv.fits _ hx).1.2) hz.2 e).symm)

variable [DecidableEq I] [GridAPI] [LabelAPI] [StabilityAPI] [He.RenewalAPI]

theorem Cast.silence (hc : Cast l c P α) (hs : Aural l c)
    (hn : l.NoTrail c 32 α)
    (hw : Thin l c t w u) {B : ℝ}
    (hb : ∀ s ≤ t, Phase.gauge 32 (u.pair s) (B * Real.exp (α * s)))
    {y : V 4} (ht : y 0 ≤ t) (hy : sp y ∈ pitch c) :
    w.j1.uncurry y = 0 := by
  obtain ⟨β,hβ,C,hg⟩ := hc.post.grid (by norm_num) (by norm_num)
    (hc.cold 32 ⟨by norm_num, by norm_num⟩) ((hc.post.zero_iff (by norm_num) (by norm_num)).mpr hn)
  obtain ⟨D,_,hd⟩ := StateAPI.cut_bound I c.st 32
  obtain ⟨J,_,hj⟩ := Raid.phase_est (E := I → ℝ)
  have hp : Tendsto (fun m : ℤ => (m:ℝ)*P) atBot atBot :=
    (tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const hg.period
  let Z := J * (Machine.toll P β C * (Real.exp (β * y 0) * (D*B)))
  have hz : Tendsto (fun m : ℤ => Z * Real.exp ((α-β)*(m*P))) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (hp.const_mul_atBot (sub_pos.mpr hβ))).const_mul Z
  refine norm_le_zero_iff.mp (ge_of_tendsto hz ?_)
  filter_upwards [hp.eventually (eventually_lt_atBot (y 0))] with m hm
  let a := (m:ℝ)*P
  have ha : a ≤ t := hm.le.trans ht
  have hc' := hc.theater
  have hs' : c.Safe a (u.dt a) := by
    intro x hx
    have e := hc'.jets_zero (span_Iic t) hw.cls hw.safe ha
      (subset_closure (hc'.inner a ▸ hx))
    rw [← derivSlice_zero, ← (hw.cls.of_le (show 1 ≤ 2 by decide)).grad ha]
    exact congrArg (fun j => j.1.2 0) e
  have hp0 : (Phase.gauge 20).mem (u.pair a) :=
    Phase.gauge_mem_of_le ⟨_,hb a ha⟩ (by norm_num)
  have hma := hg.aligned.int_mul m
  obtain ⟨v,hv,he⟩ : ∃ v, l.Sol c 20 (Icc a (y 0)) 0 v ∧ v.pair a = c.cutPair (u.pair a) :=
    ⟨_, (hc.service.ready.mono (subset_univ _)).solve hm hma
      (StateAPI.cut_mem hc'.shop le_rfl hp0 (hw.safe a ha) hs')
      Shop.force_valid.zero_mem⟩
  obtain ⟨j,hj'⟩ := exists_int_ge (y 0/P)
  have hq := GridAPI.weigh_exp hg (B := 0) (subset_univ _) hm.le ((div_le_iff₀ hg.period).mp hj')
    hv (he.symm ▸ hd hc'.shop rfl hp0 (hb a ha)) Shop.force_valid.zero_mem hβ (by
      intro t ht
      rw [zero_mul]
      exact ((Phase.gauge_valid (s := (32 : ℝ)) (E := I → ℝ)).zero).2)
  have hr := right_mem_Icc.mpr hm.le
  rw [hc'.compare hc.service hs hma hm ht hw hp0 hv he ⟨hy,hr⟩]
  refine (hj hv.class_one _ hr hq _).trans_eq ?_
  change J * _ = Z * Real.exp ((α-β)*a)
  unfold Z
  rw [mul_sub, Real.exp_sub, sub_mul, Real.exp_sub]
  ring
end

/-! ### Radial clearing

On an actuator-free band whose signed radius is a time function,
propagate zero from the starting radius.
-/

theorem Service.radial [PDE.FinitePropagation] [PanelAPI]
    (h : Service l c r) {T σ a b : ℝ}
    (hP : 0 < P) (hp : l.Periodic P)
    (hs : σ ≠ 0) (ha : 0 ∉ Icc a b)
    (hf : Efflux l.g σ {r | σ * r ∈ Icc a b})
    (hc : ∀ z ∈ radialZone (Iic T) a b σ, ContDiffAt ℝ 2 w.uncurry z)
    (he : ∀ z ∈ radialZone (Iic T) a b σ, (l.raw w).uncurry z = 0)
    (ho : ∀ z ∈ radialZone (Iic T) a b σ, ∀ i < l.delay.count,
      (l.delay.sender i).uncurry z = 0)
    (hz : ∀ z : V 4, z 0 ≤ T → σ * rad (sp z) = a → w.j1.uncurry z = 0) :
    ∀ z ∈ radialZone (Iic T) a b σ, w.j1.uncurry z = 0 := by
  have hd := PanelAPI.depends_radial (isLowerSet_Iic T) hP (periodic_g hp) hs ha
    (fun _ _ => h.gcd.continuousAt.continuousWithinAt) hf
  have e₂ : (0 : Ground (I → ℝ)).j2 = 0 := by simpa using Ground.j2_smul 0 w
  have e₁ : WJ.j1 (uncurry (0 : Ground (I → ℝ))) = 0 := by
    rw [← uncurry_j1]
    exact funext fun _ => congrArg Prod.fst (congrFun (congrFun e₂ _) _)
  intro z hz'
  rw [uncurry_j1]
  refine Eq.trans ?_ (congrFun e₁ z)
  refine lc_unique (v := uncurry 0) (l := l.lc.uncurry) hd (fun _ _ => h.layout.good ..)
    (fun _ _ => h.lcd.continuousAt.continuousWithinAt) (fun _ _ => h.gcd)
    hc (fun _ _ => contDiffAt_const) ?_ ?_ hz'
  · intro y hy
    rw [← uncurry_j2, ← uncurry_j2, e₂,
      h.homogeneous (ho y hy) (he y hy)]
    change 0 = (l.lc.uncurry y).resid 0
    rw [← LC.residL_apply, map_zero]
  · rw [e₁, ← uncurry_j1]
    exact fun _ hy => hz _ hy.1.1 hy.2

/-! ### Central stages and E extension -/

theorem half_rad {x : V 3} (hx : rad x < 1/2) : x ∈ interior cube :=
  mem_interior_iff_mem_nhds.mpr ((continuous_rad.continuousAt.eventually
    (ge_mem_nhds hx)).mono (fun _ hy => mem_cube_of_rad hy))

section
variable [PanelAPI]

theorem theaterI : Theater shopI :=
  staticI.theater (fun _ hx => half_rad (lt_of_le_of_lt hx (by norm_num)))

theorem pitchI : pitch shopI = ki :=
  subset_antisymm staticI.pitch_sub (fun _ hx =>
    ⟨⟨staticI.central hx, staticI.subset hx⟩, notMem_empty _⟩)

theorem theaterR : Theater (shopR 0.120) :=
  staticR.theater (fun _ hx => half_rad (lt_of_le_of_lt hx (by norm_num)))

theorem pitchR {x} : x ∈ pitch (shopR 0.120) ↔ rad x ≤ 0.120 := by
  constructor
  · intro h
    exact (torRad_eq (theaterR.central h)).ge.trans (not_lt.mp (mt mem_outer.mpr h.2))
  · intro h
    have hx : x ∈ ki := h.trans (by norm_num)
    exact ⟨⟨staticR.central hx,staticR.subset hx⟩,
      fun g => (mem_outer.mp g).not_ge ((torRad_le _).trans h)⟩

theorem acceptsR : (shopR 0.120).Accepts outerStencil :=
  ⟨staticR.shop.out, fun _ => PanelAPI.forOuter.2 _ (by constructor <;> norm_num)⟩

def cap : ℝ := 0.183
def Allowed (r : ℝ) := r ∈ Icc 0.182 0.25

omit [PanelAPI] in
lemma allowed_cap : Allowed cap := by constructor <;> norm_num [cap]

theorem static_e (h : Allowed r) : Static (shopE r) (ke r) :=
  staticE h (by constructor <;> norm_num)

theorem theaterE (h : Allowed r) : Theater (shopE r) :=
  (static_e h).theater (fun _ hx => half_rad ((hx.2.trans h.2).trans_lt (by norm_num)))

theorem pitchE (hr : Allowed r) {x} :
    x ∈ pitch (shopE r) ↔ rad x ∈ Icc 0.130 r := by
  have hs := static_e hr
  constructor
  · intro h
    exact ⟨(not_lt.mp (mt mem_ball.mpr h.2)).trans (torRad_le _),
      (hs.pitch_sub h).2⟩
  · intro h
    have hx : x ∈ ke r := ⟨le_trans (by norm_num) h.1,h.2⟩
    exact ⟨⟨hs.central hx,hs.subset hx⟩,
      fun g => (mem_ball.mp g).not_ge (h.1.trans (torRad_eq (hs.central hx)).ge)⟩

variable [PDE.FinitePropagation] [StateAPI] [RunAPI] [GridAPI] [LabelAPI]
  [StabilityAPI] [He.RenewalAPI]

theorem Cast.enlarge [DecidableEq I] (h : Cast l (shopE cap) P α)
    (hs : Aural l (shopE cap))
    (ho : Confined l {z | rad (sp z) < cap})
    (hr : Allowed r) (he : cap ≤ r)
    (hf : Efflux l.g 1 (Icc cap r))
    (hi : l.Fit (shopE r))
    (hn : l.NoTrail (shopE cap) 32 α) :
    l.NoTrail (shopE r) 32 α := by
  intro w hw
  have h' := Service.of_station h.est hi
  have ht := theaterE hr
  obtain ⟨hc,hs',he',B,hb⟩ := (h'.trail_iff ht.toStatic).mp hw
  have incl := fun {x} (hx : x ∈ pitch (shopE cap)) =>
    (pitchE hr).mpr (Icc_subset_Icc_right he ((pitchE allowed_cap).mp hx))
  have core : Thin l (shopE cap) 0 w w :=
    ⟨fun _ hm _ => hc.at hm, fun _ hm hx => he' _ hm _ (incl hx),hc,
      fun _ hm => (hs' _ hm).1.2, fun _ _ _ => rfl⟩
  have zero (z) := h.silence hs hn core hb (y := z)
  have hlo : (0.130 : ℝ) ≤ cap := by norm_num [cap]
  have band (z : V 4) (hz : z ∈ radialZone (Iic 0) cap r 1) :
      sp z ∈ pitch (shopE r) ∧ cap ≤ rad (sp z) := by
    have hk : rad (sp z) ∈ Icc cap r := by simpa using hz.2
    exact ⟨(pitchE hr).mpr ⟨hlo.trans hk.1, hk.2⟩, hk.1⟩
  have clear := h'.radial (zero_lt_one.trans_le h.est.one) h.est.period one_ne_zero
    (a := cap) (b := r) (T := 0) (fun g => (by norm_num [cap] : ¬ cap ≤ 0) g.1)
    (by simpa) (fun _ hz => hc.at hz.1)
    (fun _ hz => he' _ hz.1 _ (band _ hz).1)
    (fun _ hz => ho.off (ht.central (band _ hz).1) (not_lt.mpr (band _ hz).2))
    (fun z hm he => zero z hm ((pitchE allowed_cap).mpr
      (by rw [one_mul] at he; rw [he]; exact right_mem_Icc.mpr hlo)))
  intro t hm
  refine congrArg Prod.fst (ht.end_zero (hc.of_le (by decide)) hs' hm
    (Phase.gauge_mem_of_le ⟨_,hb _ hm⟩ (by norm_num)) (fun x hx => ?_))
  obtain ⟨hl,hr⟩ := (pitchE hr).mp hx
  rw [← uncurry_tx w.j1]
  rcases le_total (rad x) cap with e|e
  · exact zero _ hm ((pitchE allowed_cap).mpr (by rw [sp_tx]; exact ⟨hl,e⟩))
  · exact clear _ ⟨hm,by rw [sp_tx, one_mul]; exact ⟨e,hr⟩⟩

end

/-! ### Ancient uniqueness for the reversed chamber -/

open Raid

/-- Candidate on the reversed chamber. -/
structure Return (l : Machine I) (w : Ground (I → ℝ)) (T : ℝ) : Prop where
  cd : ∀ z : V 4, z 0 ≤ T → sp z ∈ ki → ContDiffAt ℝ 100 w.uncurry z
  bound : ∃ B, ∀ z : V 4, z 0 ≤ T → sp z ∈ ki → jnorm 100 w.uncurry z ≤ B
  zero : ∀ z : V 4, z 0 ≤ T → rad (sp z) ∈ Icc 0.128 0.133 → w.uncurry z = 0
  eqn : ∀ z : V 4, z 0 ≤ T → sp z ∈ ki → (l.raw w).uncurry z = 0

variable {T t : ℝ}

/-- After clearing the outer band, we can simply copy the field to
the torus and get an extension with bounded phase norms. -/
theorem Return.thin [RegAPI] [PanelAPI] (h : Return l w T)
    (ht : t < T) (ht' : t ≤ 0)
    (hz : ∀ z : V 4, z 0 < T → rad (sp z) ∈ Icc 0.120 0.133 → w.uncurry z = 0) :
    ∃ u, Thin l (shopR 0.120) t w u ∧
      ∃ A : ℝ, ∀ s ≤ t, Phase.gauge 32 (u.pair s) (A * Real.exp (-2*s)) := by
  obtain ⟨B,hB⟩ := h.bound
  let u : Ground (I → ℝ) :=
    fun s => (ball 0.125).indicator (copiesOf w s)
  have hp : u.Per univ := copies_per (by norm_num)
  have e (z : V 4) (hz : rad (sp z) < 0.125) :
      u.uncurry =ᶠ[𝓝 z] w.uncurry := by
    filter_upwards [((continuous_rad.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds hz))] with y hy
    rw [uncurry]; dsimp [u]
    rw [indicator_of_mem (mem_ball.mpr ((torRad_le _).trans_lt hy)),
      copiesOf, center_self ((show rad (sp y) < 0.125 from hy).trans (by norm_num))]
    rfl
  have ho (z : V 4) (ht : z 0 < T) (hn : 0.120 < torRad (sp z)) : u.uncurry z = 0 := by
    by_cases hb : sp z ∈ ball 0.125
    · obtain ⟨k,hk,e'⟩ := torRad_cube (sp z)
      let y := tx (z 0) (sp z + grid k)
      have g : rad (sp y) ∈ Ioo 0.120 0.125 := by
        rw [sp_tx, ← e']
        exact ⟨hn,mem_ball.mp hb⟩
      rw [uncurry, ← hp _ trivial (sp z) k, ← uncurry_tx u,
        (e y g.2).eq_of_nhds]
      exact hz y ht ⟨g.1.le, g.2.le.trans (by norm_num)⟩
    · exact indicator_of_notMem hb _
  have claim (z : V 4) (ht : z 0 < T) :
      ContDiffAt ℝ 100 u.uncurry z ∧ jnorm 100 u.uncurry z ≤ max B 0 := by
    rcases lt_or_ge (torRad (sp z)) 0.125 with hz|hz
    · obtain ⟨k,hk,e'⟩ := torRad_cube (sp z)
      let a := tx (0 : ℝ) (grid k)
      have g : rad (sp (z+a)) < 0.125 := by rwa [sp_add,sp_tx, ← e']
      have he : u.uncurry =ᶠ[𝓝 z] fun y => w.uncurry (y+a) := by
        filter_upwards [(continuousAt_id.add continuousAt_const).eventually
          (e _ g)] with y hy
        change u.uncurry (y+a) = w.uncurry (y+a) at hy
        rw [← hy]
        simpa [uncurry,a,sp_add] using (hp (y 0) trivial (sp y) k).symm
      have hx : sp (z+a) ∈ ki := g.le.trans (by norm_num)
      have hm : (z+a) 0 ≤ T := by simpa [a] using ht.le
      rw [jnorm_congr he, jnorm_add_right]
      exact ⟨((h.cd (z+a) hm hx).comp z (f := fun y => y+a) (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq he,
        (hB _ hm hx).trans (le_max_left ..)⟩
    · have he : u.uncurry =ᶠ[𝓝 z] 0 := by
        filter_upwards [((continuous_torRad.comp continuous_sp).continuousAt.eventually
          (lt_mem_nhds (lt_of_lt_of_le (by norm_num : (0.120 : ℝ) < 0.125) hz))),
          (continuous_apply _).continuousAt.eventually (gt_mem_nhds ht)] with y hy hy'
        exact ho y hy' hy
      rw [jnorm_congr he]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq he, by simp [jnorm_le_iff]⟩
  have hc : u.Class 100 (Iic t) :=
    fun _ hm _ => (claim _ (lt_of_le_of_lt hm ht)).1
  have hs : pitch (shopR 0.120) ⊆ ki :=
    fun _ hx => (pitchR.mp hx).trans (by norm_num)
  refine ⟨u, ⟨fun _ hm hx => (h.cd _ (hm.trans ht.le) (hs hx)).of_le (by decide),
    fun _ hm hx => h.eqn _ (hm.trans ht.le) (hs hx), hc.of_le (by decide),?_,?_⟩, ?_⟩
  · intro s hm x hx
    rw [← uncurry_tx u]
    exact ho _ (hm.trans_lt ht) (by simpa using mem_outer.mp hx)
  · intro y hm hx
    rw [uncurry_j1,uncurry_j1]
    exact j1_congr (e y ((pitchR.mp hx).trans_lt (by norm_num))).symm
  · have hi := (Iso_jnorm_iff (span_Iic _) hc).mpr
      ⟨le_max_right .., fun _ hm => (claim _ (lt_of_le_of_lt hm ht)).2⟩
    obtain ⟨D,hD,hg⟩ := Iso_tri (E := I → ℝ) 32
    have ht := hg (Iso_of_le hi (by decide)) (fun _ _ => hp _ trivial)
    push_cast at ht
    have hv := Tri_dt ht (hc.of_le (by decide)) (span_Iic t)
    refine ⟨D * max B 0, fun s hm => Phase.gauge_valid.mono
      ⟨WS_apply (Tri_ws_zero ht) hm, WS_apply (Tri_ws_zero hv) hm⟩ ?_⟩
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (hm.trans ht')))

theorem Cast.reverse [DecidableEq I] [PDE.FinitePropagation] [StateAPI] [RunAPI]
    [GridAPI] [LabelAPI] [StabilityAPI] [He.RenewalAPI] [PanelAPI] [RegAPI]
    (h : Cast l (shopR 0.120) P (-2))
    (hs : Aural l (shopR 0.120)) (ho : Confined l {z | rad (sp z) < 0.120})
    (hf : Efflux l.g (-1) (Icc 0.120 0.133))
    (hn : l.NoTrail (shopR 0.120) 32 (-2))
    (hw : Return l w T) :
    ∃ t ≤ T, ∀ z : V 4, z 0 ≤ t → sp z ∈ ki → w.uncurry z = 0 := by
  have band : ∀ z : V 4, z 0 < T → rad (sp z) ∈ Icc 0.120 0.133 → w.uncurry z = 0 := by
    intro z ht hx
    rcases le_total 0.130 (rad (sp z)) with h₀|h₀
    · exact hw.zero _ ht.le ⟨le_trans (by norm_num) h₀,hx.2⟩
    have num {a : ℝ} (ha : -1 * a ∈ Icc (-0.130) (-0.120)) :
        a ∈ Icc 0.120 0.133 := by constructor <;> linarith only [ha.1, ha.2]
    refine congrArg Prod.fst (h.service.radial
      (a := -0.130) (b := -0.120) (T := z 0)
      (zero_lt_one.trans_le h.est.one) h.est.period (neg_ne_zero.mpr one_ne_zero)
      (by norm_num [mem_Icc])
      ⟨fun y hy => hf.sliced y (num hy),fun y hy => hf.temporal y (num hy)⟩
      (fun y hy => (hw.cd y (le_trans hy.1 ht.le) (num hy.2).2).of_le (by decide))
      (fun y hy => hw.eqn y (le_trans hy.1 ht.le) (num hy.2).2)
      (fun _ hy => ho.off (ki_cube (num hy.2).2) (not_lt.mpr (num hy.2).1))
      ?_ z ⟨mem_Iic.mpr le_rfl,by constructor <;> linarith only [hx.1,h₀]⟩)
    intro y hy he
    have hz : w.uncurry =ᶠ[𝓝 y] 0 := by
      filter_upwards [((continuous_rad.comp continuous_sp).continuousAt.eventually
          (Icc_mem_nhds (by linarith only [he] : 0.128 < rad (sp y))
            (by linarith only [he] : rad (sp y) < 0.133))),
        ((continuous_apply _).continuousAt.eventually (ge_mem_nhds (hy.trans_lt ht)))]
        with _ hy hy' using hw.zero _ hy' hy
    rw [uncurry_j1,j1_congr hz]
    exact Prod.ext rfl (funext fun _ => pd_zero)
  obtain ⟨t,ht⟩ := exists_lt (min T 0)
  obtain ⟨ht,ht'⟩ := lt_min_iff.mp ht
  obtain ⟨_, hu, _, hb⟩ := hw.thin ht ht'.le band
  refine ⟨t, ht.le, fun z hm hx => ?_⟩
  rcases le_total (rad (sp z)) 0.120 with hz|hz
  · exact congrArg Prod.fst (h.silence hs hn hu hb hm (pitchR.mpr hz))
  · exact band z (hm.trans_lt ht) ⟨hz,hx⟩

end

/-!
## Criterion for feedback preparation

The geometry for preparation is an aperture: a suitable actuation
region, plus exit or rise (or alternatively the pin-crossing
condition with empty actuation region). Given sufficiently many
allowed sensor and sender tests in the aperture, we find a finite
feedback so the machine *after* feedback can have no long-lived
waves of the targeted growth.

We include here the cases without new actuation (for crossing) and
with old channels (for expanding chambers). We only need the new
actuation to match to within the central stage.
-/

open MeasureTheory Feedback

/-- Aperture for feedback preparation. `Exit` applies when there
is no inflow. -/
structure Aperture (g : V 4 → Mat 4 4) (c : Shop) (P : ℝ) (Ω : Set (V 4)) : Prop where
  isOpen : IsOpen Ω
  period (y) : y + tx P 0 ∈ Ω ↔ y ∈ Ω
  null : volume (frontier Ω) = 0
  sub : Ω ⊆ tube (pitch c)
  geometry :
    c.inner 0 = ∅ ∧ Exit g (pitch c) Ω ∨
      Rise g (pitch c) Ω ∨
      Ω = ∅ ∧ Pinch g (pitch c) P

variable {f g : V 4 → Mat 4 4} {c : Shop} {P α : ℝ} {Ω : Set (V 4)}

/-- Only the conformal metric matters. -/
theorem Aperture.congr (h : Aperture g c P Ω)
    (hs : ∀ y ∈ tube (pitch c), ∃ r : ℝ, 0 < r ∧ f y = r • g y) :
    Aperture f c P Ω := by
  refine ⟨h.isOpen,h.period,h.null,h.sub,?_⟩
  have ew {y z} (he : Reach f (pitch c) y z) : Reach g (pitch c) y z :=
    Reach.widen he (fun x hx v hv => by
      obtain ⟨r,hr,he⟩ := hs x hx
      rwa [he,Cone.ofSlice_smul hr,Cone.scale_causal _ hr] at hv)
  rcases h.geometry with ⟨hi,h⟩ | h | ⟨he,h⟩
  · exact .inl ⟨hi,fun L hc hs => (h L hc hs).imp fun _ h y hy z e => h y hy z (ew e)⟩
  · exact .inr (.inl fun z hz => (h z hz).imp fun _ h y e => h y (ew e))
  · exact .inr (.inr ⟨he,fun m hc hs' hp hn => h m hc hs' hp (fun y hy v hv hne => by
      obtain ⟨r,hr,he⟩ := hs y hy
      have h := hn y hy v hv hne
      rwa [he,Cone.ofSlice_smul hr,Cone.scale_time] at h)⟩)

variable {I : Type} [Fintype I] {l : Machine I}

structure Role [DecidableEq I] (l : Machine I) (c : Shop) (P α : ℝ)
    (Ω : Set (V 4)) : Prop extends Cast l c P α where
  aperture : Aperture l.g c P Ω
  span : l.delay.span = P
  confined : Confined l Ω
  aural : Aural l c

/-! ### Local suppression -/

variable {R : Set (Ground (Jet1 (I → ℝ)))} {S : Set (Ground (I → ℝ))}

/-- Local version of `Suppress`. -/
def Sound (l : Machine I) (c : Shop) (α : ℝ) (d : Delay I) : Prop :=
  ∀ w : Ground (I → ℝ),
    w.Class 2 (Iic 0) → c.FitsOn (Iic 0) w →
    (∀ t ≤ 0, ∀ x ∈ pitch c, l.raw w t x + d.act w t x = 0) →
    (∃ B, ∀ t ≤ 0, Phase.gauge 32 (w.pair t) (B * Real.exp (α * t))) →
    ∀ t ≤ 0, w t = 0

structure Scorecard (l : Machine I) (c : Shop) (P α : ℝ)
    (Ω : Set (V 4))
    (R : Set (Ground (Jet1 (I → ℝ)))) (S : Set (Ground (I → ℝ)))
    (d : Delay I) : Prop where
  span : d.span = P
  rows : ∀ i < d.count, d.sensor i ∈ R ∧ d.sender i ∈ S
  quiet : Ω = ∅ → d.count = 0
  sound : Sound l c α d

variable {d : Delay I} {w : Ground (I → ℝ)}

theorem sound_of_suppress {r} (h : Suppress l c α d)
    (hc : Theater c) (hl : Service l c r)
    (hp : ∀ i < d.count, (d.sender i).Per univ)
    (hs : ∀ i < d.count, footprint (d.sender i) ⊆ tube (pitch c)) :
    Sound l c α d := by
  intro w hw hf he hb
  refine h w hw hf (fun t ht x hx => ?_) hb
  obtain ⟨_,hb⟩ := hb
  obtain ⟨k,hk⟩ := exists_grid_cube x
  have hpw : w.Per (Iic 0) := fun _ ht => TorBall.per (hb _ ht).1
  have eq : d.act w t (x + grid k) = d.act w t x := by
    unfold Delay.act push
    exact Finset.sum_congr rfl fun i hi =>
      congrArg (_ • ·) (hp _ (Finset.mem_range.mp hi) t trivial x k)
  rw [← eq, ← hl.raw_per (span_Iic _) hw hpw t ht x k]
  by_cases hi : x + grid k ∈ c.inner t
  · rw [hl.raw_safe hc.toStatic (span_Iic _) hw hf ht _ hi, zero_add]
    rw [hc.inner] at hi
    unfold Delay.act push
    refine Finset.sum_eq_zero (fun i hi' => ?_)
    have e : d.sender i t (x + grid k) = 0 := by
      by_contra ne
      exact (hs i (Finset.mem_range.mp hi') (tx_mem_footprint hk ne)).2 (by simpa)
    rw [e,smul_zero]
  · rw [hc.inner] at hi
    exact he _ ht _ ⟨⟨hk, subset_closure ((hc.shop.out.torOpen.shift ..).mpr hx)⟩, hi⟩

def hushed (P : ℝ) : Delay I where
  span := P
  count := 0
  sensor := 0
  sender := 0

theorem act_nil (h : d.count = 0) (w) : d.act w = 0 := by
  unfold Delay.act push
  simp [h]
  rfl

theorem sound_of_stable [RunAPI] {r} (hc : Theater c) (hl : Service l c r)
    (h : l.NoTrail c 32 α) :
    Scorecard l c P α Ω R S (hushed P) := by
  refine ⟨rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ => rfl,
    fun w hw hf he hb => ?_⟩
  rw [act_nil rfl] at he
  simp only [Pi.zero_apply, add_zero] at he
  exact fun _ ht => h ((hl.trail_iff hc.toStatic).mpr ⟨hw,hf,he,hb⟩) ht

/-- If the new equation has the right difference on stage then it
inherits stability. -/
theorem Sound.stable [RunAPI] (h : Sound l c α d)
    {m : Machine I} {r} (hc : Theater c) (hm : Service m c r)
    (he : ∀ w t, ∀ x ∈ pitch c, m.raw w t x = l.raw w t x + d.act w t x) :
    m.NoTrail c 32 α := by
  intro w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (hm.trail_iff hc.toStatic).mp hw
  exact fun t ht => h w h₁ h₂ (fun t ht x hx => (he w t x hx).symm.trans (h₃ t ht x hx)) h₄ t ht

/-! ### Machine inputs -/

variable [RegAPI]

private theorem tri {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {u : Ground E} {r} (h : (Cake r).mem u) (T : Set ℝ) :
    (Tri (32-2) 22 T).mem u :=
  let ⟨_,g⟩ := Cake_mem_iso h
  let ⟨_,_,ht⟩ := Iso_tri (E := E) 30
  ⟨_, Tri_of_le (ht (Iso_mono (Iso_of_le g (by decide)) (subset_univ T))
      (fun _ _ => Cake_mem_per h _ trivial)) (by norm_num) (by decide)⟩

variable [DecidableEq I] [ThermAPI] [LabelAPI]

theorem Cast.boot (h : Cast l c P α) (hw : l.Sol c 32 (Icc 0 P) 0 w) :
    w.Class 23 (Ioo 0 P) := by
  obtain ⟨_,ht⟩ := ThermAPI.boot (j := 22) (.Icc (zero_lt_one.trans_le h.est.one))
    (Delay.window_Icc Machine.aligned_zero) (by norm_num) (by norm_num)
    (h.service.ready.mono (subset_univ _)) h.est.layout.choice h.est.layout.k hw
    (tri h.est.lc _) (fun i hi => tri (h.est.sender i hi) _) Tri_valid.zero_mem
  obtain ⟨_,_,hg⟩ := Tri_iso (E := I → ℝ) 24
  exact Iso_class (Iso_mono (hg (Tri_of_le ht (by norm_num) le_rfl))
    Ioo_subset_Icc_self) isOpen_Ioo

variable [He.RenewalAPI]

theorem Role.board (h : Role l c P α Ω) : Board l c P α Ω where
  post := h.post.basic
  accepts := h.accepts
  cold := h.colder
  profile := h.service.lc_cloak.profile.of_le (by norm_num)
  span := h.span
  inner := h.theater.inner
  boot _ := h.boot
  isOpen := h.aperture.isOpen
  sub := h.aperture.sub
  null := h.aperture.null

variable [FeedbackAPI]

private theorem Role.use (h : Role l c P α Ω)
    (hr : Listen P Ω R) (hs : Play P Ω S)
    (hg : Dump l c P Ω ∨ Clear l c P Ω) :
    ∃ d, Scorecard l c P α Ω R S d := by
  obtain ⟨d,hd,hb,_,hu⟩ := FeedbackAPI.tune h.board hg hr hs
  have ha := sound_of_suppress hu h.theater h.service
    (fun i hi _ _ => (hs.profile _ (hb i hi).2).per _)
    (fun i hi => (hs.support _ (hb i hi).2).trans h.aperture.sub)
  by_cases he : Ω = ∅
  · refine ⟨hushed P,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ => rfl,
      fun w hw hf heq => ha w hw hf (fun t ht x hx => ?_)⟩
    rw [act_nil rfl] at heq
    have nil : d.act w t x = 0 := by
      unfold Delay.act push
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have n : d.sender i t x = 0 := by
        by_contra ne
        have h' := hs.support _ (hb i (Finset.mem_range.mp hi)).2
          (tx_mem_footprint (h.theater.central hx) ne)
        rw [he] at h'
        exact h'
      rw [n,smul_zero]
    rw [nil]; exact heq t ht x hx
  · exact ⟨d,hd,hb,fun e => (he e).elim,ha⟩

variable [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]

theorem Role.stage (h : Role l c P α Ω)
    (hi : c.inner 0 = ∅ → l.delay.count = 0)
    (hr : Listen P Ω R) (hs : Play P Ω S) :
    ∃ d, Scorecard l c P α Ω R S d := by
  have hp := h.post.stationary.pos
  rcases h.aperture.geometry with ⟨he,hg⟩ | hg | ⟨he,hg⟩
  · have h0 := hi he
    have hz : Confined l ∅ := fun i hi => (by omega)
    exact h.use hr hs (.inl ⟨he,h0,hg.dump h.theater h.service hz hp⟩)
  · exact h.use hr hs (.inr (fun _ => hg.evanescent h.theater h.service h.confined hp
      (by simpa using h.post.stationary.aligned 1)))
  · exact ⟨_, sound_of_stable h.theater h.service (h.crossing hg (he ▸ h.confined))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PB
