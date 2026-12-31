module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierYoung
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet

/-!
# Moser estimates: proofs

Lift known Fourier estimates to boxes; for composition, induct on regularity by
differentiating once.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Ultra SmoothBranching.Micro
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

section
open scoped SmoothBranching.FilterAll

local notation:max "H[" s "]" => torGauge (sob s)
local notation:max "H[" s ";" b "]" => Gauge.box (torGauge (sob s)) b

variable {n : ℕ}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Lifting derivative estimates -/

private theorem coeff_cd {b : Box} {e : Face} {f : Cu (V n → E)} (he : e.In b.axes)
    (hf : b.At (ContDiff ℝ 1 f)) :
    ContDiff ℝ 1 (b.coeff e.axes (e.pull f)) :=
  he.coeff_closure _ (fun _ _ => ContDiff.sub) (fun a _ h => h.const_smul a) hf

private theorem pd_coeff {b : Box} {e : Face} {f : Cu (V n → E)} (he : e.In b.axes)
    (hf : b.At (ContDiff ℝ 1 f)) (i : Fin n) :
    pd i (b.coeff e.axes (e.pull f)) = b.coeff e.axes (e.pull (pd i f)) := by
  let graph (z : (V n → E) × (V n → E)) := ContDiff ℝ 1 z.1 ∧ pd i z.1 = z.2
  have h : graph (b.coeff e.axes (e.pull (f, pd i f))) := by
    refine he.coeff_closure graph ?_ ?_ (fun _ hx => ⟨hf hx, rfl⟩)
    · rintro ⟨u, _⟩ ⟨v, _⟩
      dsimp only [graph]
      rintro ⟨hu, rfl⟩ ⟨hv, rfl⟩
      exact ⟨hu.sub hv, funext fun x =>
        pd_sub (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)⟩
    · rintro a ⟨u, _⟩
      dsimp only [graph]
      rintro ⟨hu, rfl⟩
      exact ⟨hu.const_smul a, funext fun x => pd_const_smul a⟩
  change graph (b.coeff e.axes (e.pull f, e.pull (pd i f))) at h
  rw [Box.coeff, cdif_prodMk] at h
  exact h.2

attribute [local irreducible] Gauge.box

variable {r s t u : ℝ} {B : Budget} {R : Hy ℝ → Hy ℝ → Prop}
  {b : Hy Box} {f : HC (V n → E)} {g : HC (V n → F)}
  {A D a d C : Hy ℝ}

private theorem pd_down [GRel R B] (hf : GBound R H[s;b] f A)
    (hc : Ev (b.At (ContDiff ℝ 1 f))) (i : Fin n) : GBound R H[s-1;b] (pd i f) A :=
  (torGauge_evValid _).box_iff.mpr fun _ he =>
    ((hf.face_coeff he).tor_pd_down (filter_all _ => coeff_cd ¡he ¡hc) i).congr
      (filter_all _ => pd_coeff ¡he ¡hc i)

private theorem pd_up [GRel R B] (hf : GBound R H[s-1;b] f A)
    (hc : Ev (b.At (ContDiff ℝ 1 f))) (hp : ∀ i, GBound R H[s-1;b] (pd i f) A) :
    GBound R H[s;b] f A := by
  rw [← sub_add_cancel s 1]
  exact (torGauge_evValid _).box_iff.mpr fun _ he =>
    (hf.face_coeff he).tor_pd_up (filter_all _ => coeff_cd ¡he ¡hc) fun i =>
      ((hp i).face_coeff he).congr (filter_all _ => (pd_coeff ¡he ¡hc i).symm)

/-! ## Lifting bilinear estimates -/

private def pointwise (L : E →L[ℝ] F →L[ℝ] G)
    (f : V n → E) (g : V n → F) (x : V n) := L (f x) (g x)

private theorem biadd (L : E →L[ℝ] F →L[ℝ] G) : Biadditive (pointwise (n := n) L) where
  left f f' g := by
    funext x
    simp only [pointwise, Pi.add_apply, map_add, add_apply]
  right f _ _ := funext fun x => (L (f x)).map_add _ _

private theorem bihom (L : E →L[ℝ] F →L[ℝ] G) (a c : ℝ) (f : V n → E) (g : V n → F) :
    pointwise L (a • f) (c • g) = (a*c) • pointwise L f g := by
  funext x
  simp only [pointwise, Pi.smul_apply, map_smul, smul_apply, mul_smul]
  exact smul_comm _ _ _

private theorem rel_const_mul [GRel R B] (c : ℝ) (h : R a A) : R (c * a) A := by
  simpa only [one_mul] using GRel.mul_right (B.of_bound (.const c)) h

variable [FiniteDimensional ℝ E]

private theorem bilin [GRel R B] (hf : GBound R H[s;b] f A)
    (hg : g ≲g[B, H[t;b]] D) (L : E →L[ℝ] F →L[ℝ] G)
    (h : SobProd n s t u) (hd : B.PowClosed b.dim) :
    GBound R H[u;b] (pointwise L f g) (A * D) := by
  apply (torGauge_evValid _).box_bilinear_coeff hd
    (.of_forall (biadd L)) (.of_forall (bihom L))
  intro _ _ hi hj _ _ _ hk hl
  obtain ⟨_, hu, hu'⟩ := (hf.box_shift (torGauge_evValid _) hk).coeff hi
  obtain ⟨_, hv, hv'⟩ := (hg.box_shift (torGauge_evValid _) hl).coeff hj
  obtain ⟨c, -, H⟩ := h.tor_bilin L
  exact ⟨_, filter_all _ => H ¡hu ¡hv, rel_const_mul c (GRel.mul_left hu' hv')⟩

private theorem tame [GRel R B]
    (hf : GBound R H[r;b] f a) (hf' : GBound R H[s;b] f A)
    (hg : g ≲g[B, H[r;b]] d) (hg' : g ≲g[B, H[s;b]] D)
    (L : E →L[ℝ] F →L[ℝ] G)
    (hr : (n : ℝ) / 2 < r) (hs : r ≤ s) (hd : B.PowClosed b.dim)
    (h : A * d ≲[B] C) (h' : a * D ≲[B] C) :
    GBound R H[s;b] (pointwise L f g) C := by
  apply (torGauge_evValid _).box_bilinear_coeff hd
    (.of_forall (biadd L)) (.of_forall (bihom L))
  intro _ _ hi hj _ _ _ hk hl
  obtain ⟨_, hu, hu'⟩ := (hf.box_shift (torGauge_evValid _) hk).coeff hi
  obtain ⟨_, hU, hU'⟩ := (hf'.box_shift (torGauge_evValid _) hk).coeff hi
  obtain ⟨_, hv, hv'⟩ := (hg.box_shift (torGauge_evValid _) hl).coeff hj
  obtain ⟨_, hV, hV'⟩ := (hg'.box_shift (torGauge_evValid _) hl).coeff hj
  obtain ⟨c, -, H⟩ := SobProd.tor_bilin_tame hr hs L
  exact ⟨_, filter_all _ => H ¡hu ¡hU ¡hv ¡hV,
    rel_const_mul c (GRel.add (GRel.post (GRel.mul_left hU' hv') h)
      (GRel.post (GRel.mul_left hu' hV') h'))⟩

attribute [local irreducible] Ultra.GBound

public theorem torBox_provider : TorBoxAPI where
  tor_jetAt hf hs := hf.tor_jet hs
  tor_of_jetAt := GBound.tor_of_jet
  box_tor_pd := pd_down
  box_tor_of_pd := pd_up
  box_tor_bilin := bilin
  box_tor_bilin_tame := tame

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.torBox_provider

/-! ## Composition -/

variable [TorBoxAPI] {Φ : Hy (V n × E → F)} {m k : ℕ}

private theorem along (hf : f ≲g[B, H[r;b]] 1) (hr : (n : ℝ) / 2 < r)
    (hg : TorGrowth B m Φ) :
    Ev (b.At (∀ x, ContDiffAt ℝ m Φ (x, f x))) := by
  simp only [Box.At, onCube_iff, ev_forall, ev_imp]
  exact fun _ ht => ev_forall.mpr fun x => (hg.jet x _ ((hf.vertex ht).tor_eval hr x)).cd

private theorem tangent (hf : f ≲g[B, H[s;b]] A)
    (hc : Ev (b.At (ContDiff ℝ 1 f))) (hA : 1 ≲[B] A) (i : Fin n) :
    (fun x => ((Pi.single i 1 : V n), pd i f x)) ≲g[B, H[s-1;b]] A :=
  (GBound.const_box (GBound.tor_const n _ ((B.of_bound (.const _)).trans hA))
    (torGauge_evValid _) b).box_tor_prod (hf.box_tor_pd hc i)

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
private theorem chain (hc : Ev (b.At (ContDiff ℝ 1 f)))
    (hd : Ev (b.At (∀ x, ContDiffAt ℝ 1 Φ (x, f x))))
    (h : (fun x => Φ (x, f x)) ≲g[B, H[s-1;b]] A)
    (h' : ∀ i, (fun x => fderiv ℝ Φ (x, f x) (Pi.single i 1, pd i f x)) ≲g[B, H[s-1;b]] A) :
    (fun x => Φ (x, f x)) ≲g[B, H[s;b]] A := by
  refine h.box_tor_of_pd ?_ fun i => (h' i).box_congr ?_
  · filter_upwards [hc, hd] with _ hc hd _ ht
    exact contDiff_iff_contDiffAt.mpr fun x =>
      (hd ht x).comp x (contDiffAt_id.prodMk (hc ht).contDiffAt)
  · filter_upwards [hc, hd] with _ hc hd _ ht
    funext x
    have hf := (hc ht).differentiable one_ne_zero x
    have he := pd_comp (i := i) (f := fun y => (id y, f y))
      ((hd ht x).differentiableAt one_ne_zero) (differentiableAt_id.prodMk hf)
    rw [pd_prodMk differentiableAt_id hf, pd_id] at he
    exact he.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [TorBoxAPI] in
private theorem pointwise_cube (hd : Ev (b.dim ≤ m))
    {x : HC E} (hx : x ≲g[B, Gauge.ofNorm.box b] 1)
    {φ : Hy (E → F)} (h : ∀ v : Hy E, ‖v‖ ≲[B] 1 → JetAt B m 1 φ v) :
    φ x ≲g[B, Gauge.ofNorm.box b] 1 := by
  have hp := (Budget.PowClosed.const (b := B) m).of_le hd
  have hx := (gbound_box_ofNorm_iff hp).mp hx
  apply (gbound_box_ofNorm_iff hp).mpr
  refine cube_of_jet_on (s := Metric.closedBall 0 (b.N x))
    (.of_forall (by intro _; exact convex_closedBall ..)) (fun v hv => h v ?_)
    (.const m) hd ?_ ?_
  · refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hx
    filter_upwards [hv] with _ hv using mem_closedBall_zero_iff.mp hv
  · refine .of_forall ?_
    intro _ _ hs
    exact mem_closedBall_zero_iff.mpr (b.vertex_le hs x)
  · exact (Budget.Bound.of_le (.of_forall (b.osc_nonneg _))
      (.of_forall (b.osc_le_N _))).trans hx

private theorem order_zero (hf : f ≲g[B, H[r;b]] 1) (hr : (n : ℝ) / 2 < r)
    (hd : Ev (b.dim ≤ m)) (hg : TorGrowth B m Φ) :
    (fun x => Φ (x, f x)) ≲g[B, H[0;b]] 1 := by
  refine GBound.box_tor_of_eval ?_ ?_ fun x =>
    pointwise_cube hd (hf.box_tor_eval hr x) (hg.vertical x)
  · have hp : Ev (b.At (TPer f)) := by
      simp only [Box.At, onCube_iff, ev_forall, ev_imp]
      exact fun _ ht => (hf.vertex ht).tor_per
    filter_upwards [hp, hg.per] with _ hp hg _ ht x l
    change Φ (x + grid l, f (x + grid l)) = _
    rw [hp ht x l]
    exact hg (f x) x l
  · have hc := hf.box_tor_cd (k := 0) (by simpa using hr)
    filter_upwards [hc, along hf hr hg] with _ hc hd _ ht
    exact continuous_iff_continuousAt.mpr fun x =>
      (hd ht x).continuousAt.comp (f := fun y => (y, f y))
        (continuousAt_id.prodMk (hc ht).continuous.continuousAt)

private theorem all_orders (hf : f ≲g[B, H[r;b]] 1) (hr : 1 + (n : ℝ) / 2 < r)
    (hd : Ev (b.dim ≤ m)) (hs : s ≤ (k : ℝ)) (hf' : f ≲g[B, H[s;b]] A)
    (hA : 1 ≲[B] A) (hg : TorGrowth B (m + k) Φ) :
    (fun x => Φ (x, f x)) ≲g[B, H[s;b]] A := by
  have hr0 : (n : ℝ) / 2 < r := (lt_add_of_pos_left _ zero_lt_one).trans hr
  induction k generalizing F s A with
  | zero =>
    rw [Nat.cast_zero] at hs
    exact ((order_zero hf hr0 hd hg).box_tor_of_le hs).trans hA
  | succ k ih =>
    have hc : Ev (b.At (ContDiff ℝ 1 f)) := by
      simpa only [Nat.cast_one] using hf.box_tor_cd (k := 1) (by simpa using hr)
    have hs' : s - 1 ≤ k := sub_le_iff_le_add.mpr (by simpa using hs)
    have hlo := hf'.box_tor_of_le (sub_le_self _ zero_le_one)
    refine chain hc ?_ (ih hs' hlo hA (hg.of_le (Nat.le_succ _))) fun i => ?_
    · simpa only [Nat.cast_one] using
        along hf hr0 (hg.of_le (Nat.succ_pos (m+k)))
    · have hp := (Budget.PowClosed.const (b := B) m).of_le hd
      have hr1 : (n : ℝ) / 2 < r - 1 := lt_sub_iff_add_lt'.mpr hr
      have hr' := sub_le_self r zero_le_one
      have hg' : TorGrowth B (m+k) (fderiv ℝ Φ) := hg.fderiv
      have ht := tangent hf hc (.refl _) i
      let L := ContinuousLinearMap.id ℝ ((V n × E) →L[ℝ] F)
      rcases le_total s r with h | h
      · -- Use DG through order min(k, r-1), costing 1.
        have hk := min_le_left (k : ℝ) (r-1)
        have hk' := min_le_right (k : ℝ) (r-1)
        have hr2 : 0 ≤ r - 1 := (by positivity : 0 ≤ (n : ℝ)/2).trans hr1.le
        have hdg := ih hk (hf.box_tor_of_le (hk'.trans hr')) (.refl _) hg'
        have hout := hdg.box_tor_bilin ht L
          (.self_left hr1 ((neg_nonpos.mpr hr2).trans (le_min (Nat.cast_nonneg k) hr2)) hk') hp
        exact (hout.box_tor_of_le (le_min hs' (sub_le_sub_right h _))).trans
          (by simpa only [mul_one] using hA)
      · -- Both factors through order s-1 at cost A, r-1 at cost 1.
        have hl : r - 1 ≤ s - 1 := sub_le_sub_right h _
        have hdg := ih (hl.trans hs') (hf.box_tor_of_le hr') (.refl _) hg'
        exact hdg.box_tor_bilin_tame (ih hs' hlo hA hg') ht (tangent hf' hc hA i)
          L hr1 hl hp (by simp only [mul_one]; exact .refl _) (by simp only [one_mul]; exact .refl _)

public theorem moser_provider : MoserAPI where
  box_tor_comp hf hf' hr _ hA hd hg :=
    all_orders hf hr hd (Nat.le_ceil _) hf' hA (hg.of_le (add_comm ..).le)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.moser_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
