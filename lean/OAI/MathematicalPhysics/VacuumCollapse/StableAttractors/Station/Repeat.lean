module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelJunction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Moll

/-!
# Symmetries of the kernel

For [V] I: simultaneous period translation of K; inverse monodromy
law for B; both K and B insensitive to radial extension of the port
directions; invariance under monodromy of both dark spaces. (The
corresponding rules for C are already in `Speaker`.)

For the echoes the point is the translation rule `pair_echo`:
the symmetry holds not just at the distribution level but locally,
*exactly* for all sufficiently late mollifications. Indeed, the
cutoff exhaustions in the choice of mollifications eventually have
no effect there. The rule carries to integration along rays by
compactness and choice-independence of the truncation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Repeat

set_option autoImplicit false

noncomputable section

open scoped Accelerate FastAdditive

open Kernel ER Weak Door Veil Junction MeasureTheory Set Filter Topology

variable {c : Source.Config} {s : Station c} {R : ℝ}
variable {p q : Port} {T : ℝ}

/-! ## Echo law -/

lemma kernel_shape {x : Pt} (hx : x ∈ s.clear) :
    ∀ᶠ z : Pt × ℕ in 𝓝 x ×ˢ atTop,
      mtest s.clear z.2 z.1 = fun y => Weak.kernel Pt z.2 (z.1-y) := by
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_clear.mem_nhds hx)
  rw [← isOpen_clear.interior_eq] at sub
  have h := (exhaust_eq (D := s.clear) (isCompact_closedBall _ _) sub).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hr)))
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hr)) h] with z hz
  funext y
  rw [mtest]
  by_cases ne : Weak.kernel Pt z.2 (z.1-y) = 0
  · rw [ne, mul_zero]
  rw [hz.2.1 y, one_mul]
  have d := (kernel_test _ z.2).supp (subset_tsupport _ ne)
  rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm_sub, dist_comm] at d
  exact (dist_triangle _ z.1 _).trans
    ((add_le_add (d.trans hz.2.2).le (Metric.mem_ball.mp hz.1).le).trans (add_halves r).le)

variable [c.Ready] (hs : s.Good) (n : ℤ)
local notation "d" => ((n : ℝ)*s.L)
local notation "u" => X.cons d (0 : X 3)
variable {m m' : s.Listener}

/-- A pair of listeners matching under n-shift at q. -/
def Pair (s : Station c) (n : ℤ) (m m' : s.Listener) (q : Port) :=
  ∀ φ, Test s.clear φ → m.read q (shift (n*s.L) φ) = m'.read (q.shift (n*s.L)) φ

include hs

lemma pair_echo (pair : Pair s n m m' q) {x} (hx : x ∈ s.clear) :
    ∀ᶠ z : Pt × ℕ in 𝓝 x ×ˢ atTop,
      Weak.seq (m'.field (q.shift d)) z.2 (z.1+u) = Weak.seq (m.field q) z.2 z.1 := by
  filter_upwards [kernel_shape hx,
    ((continuousAt_id.add_const u).tendsto.prodMap tendsto_id).eventually
      (kernel_shape (clear_fwd hs n hx))] with ⟨y, k⟩ a b
  dsimp only [Prod.map, id_eq] at a b ⊢
  funext i
  let v (x : Pt) : TenF := fun w => Pi.single i (mtest s.clear k x w)
  have hv : Test s.clear (v (y+u)) :=
    (test_mtest ..).clm (ContinuousLinearMap.single ℝ (fun _ => ℝ) i)
  have e : shift d (v (y+u)) = v y := by
    funext w
    change v _ (w+u) = _
    unfold v
    simp only [a, b, add_sub_add_right_eq_sub]
  change m'.read _ (v (y+u)) = m.read _ (v y)
  rw [← pair _ hv, e]

lemma direct (h : s.Query R q) : Pair s n s.direct s.direct q := by
  intro φ hf
  change s.alto q (shift d φ) = _
  rw [alto, hs.lab_echo, h.ret_echo (hs.lab_transient hf).toRetarded]
  rfl

local notation "a" => s.orbit.act

public lemma bass_eq {φ} (hf : Test s.clear φ) :
    (a ^ (-n)) (s.bass (shift d φ)) = s.bass φ := by
  simp only [Station.bass, hs.lab_echo]
  simp only [show s.L = s.orbit.L from rfl,
    hs.host.dynamics.retU_echo (hs.lab_transient hf), ← ZEcho.add, neg_add_cancel, ZEcho.zero]

lemma bass (l : s.U →L[ℝ] ℝ) :
    Pair s n (some (l.comp (a ^ (-n)).toContinuousLinearMap)) (some l) q :=
  fun _ hf => congrArg l (bass_eq hs n hf)

lemma pin_echo (pair : Pair s n m m' q) (x : s.Exit p T) :
    Weak.seq (pin m' (q.shift d) (p.shift d) (T+d)) =ᶠ[atTop] Weak.seq (pin m q p T) := by
  have h : ∀ᶠ k in atTop, ∀ t ∈ Icc p.time T,
      Weak.seq (m'.field (q.shift d)) k (p.hit s.glass t + u) =
        Weak.seq (m.field q) k (p.hit s.glass t) :=
    Face.uniform isCompact_Icc fun _ ht =>
      ((route x ht).deriv.continuousAt.tendsto.prodMap tendsto_id).eventually
        (pair_echo hs n pair (route x ht).stop)
  filter_upwards [h] with k hk
  change s.tap (Weak.seq (m'.field _) k) _ _ 1 = s.tap _ _ _ _
  rw [tap_eq, tap_eq,
    ← (measurePreserving_add_right volume d).setIntegral_preimage_emb
      (Homeomorph.addRight d).measurableEmbedding, Port.shift_time]
  rw [show (· + d) ⁻¹' (Icc (p.time+d) (T+d)) = Icc p.time T from by ext; simp]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  unfold plug
  dsimp only
  rw [Port.hit_shift (glass_echo hs n), beam_echo hs n, hk t ht]
  rfl

variable (hl : s.Lobby R)
include hl

lemma echo (pair : Pair s n m m' q) (hp : s.Outlet R p)
    (hq : m.Allowed R q) (hq' : m'.Allowed R (q.shift d)) :
    m'.kernel (p.shift d) (q.shift d) = m.kernel p q := by
  have x := outlet hs hl hp
  rw [← Junction.kernel hs hl hq' ((hl.outlet_shift hs n).mpr hp) (Door.echo hs n x),
    ← Junction.kernel hs hl hq hp x]
  exact wlim_congr (pin_echo hs n pair x)

public lemma K_echo (hp : s.Outlet R p) (hq : s.Inlet R q) :
    s.K (p.shift d) (q.shift d) = s.K p q :=
  echo hs n hl (direct hs n (Console.inlet hs hl hq)) hp (fun _ => hq)
    (fun _ => (hl.inlet_shift hs n).mpr hq)

public lemma B_echo (hp : s.Outlet R p) :
    s.B (p.shift d) = (a ^ (-n)) (s.B p) :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun l =>
    echo hs n hl (bass hs n l (q := 0)) hp (bass_allow _) (bass_allow _)

/-! ## Direction normalization -/

omit hs hl [c.Ready] in
lemma pin_unit [Tick] : pin m q.unit p.unit T = pin m q p T := by
  have e : m.read q.unit = m.read q := by
    funext φ
    cases m with
    | some _ => rfl
    | none => exact reading_unit ..
  rw [pin, pin, tap_eq, tap_eq]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  rw [plug, Port.hit_unit, beam_unit]
  unfold plug Listener.field
  rw [e]

omit hs hl [c.Ready] in
lemma outlet_unit (hp : s.Outlet R p) : s.Outlet R p.unit := by
  refine ⟨hp.rad, ne_zero_of_mem_shell (ang_mem hp.ne), ?_⟩
  simpa [cross, launch, Port.unit] using hp.cross

lemma unit (hp : s.Outlet R p) (hq : m.Allowed R q) :
    m.kernel p.unit q.unit = m.kernel p q := by
  have h : m.Allowed R q.unit := by
    intro e
    have b := hq e
    refine ⟨b.rad, ne_zero_of_mem_shell (ang_mem b.ne), ?_⟩
    simpa [past, launch, Port.unit] using b.past
  have x := outlet hs hl hp
  rw [← Junction.kernel hs hl h (outlet_unit hp) (Door.unit x),
    ← Junction.kernel hs hl hq hp x]
  simp only [pin_unit]

public lemma K_unit (hp : s.Outlet R p) (hq : s.Inlet R q) :
    s.K p.unit q.unit = s.K p q :=
  unit hs hl hp (m := s.direct) (q := q) (fun _ => hq)

public lemma B_unit (hp : s.Outlet R p) : s.B p.unit = s.B p :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun l =>
    unit hs hl hp (bass_allow l (q := 0))

/-! ## Dark spaces

Pass to the scalar functions (evaluating at a fixed vector in the forward
case, or pairing with a fixed covector in the adjoint case) and test
the angular Hessians there. This makes echo rules particularly simple.
-/

@[expose] public def Hush (s : Station c) (R : ℝ) (F : Port → ℝ) :=
  ∀ (x : Pt) (e : Detector), e.Good → s.Ordinary R (x, e.d) → e.test (fun v => F (x, v)) = 0

omit hs hl [c.Ready] in
lemma hush_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Port → E} (hf : ∀ p, s.Ordinary R p → CAt ⊤ f p) (L : E →L[ℝ] ℝ) :
    Hush s R (L ∘ f) ↔
    ∀ (x : Pt) (e : Detector), e.Good → s.Ordinary R (x, e.d) →
      L (e.test (fun v => f (x, v))) = 0 := by
  refine forall_congr' fun x => forall_congr' fun e => forall_congr' fun _ =>
    forall_congr' fun h => ?_
  change e.test (L ∘ f ∘ Prod.mk x) = 0 ↔ _
  rw [Detector.test, L.iteratedFDeriv_comp_left (i := 2)
    ((hf _ h).comp (f := Prod.mk x) e.d (by fun_prop)) (by decide)]
  rfl

public lemma hush_in {b} : b ∈ s.inDark R ↔ Hush s R (fun p => s.C p b) :=
  mem_inDark.trans (hush_clm (fun _ h => (Console.inlet hs hl h.1).C_smooth)
    (ContinuousLinearMap.apply ℝ ℝ b)).symm

public lemma hush_out {v} : v ∈ s.outDark R ↔ Hush s R (v ∘ s.B) :=
  mem_outDark.trans (hush_clm (fun _ h => B_smooth hs hl h.2) v).symm

public lemma hush_congr {f g} (h : ∀ p, s.Ordinary R p → f p = g p) :
    Hush s R f ↔ Hush s R g := by
  refine forall_congr' fun x => forall_congr' fun e => forall_congr' fun _ =>
    forall_congr' fun ho => ?_
  have c : ContinuousAt (Prod.mk x) e.d := by fun_prop
  have he : (fun v => f (x, v)) =ᶠ[𝓝 e.d] fun v => g (x, v) :=
    (c.eventually (hl.ordinary_near hs ho)).mono fun _ => h _
  unfold Detector.test
  rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]

lemma hush_shift (f) : Hush s R (f ∘ Port.shift d) ↔ Hush s R f := by
  refine Equiv.forall_congr (Equiv.addRight u) (fun x => ?_)
  refine forall_congr' fun e => forall_congr' fun _ => ?_
  exact imp_congr (hl.ordinary_shift hs n).symm Iff.rfl

public lemma in_echo (b) : (a ^ n) b ∈ s.inDark R ↔ b ∈ s.inDark R := by
  rw [hush_in hs hl, hush_in hs hl]
  refine Iff.trans ?_ (hush_shift hs n hl _)
  exact hush_congr hs hl fun _ h => ((Console.inlet hs hl h.1).C_echo n b).symm

public lemma out_echo (v : s.U →L[ℝ] ℝ) :
    v.comp (a ^ n).toContinuousLinearMap ∈ s.outDark R ↔ v ∈ s.outDark R := by
  rw [hush_out hs hl, hush_out hs hl]
  refine Iff.trans ?_ (hush_shift hs (-n) hl _)
  refine hush_congr hs hl (fun p h => congrArg v ?_)
  have e := (B_echo hs (-n) hl h.2).symm
  rw [neg_neg] at e
  exact e

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Repeat
