module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.CoreLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct

/-!
# Putting together regularity at the wedge and through the axis

For Clear/Stripe. The full `Wedge.Split` calculus needs baseline
regularity through the axis; our intermediate object `Patch` leaves
out axis information about the field. We relate this to the stripe-free
calculus `WSmooth`. The sharp estimate from Batten is an open-spot
estimate. Key lemma `Scene.deliver`: repair or otherwise continue the
solution smoothly up to the punctured boundary; this gets a patch.
Later we recover regularity through the axis *using* the patch.

Thus a common interface for input (linear forces) and output (patch
of upgraded field). See `Prepaid.balance` for how we use such input near
the axis in the energy argument. This file is upstream of final assembly
in Rider and doesn't do any PDE.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW Source.Config

open Wedge Cyl ER Set Aug Gauge
open Source (Config)
open scoped Accelerate

variable {c : Config} {B : Loft c}

variable {G : Gauge} {S : ℋ Wedge.Slow} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {n : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g a : ℋ (X 4 → E)} {y : ℋ (X 4)}

/-! ### Split calculus at punctured points -/

/-- Split with envelope `w`, decay order `n`, regular part `a`, at times in `I`.
Only needs punctured information on `f`. -/
structure Patch (G : Gauge) (S : ℋ Wedge.Slow) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ)) (n : ℝ)
    (f a : ℋ (X 4 → E)) : Prop where
  regular (y : ℋ (X 4)) : Ev (y 0 ∈ I) → Ev (y ∈ S.zone) →
    G.Sym ⊤ a y (fun _ => S.R) (w (y 0))
  outside (y : ℋ (X 4)) : Ev (y 0 ∈ I) → Ev (y ∈ S.ordinaryPart) →
    G.Sym ⊤ f y (fun _ => S.R) (w (y 0))
  agrees (y : ℋ (X 4)) : Ev (y 0 ∈ I) → Ev (y ∈ S.under ∩ S.punct) → Ev (f y = a y)
  active (y : ℋ (X 4)) : Ev (y 0 ∈ I) → Ev (y ∈ S.active ∩ S.punct) →
    G.Sym ⊤ ((f - a) ∘ S.boxMap y) (S.boxPt y) (S.cap y) (w (y 0) * S.ρ y ^ n)

namespace Patch
open scoped VDom

lemma not_punct {D : Drum} {x : X 4} (hx : x ∉ D.punct) : D.axis (x 0) = x := by
  have e : X.tail x = D.o := not_not.mp hx
  rw [Drum.axis, ← e, X.cons_tail]

omit [NormedSpace ℝ E] in
lemma of_under (hs : GoodSlow G S) (hi : Ev (Past I))
    (he : ∀ x : ℋ (X 4), Ev (x 0 ∈ I) → Ev (x ∈ interior S.under) → Ev (f x = a x))
    (ht : Ev (y 0 ∈ I)) (hy : Ev (y ∈ S.under))
    (hf : Ev (ContinuousAt f y)) (ha : Ev (ContinuousAt a y)) :
    Ev (f y = a y) := by
  have e : Ev (∀ x, x 0 ∈ I → x ∈ interior S.under → f x = a x) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun h => Ev.imp_iff.mpr (he _ h)
  evt [e, hi, hs.under_dense, ht, hy, hf, ha] with e hi d ht hy hf ha
  have u : ∀ᶠ x in 𝓝 y, x 0 ∈ I :=
    (continuous_apply 0).continuousAt.eventually (hi.1.mem_nhds ht)
  exact tendsto_nhds_unique_of_frequently_eq hf ha
    (((mem_closure_iff_frequently.mp (d hy)).and_eventually u).mono fun x hx =>
      e x hx.2 hx.1)

lemma strip (hs : GoodSlow G S) : Ev (S.active = S.toDrum.strip) := hs.active

lemma out_punct (hs : GoodSlow G S) (hy : Ev (y ∈ S.ordinaryPart)) :
    Ev (y ∈ S.wedge ∩ S.punct) := by
  evt [hs.active_axis, hy] with e g
  refine ⟨g.1, ?_⟩
  by_contra hn
  exact g.2 (not_punct hn ▸ e _)

lemma of_smooth (hs : GoodSlow G S)
    (hf : WSmooth G S.toDrum I w n f) :
    ∃ a : ℋ (X 4 → E), Patch G S I w n f a := by
  obtain ⟨a, h⟩ := hf.split
  have hi : G.Dom (1 : ℋ ℝ) S.R := by dominance only [hs.one_le]
  exact ⟨a, {
    regular y ht hy := by
      evrw [hs.zone] at hy
      exact (h.regular y (ht.and hy)).cost fun _ => hi
    outside y ht hy := by
      have q : Ev (y ∈ S.wedge ∧ y ∉ S.active) := hy
      evrw [strip hs] at q
      exact (hf.outside y (ht.and q)).cost fun _ => hi
    agrees y ht hy := by
      evt [ht, hy, hs.zone, h.pure.below] with ht hy e q
      exact sub_eq_zero.mp (q y ht (e ▸ hy.1.1) hy.2 hy.1.2)
    active y ht hy := by
      refine (hs.to_box hy ?_).cost (hs.cap_lo hy)
      have e : Ev (y ∈ S.toDrum.strip ∧ y ∈ S.punct) := by evrw [← strip hs]; exact hy
      exact (h.pure.band y (ht.and e)).cost fun _ => by vdom [hi] }⟩

lemma of_split {k : ℕ∞} (h : Splits G S k n w f a) : Patch G S I w n f a where
  regular y _ := (h y).regular
  outside y _ := (h y).ordinary
  agrees y _ hy := by
    evt [hy, (h y).agrees] with hy e
    exact e hy.1
  active y _ := (h y).tail

section
variable (h : Patch G S I w n f a)
include h

lemma agrees_all : Ev (∀ y, y 0 ∈ I → y ∈ S.under ∩ S.punct → f y = a y) :=
  Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun ht => Ev.imp_iff.mpr (h.agrees y ht)

lemma uc (hs : GoodSlow G S) (ht : Ev (y 0 ∈ I)) (hy : Ev (y ∈ S.wedge ∩ S.punct)) :
    UCAt ⊤ f y := by
  by_cases hz : Ev (y ∈ S.active)
  · have hr := hz.and (hy.mono (·.2))
    have q := hs.of_box hr (h.active _ ht hr)
    have d := h.regular _ ht (hz.mono (·.1))
    simpa using! q.uc.add d.uc
  · exact (h.outside _ ht ((hy.mono (·.1)).and (Ev.not_iff.mpr hz))).uc

/-- Use split calculus at a single point (possibly on the axis). -/
lemma point (hs : GoodSlow G S) (hi : Ev (Past I)) {k : ℕ∞} (ht : Ev (y 0 ∈ I))
    (hk : Ev (y ∈ S.wedge) → UCAt k f y) : SplitAt G S k n w f a y := by
  refine ⟨hk, h.uc hs ht, h.outside y ht, h.regular y ht,
    Ev.imp_iff.mpr fun hy => ?_, h.active y ht⟩
  have hw : Ev (y ∈ S.wedge) := by evt [hs.under_wedge, hy] with d hy; exact d hy
  refine of_under hs hi ?_ ht hy (hk hw).continuous
    (h.regular y ht (hy.mono (·.1))).uc.continuous
  intro x ht hx
  apply h.agrees _ ht
  evt [hx, hs.under_wedge, hs.sound] with hx d g
  exact ⟨interior_subset hx, g.interior_punct_wedge (interior_mono d hx)⟩

end

lemma split {k : ℕ∞} (h : Patch G S univ w n f a) (hs : GoodSlow G S)
    (ha : ∀ t : ℋ ℝ, UCAt k f (S.axis t)) :
    Split G S k n w f := by
  refine ⟨a, fun y => h.point hs (Ev.all Past.univ) (Ev.all trivial) fun hy => ?_⟩
  by_cases hz : Ev (y ∈ S.punct)
  · exact (h.uc hs (Ev.all trivial) (hy.and hz)).lower le_top
  · have e : Ev (S.axis (y 0) = y) := (Ev.not_iff.mpr hz).mono fun g => not_punct g
    have q := ha (y 0)
    evrw [e] at q
    exact q

end Patch

lemma unbox_drift (hs : GoodSlow G S) (hy : Ev (y ∈ S.active ∩ S.punct)) :
    G.Drift ⊤ (uncom S.o S.b (S.offset y)) y (S.cost y) 1 := by
  have hd (j : Fin 3) : G.Dom (uncom S.o S.b (S.offset y) y j.succ) 1 :=
    (hs.box hy).clm (ContinuousLinearMap.proj j)
  obtain ⟨b, e⟩ := hs.fixed
  evrw [e] at hd
  have q := uncom_drift _ b _ hd
  evrw [← e, hs.offset hy] at q
  exact q

variable {P : Room B}
abbrev Room.Patches (P : Room B) := Patch (E := E) B.G P.S P.I

lemma uc_sub (hf : UCAt ⊤ f y) (hg : UCAt ⊤ g y) : UCAt ⊤ (f - g) y := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Patch.cove (h : (B.plain I).Patches w n f a) (hs : Scene (B.plain I)) :
    CoveSplit B.G B.D I w n f a where
  regular y hy := h.regular y (hy.mono (·.1)) (hy.mono (·.2))
  pure := {
    below := by
      evt [h.agrees_all] with e
      exact fun y ht hz hp hl => sub_eq_zero.mpr (e y ht ⟨⟨hz, hl⟩, hp⟩)
    local_uc y hy := by
      have ht := hy.mono (·.1)
      have hx : Ev (y ∈ B.D.wedge ∩ B.D.punct) := by
        evt [hy, hs.sound] with hy g
        have hc : y ∈ B.D.cove (20 * B.D.tail) :=
          g.cove_mono (by linarith only [g.tail_pos]) hy.2.1
        exact ⟨(g.wedge_on_cove hc).mpr hy.2.2.2, hy.2.2.1⟩
      exact uc_sub (h.uc hs.slow ht hx) (h.regular _ ht (hy.mono (·.2.1))).uc
    band y hy := by
      let S : ℋ Wedge.Slow := (B.plain I).S
      have hx : Ev (y ∈ S.active ∩ S.punct) := by
        unfold S
        evrw [strip hs.slow]; exact hy.mono (·.2)
      have hc (i : Fin 4) : B.G.Dom (S.cap y i * 1) 1 := by
        simp only [mul_one]; exact unit_twoCap (hs.slow.rho_pos hx) i
      have q := ((unbox_drift hs.slow hx).fits hc).postSym (h.active y (hy.mono (·.1)) hx)
      simpa only [Drum.boxMap, Function.comp_apply, com_uncom] using! q }

lemma Patch.pure (h : (B.plain I).Patches w n f 0) (hs : Scene (B.plain I)) :
    PureTail B.G B.D I w n f := by simpa using! (h.cove hs).pure

lemma Patch.smooth (h : (B.plain I).Patches w n f a) (hs : Scene (B.plain I)) :
    WSmooth B.G B.D I w n f where
  split := ⟨a, h.cove hs⟩
  outside y hy := h.outside y (hy.mono (·.1)) (by
    unfold Wedge.Slow.ordinaryPart
    evrw [strip hs.slow]
    exact hy.mono (·.2))

/-! ### Patch as input -/

section
variable [c.Ready]

lemma Scene.point (h : Scene P) (hp : P.Patches w n f a)
    (hy : B.Closed P.I y) : SplitAt B.G P.S ⊤ n w f a y :=
  hp.point h.slow h.time hy.time_in fun _ => hp.uc h.slow hy.time_in (hy.mono (·.2))

/-- The two isotropic price schedules from the patch: all orders at inverse bad-scale
prices; through contact order at uniform price. -/
inductive Tier (P : Room B) (y : ℋ (X 4)) (n : ℝ) : ℕ∞ → (ℋ ℝ) → Prop where
  | high (hn : 0 ≤ n) : Tier P y n ⊤ (P.R / B.bad y)
  | low {k : ℕ} (hk : k ≤ n) : Tier P y n k P.R

variable {k : ℕ∞} {L : ℋ ℝ}

lemma Scene.raise (h : Scene P) (tier : Tier P y n k (@L)) (hy : B.Closed P.I y) :
    B.G.Dom P.R L := by
  cases tier
  · exact h.isotropic hy
  · exact .refl

lemma Scene.tier (h : Scene P) (hp : P.Patches w n f a)
    (hy : B.Closed P.I y) (tier : Tier P y n k (@L)) :
    B.G.Sym k f y (fun _ => L) (w (y 0)) := by
  have q := h.point hp hy
  cases tier with
  | high hn =>
    exact q.sym_punct h.slow (hy.mono (·.2.1)) (h.bad_pos hy) (h.bad_bd hy)
      (fun e => by evrw [h.bad_active e]; exact .refl) hn
  | low hk => exact q.sym_punct_low h.slow (hy.mono (·.2)) hk

lemma Scene.in_zone (h : Scene P) (z : P.pool.Spot) : Ev (z.y ∈ interior P.S.zone) := by
  apply h.slow.in_zone
  have e : Ev (P.S.rel z.y = X.tail z.y - focus) := by
    evt [h.sound] with g
    rw [← g.center]; rfl
  evrw [e]
  exact z.spot_cold h.pool

lemma Scene.patch_under (h : Scene P) (hp : P.Patches w n f a)
    (z : P.pool.Spot) (hu : B.Under z.y) :
    Ev (f =ᶠ[𝓝 z.y] a) := by
  evt [hp.agrees_all, h.time, z.time, h.in_zone z, h.under_germ hu, h.cove z]
    with e hi ht hv hu hy
  have t : z.y 0 ∈ P.I := ht
  filter_upwards [(continuous_apply 0).continuousAt.eventually (hi.1.mem_nhds t),
    mem_interior_iff_mem_nhds.mp hv, hu, B.D.isOpen_punct.mem_nhds hy.2]
    with y ht hv hu hy using e y ht ⟨⟨hv, hu.le⟩, hy⟩

lemma Scene.patch_at (h : Scene P) (hp : P.Patches w n f a)
    (z : P.pool.Spot) (hz : z.Closed) :
    z.At ⊤ (f - a) (w z.t * z.d ^ n) := by
  by_cases hu : B.Under z.y
  · refine spot_congr (f := 0) Sym.zero ?_
    evt [h.patch_under hp z hu] with e
    filter_upwards [e] with y hy
    exact sub_eq_zero.mpr hy
  have ha := h.is_active z hz hu
  have b : Ev (P.S.b = B.b) := h.base
  have e : Ev (com P.S.o P.S.b z.ref = z.map) := by
    evt [h.slow.sound, b] with g b; rw [g.center, b]; rfl
  have r := (h.point hp (h.closed z hz)).tail_com h.slow
    (e.mono fun g => congrFun g z.x) ha z.pos (by evrw [b]; exact h.rho_lo z) []
  evrw [e, b] at r
  simpa using! r

/-- External force has a stripe patch; allow some choice of representative. -/
def Prepaid (P : Room B) (w : ℋ (ℝ → ℝ)) (n : ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∃ b a : ℋ (X 4 → E), Ev (EqOn f b B.D.wedge) ∧ P.Patches w (n - 1) b a

omit [c.Ready] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma germ_wedge (he : Ev (EqOn f g B.D.wedge)) (hy : B.Open I y) :
    Ev (f =ᶠ[𝓝 y] g) := by
  evt [hy, he]
  filter_upwards [mem_interior_iff_mem_nhds.mp hy.2] using he

lemma Prepaid.input (h : Prepaid P w n f) (hs : Scene P) (hn : 1 ≤ n) : B.Input P.I P.R w f := by
  obtain ⟨_, _, he, hp⟩ := h
  exact fun _ hy => (hs.tier hp (hs.open_closed hy) (.high (sub_nonneg.mpr hn))).congr
    (germ_wedge he hy)

abbrev fee (z : P.pool.Spot) (n : ℝ) (w : ℋ (ℝ → ℝ)) : ℋ ℝ :=
  w z.t * P.R ^ (6 * c.r) * z.d ^ (n - 1)

/-- Eliminate an unknown regular part in favor of a candidate `g`: regular around
spots and agreeing under there. Use vertical Taylor on their difference.
Allows a local representative `f` of the external source `s`. -/
lemma Prepaid.balance {s : ℋ (X 4 → E)} (h : Prepaid P w n s) (hs : Scene P) (hn : n - 1 ≤ order c)
    (hf : ∀ z : P.pool.Spot, z.Open → Ev (f =ᶠ[𝓝 z.y] s))
    (hg : ∀ z : P.pool.Spot, z.Open → B.G.Sym ⊤ g z.y (fun _ => P.R) (w z.t * P.R ^ (3 * c.r)))
    (he : ∀ z : P.pool.Spot, z.Open → B.Under z.y → Ev (f =ᶠ[𝓝 z.y] g))
    (z : P.pool.Spot) (hz : z.Open) :
    z.At ⊤ (f - g) (fee z n w) := by
  obtain ⟨b, a, e, hp⟩ := h
  have eqn (r : P.pool.Spot) (hr : r.Open) : Ev (f =ᶠ[𝓝 r.y] b) := by
    evt [hf r hr, germ_wedge e (inside r hr)] with i j; exact i.trans j
  have q : z.At ⊤ (a - g) (w z.t * P.R ^ (3 * c.r) * P.R ^ (2 * c.r) * z.d ^ order c) := by
    apply hs.flat_at z hz
    · intro r hr et
      evrw [← et]
      have ha : B.G.Sym ⊤ a r.y (fun _ => P.R) (w r.t) := hp.regular r.y r.time (hs.zone r)
      exact (ha.mono (by dominance only [hs.large])).sub (hg r hr)
    · intro r hr _ hu
      evt [eqn r hr, hs.patch_under hp r hu, he r hr hu] with i j d
      filter_upwards [(i.trans j).symm.trans d] with y hy using sub_eq_zero.mpr hy
  refine spot_congr (f := (b - a) + (a - g))
    (((hs.patch_at hp z (incl z hz)).mono ?_).add (q.mono ?_)) ?_
  · unfold fee; dominance only [hs.large]
  · unfold fee; dominance only [hs.large, z.d_bound, z.d_pos, hn]
  · evt [eqn z hz] with i
    filter_upwards [i] with y hy
    simp only [Pi.add_apply, Pi.sub_apply, hy, sub_add_sub_cancel]

end

/-! ### From Sharp to splits -/

/-- Stripe price after upgrade. -/
def bill (P : Room B) (w : ℋ (ℝ → ℝ)) : ℋ (ℝ → ℝ) :=
  fun t => w t * P.R ^ (10 * c.r)

lemma bill_one (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ)) :
    (bill (B.plain I) w : ℋ (ℝ → ℝ)) = (w : ℋ (ℝ → ℝ)) := by unfold bill; simp [plain]

namespace Scene
variable (h : Scene P)
include h

lemma pay_bill (w : ℋ (ℝ → ℝ)) (t : ℋ ℝ) :
    B.G.Dom (w t * P.R ^ c.r) (bill P w t) := by
  unfold bill; dominance only [h.large]

lemma pay_bill_self (w : ℋ (ℝ → ℝ)) (t : ℋ ℝ) : B.G.Dom (w t) (bill P w t) := by
  unfold bill; dominance only [h.large]

lemma out_closed (ht : Ev (y 0 ∈ P.I)) (hy : Ev (y ∈ P.S.ordinaryPart)) :
    B.Closed P.I y :=
  without_expected_type ht.and (Patch.out_punct h.slow hy)

lemma under_closed (ht : Ev (y 0 ∈ P.I)) (hy : Ev (y ∈ P.S.under ∩ P.S.punct)) :
    B.Closed P.I y := by
  evt [ht, hy, h.slow.under_wedge] with ht hy d
  exact ⟨ht, d hy.1, hy.2⟩

lemma active_closed (ht : Ev (y 0 ∈ P.I)) (hy : Ev (y ∈ P.S.active ∩ P.S.punct)) :
    B.Closed P.I y := by
  evt [ht, hy, h.slow.active_wedge] with ht hy d
  exact ⟨ht, d hy.1, hy.2⟩

/-- Getting a patch without boost, directly from pulse estimates for the cusp. -/
lemma pulse_patch
    (hg : ∀ y : ℋ (X 4), B.Closed P.I y →
      B.G.Sym ⊤ f y (fun i => P.R * B.pulse y i) (w (y 0) * B.bad y ^ n))
    (he : ∀ y : ℋ (X 4), B.Closed P.I y → B.Below y → Ev (f y = 0)) :
    P.Patches w n f 0 where
  regular _ _ _ := .zero
  agrees y ht hy := he y (h.under_closed ht hy) (hy.mono (·.1.2))
  outside y ht hy := by
    have q := hg y (h.out_closed ht hy)
    unfold pulse at q
    evrw [h.bad_other (hy.mono (·.2))] at q
    have e : Source.pulseCost B.b 1 1 = 1 := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp [Source.pulseCost]
    simpa [e] using! q
  active y ht hy := by
    simp only [sub_zero]
    refine (h.slow.to_box hy ?_).cost (h.slow.cap_lo hy)
    have q := hg y (h.active_closed ht hy)
    have e : Ev (B.pulse y = P.S.cost y) := by
      evt [h.base, h.bad_active (hy.mono (·.1))] with b d
      unfold pulse; rw [d, ← b]
      simp only [Source.pulseCost, Drum.cost, one_mul]
    evrw [e, h.bad_active (hy.mono (·.1))] at q
    exact q

lemma make_spot (ht : Ev (y 0 ∈ P.I)) (hy : Ev (y ∈ P.S.active ∩ P.S.punct))
    (hc : ¬ B.G.Dom (1 : ℋ ℝ) (P.S.ρ y)) :
    ∃ z : P.pool.Spot, z.Closed ∧
      Ev (z.map = P.S.boxMap y) ∧ Ev (z.x = P.S.boxPt y) ∧ Ev (z.t = y 0) ∧
      Ev (z.d = P.S.ρ y) ∧ Ev (z.cap = P.S.cap y) := by
  have b : Ev (P.S.b = B.b) := h.base
  have d : Ev (depth B.b (P.S.offset y) (P.S.boxPt y 0) = P.S.ρ y) := by
    evt [h.slow.offset hy, b] with d b
    rw [Drum.time_boxPt, ← b]; exact d
  have cold : ¬ B.G.Dom (1 : ℋ ℝ) (depth B.b (P.S.offset y) (P.S.boxPt y 0)) := by
    evrw [d]; exact hc
  let z : P.pool.Spot := ⟨P.S.offset y, P.S.boxPt y, h.slow.box hy, h.slow.box_unit hy, cold,
    show Ev (P.S.boxPt y 0 ∈ P.I) from ht.mono (by intros; rwa [Drum.time_boxPt])⟩
  have m : Ev (z.map = P.S.boxMap y) := by
    evt [h.slow.sound, b] with g b
    unfold Drum.boxMap
    rw [g.center, b]
    rfl
  have ey : Ev (z.y = y) := by
    evt [m]
    change z.map (P.S.boxPt y) = y; rw [m, Drum.boxMap_boxPt]
  change Ev (z.d = P.S.ρ y) at d
  refine ⟨z, ?_, m, Ev.all rfl, Ev.all (Drum.time_boxPt P.S.toDrum y), d, ?_⟩
  · evt [ey, h.active_closed ht hy] with ey g
    rw [ey]; exact g.2.1
  · evt [ey, d, b]
    change twoCap B.b z.d P.R (P.S.wid z.y) = _
    rw [ey, d, ← b]; rfl

variable [c.Ready]

/-- Transfer a sharp estimate for a pure remainder `f`. Suppose we have a representative
`g` (after restoring a regular part `a`), smooth up to the punctured boundary.
Then it has a patch `g, a` down to that boundary. -/
lemma deliver {J : ℕ} (hp : B.Prep P.I P.R w J f) (hq : Sharp P w n f)
    (ha : ∀ y : ℋ (X 4), Ev (y 0 ∈ P.I) →
      B.G.Sym ⊤ a y (fun _ => P.R) (bill P w (y 0)))
    (hg : ∀ y : ℋ (X 4), B.Closed P.I y → UCAt ⊤ g y)
    (he : ∀ y : ℋ (X 4), B.Open P.I y → Ev (g - a =ᶠ[𝓝 y] f)) :
    P.Patches (bill P w) n g a := by
  have uc {y : ℋ (X 4)} (hy : B.Closed P.I y) : UCAt ⊤ (g - a) y :=
    uc_sub (hg y hy) (ha y hy.time_in).uc
  -- Pass rough estimates to the boundary horizontally, not paying
  -- for any variation of envelope; no approach-direction issue for these prices.
  have rough {y : ℋ (X 4)} (hy : B.Closed P.I y) :
      B.G.Sym ⊤ (g - a) y (fun _ => P.R / B.bad y) (w (y 0) * P.R ^ c.r) := by
    refine Sym.of_closure (h.horizontal_open hy) (uc hy) fun x hx => ?_
    have ho : B.Open P.I x := by evt [hx, hy]; exact ⟨hx.2.1.symm ▸ hy.1, hx.1⟩
    evrw [← hx.mono (·.2.1)]
    exact ((hp.rough _ ho).congr (he _ ho)).cost fun _ => by
      dominance only [h.bad_pos hy, hx.mono (·.2.2)]
  refine ⟨fun y ht _ => ha y ht, ?_, ?_, ?_⟩
  · intro y ht hy
    have q := (rough (h.out_closed ht hy)).mono (h.pay_bill w _)
    evrw [h.bad_other (hy.mono (·.2))] at q
    simp only [div_one] at q
    simpa using! q.add (ha y ht)
  · intro y ht hy
    refine Patch.of_under h.slow h.time ?_ ht (hy.mono (·.1))
      (hg _ (h.under_closed ht hy)).continuous (ha _ ht).uc.continuous
    intro x ht hx
    have ho : B.Open P.I x := by
      evt [ht, hx, h.slow.under_wedge] with ht hx d
      exact ⟨ht, interior_mono d hx⟩
    have hu : B.Under x := by
      evt [hx, h.slow.under_wedge, h.slow.zone, h.slow.sound] with hx d e g
      have hz : x ∈ B.D.cove B.D.tail := e ▸ (interior_subset hx).1
      have hd : P.S.under ⊆ B.D.below (fun _ => B.D.lo) :=
        fun _ hx => ⟨(d hx).1, fun _ => hx.2⟩
      exact Drum.interior_below (interior_mono hd hx)
        (g.cove_rel (g.cove_mono (by linarith only [g.tail_pos]) hz))
    evt [he x ho, hp.under x ho hu] with e u
    exact sub_eq_zero.mp (e.trans u).self_of_nhds
  · intro y ht hy
    by_cases hc : B.G.Dom (1 : ℋ ℝ) (P.S.ρ y)
    · refine (h.slow.to_box hy ?_).cost (h.slow.cap_lo hy)
      have q := rough (h.active_closed ht hy)
      evrw [h.bad_active (hy.mono (·.1))] at q
      refine (q.cost ?_).mono ?_
      · intro i
        change B.G.Dom (P.R / P.S.ρ y) (P.R * P.S.cost y i)
        dominance only [hc, h.slow.cost_lo hy i]
      · unfold bill
        dominance! only [hc, h.slow.rho_pos hy, h.slow.rho_le (hy.mono (·.1.1)), h.large]
    · -- Cold: preserve the stripe cap exactly by vertical approach.
      obtain ⟨z, hz, m, x, t, d, e⟩ := h.make_spot ht hy hc
      have v : z.At ⊤ (g - a) (w z.t * P.R ^ (7 * c.r) * z.d ^ n) := by
        apply h.boundary z hz (uc (h.closed z hz))
        intro r hr t d
        evrw [← t, ← d]
        exact spot_congr (hq r hr) (he _ (inside r hr))
      unfold Pool.Spot.At at v
      evrw [m, x, t, d, e] at v
      exact v.mono (by unfold bill; dominance! only [h.large])

end Scene

/-! ### Return to laboratory frame -/

namespace Good
variable (h : B.Good)
include h

lemma smooth_germ (hi : Ev (Past I)) (hf : WSmooth B.G B.D I w n f)
    (he : ∀ y : ℋ (X 4), B.Closed I y → Ev (g =ᶠ[𝓝 y] f)) :
    WSmooth B.G B.D I w n g := by
  refine hf.congr h.tidy hi ?_ fun y hy => (hf.ucAt h.sound hy).congr (he y hy)
  exact Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun ht => Ev.imp_iff.mpr fun hw =>
    Ev.imp_iff.mpr fun hp => (he y (ht.and (hw.and hp))).mono fun e => e.symm.self_of_nhds

lemma smooth_eval (hn : 0 ≤ n)
    {v : ℋ (X 4 → X 4)} {d : ℋ (Fin 4 → X 4 → E)}
    (hv : WSmooth B.G B.D I w n v)
    (hd : ∀ i, WSmooth B.G B.D I 1 n (d i)) :
    WSmooth B.G B.D I w n (fun y => ∑ i, Axes.coord i (v y) • d i y) := by
  have q := WSmooth.sum Finset.univ (fun i : Fin 4 => fun y => Axes.coord i (v y) • d i y)
    (fun i _ => (hv.map (Axes.coord i)).bilin (hd i) h.sound hn (ContinuousLinearMap.lsmul ℝ ℝ))
  simp only [mul_one] at q
  convert q using 1
  funext _ y
  rw [Finset.sum_apply]

variable [c.Ready]

/-- The lab-frame derivative in terms of aligned fields. -/
lemma aligned_pd (hn : 0 ≤ n - 1)
    (hf : WSmooth B.G B.D univ 1 n (f ∘ B.p.phi)) (i : Fin 4) :
    WSmooth B.G B.D univ 1 (n - 1) (pd i f ∘ B.p.phi) := by
  have hv : WSmooth B.G B.D univ 1 (n - 1) (pd i B.p.psi ∘ B.p.phi) := by
    refine .of_regular fun y _ => ?_
    apply h.chart.align .refl
    simpa using! (h.chart.psi (y := B.p.phi y)).pd i (l := ⊤) le_top
  refine h.smooth_germ h.unit_scene.time (h.smooth_eval
    (d := fun j => pd j (f ∘ B.p.phi)) hn hv (hf.partial_deriv h.tidy h.unit_scene.time)) ?_
  intro y hy
  evt [h.charts, (h.chart.psi (y := B.p.phi y)).uc.ev_one le_top,
    (hf.ucAt h.sound hy).ev_one le_top] with g hv hf
  filter_upwards [g.homeo.continuous.continuousAt.eventually (hv.ev (by simp)), hf.ev (by simp)]
    with z hv hf
  have hs : DifferentiableAt ℝ B.p.psi (B.p.phi z) := hv.diff le_rfl
  have d := pd_comp (g := f ∘ B.p.phi) i (by rw [g.psi_phi]; exact hf.diff le_rfl) hs
  have e : (fun y => (f ∘ B.p.phi) (B.p.psi y)) = f :=
    funext fun _ => congrArg f (g.phi_psi _)
  simpa only [e, g.psi_phi] using! d

lemma aligned_pds (hf : WSmooth B.G B.D univ 1 n (f ∘ B.p.phi))
    (js : List (Fin 4)) (hn : js.length ≤ n) :
    WSmooth B.G B.D univ 1 (n - js.length) (pds js f ∘ B.p.phi) := by
  induction js with
  | nil => simpa
  | cons i js ih =>
    push_cast [List.length_cons] at hn ⊢
    rw [← sub_sub]
    exact h.aligned_pd (by linarith only [hn]) (ih (by linarith only [hn])) i

end Good

variable [c.Ready]

lemma Good.restore (h : B.Good)
    (ht : WSmooth B.G B.D I w (order c) (f - g))
    (hc : WSmooth B.G B.D I w (Source.m B.b) g) :
    WSmooth B.G B.D I w (Source.m B.b) f := by
  simpa using! (ht.lower h.sound (fun _ _ => .refl) h.order_gt).add hc

/-! ### Through the axis, below order -/

/-- Through-axis regularity to use with stripes. -/
def hem (c : Config) := 65 * c.r / 100

/-- To recover regularity of the repair through the axis: low derivatives estimated by
the patch, then the extension theorem (back in lab frame). -/
lemma Scene.extend_hem (h : Scene P) [CompleteSpace E]
    (hw : Envelope B.G B.b.κ P.I w)
    (hc : ∀ z : ℋ (X 4), Ev (z ∈ B.p.lab P.I) → Ev (ContinuousAt f z))
    (hf : ∀ y : ℋ (X 4), B.Closed P.I y →
      B.G.Sym (hem c + 1) (B.ext f ∘ B.p.phi) y (fun _ => P.R) (bill P w (y 0)))
    (z : ℋ (X 4)) (hz : Ev (z 0 ∈ P.I)) :
    Ev (CAt (hem c) (B.ext f) z) := by
  refine (sym_extend_past (f := f) (w := bill P w)
    h.repair_domain h.pay h.time ?_ ?_ ?_ z hz).uc.ev_nat
  · exact (h.envelope_bump hw _).short
  · have e : Ev (∀ z ∈ B.p.lab P.I, ContinuousAt f z) :=
      Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr (hc z)
    evt [e]
    exact fun z hz => (e z ((Play.Charts.lab _).mpr hz)).continuousWithinAt
  · intro r hr
    let y : ℋ (X 4) := B.p.psi r
    have e : Ev (B.p.phi y = r) := h.charts.mono fun g => g.phi_psi _
    have hy : B.Open P.I y := by
      evt [e, hr, h.interior_iff] with e hr d
      rw [← e, Play.phi_time, d] at hr
      exact hr.symm
    evrw [← e]
    simp only [Play.phi_time]
    have hv := h.open_closed hy
    exact (h.to_lab (hf _ hv) h.pay).congr
      ((h.ext_germ f hy).mono fun d => d.symm)

lemma hem_mid : hem c + 1 ≤ mid c := by budget c [] [hem]

lemma hem_bound : ((hem c + 1 : ℕ) : ℝ) ≤ auxOrder c := by budget c [] [hem, auxOrder]

lemma axis_axis (hs : GoodSlow G S) (t : ℋ ℝ) : Ev (S.axis t = X.cons t focus) := by
  evt [hs.sound] with g; rw [← g.center]; rfl

lemma Good.paid (h : B.Good) : ((hem c + 1 : ℕ) : ℝ) ≤ Source.m B.b - 1 := by
  budget c [h.m_range.1] [hem]

lemma Good.after (h : B.Good) : 0 ≤ Source.m B.b - 1 :=
  (Nat.cast_nonneg _).trans h.paid

lemma Good.aligned_first (h : B.Good) (hc : Clear B.G B.b B.D B.p) (i : Fin 4) :
    WSmooth B.G B.D I 1 (Source.m B.b - 1) (pd i B.p.g ∘ B.p.phi) :=
  (h.aligned_pd h.after hc.smooth i).mono (Ev.all fun _ => trivial)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
