module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes

import OAI.MathematicalPhysics.NewtonianGravity.Two.Frame.Stage
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Frame

open Asymptotics Filter Metric FrmLin
open scoped ContDiff Topology FastNormed FrameCache FastBox Cache FastBoxCLM

set_option maxSynthPendingDepth 3

local instance (priority := 1001) : FastBox FrmLin := inferInstance
local instance (priority := 1001) : FastBox Frm := inferInstance

/-! ## Two frame calculations -/

open ContinuousLinearMap in
def cut : (Z →L[ℝ] Port 3) →L[ℝ] Center 3 →L[ℝ] Center 3 :=
  (Cross.pickBlock 3).comp ((compL ℝ _ _ _).flip (inr ..))

variable {T : Setup} {k : ℕ}

lemma cut_deriv {F : Passage} {x : Z} (h : DifferentiableAt ℝ (evalZ F) x) :
    cut (fderiv ℝ (evalZ F) x) = (F x.1).block x.2 := by
  have eq := (h.hasFDerivAt.comp (f := fun p => (x.1, p)) x.2
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv
  exact congrArg (Cross.pickBlock 3) eq.symm

section
variable {p : Frm} {u : ℝ} {F G : Passage}

lemma send_sub (h : DifferentiableAt ℝ (evalZ F) (atFrame u p))
    (h' : DifferentiableAt ℝ (evalZ G) (atFrame u p)) :
    send F u p - send G u p =
      let x := atFrame u p
      let e := fun z => evalZ F z - evalZ G z
      ((e x).1.1, restrict (cut (fderiv ℝ e x)) * p.2) := by
  dsimp only
  rw [fderiv_fun_sub h h', map_sub, cut_deriv h, cut_deriv h', map_sub, sub_mul]
  rfl

def eastNorth (v : Center 3) : Z := (0, v, 0)

lemma send_vector (h : T.Scaled F (𝓝 (atFrame u p))) (v : Center 3) :
    (fderiv ℝ (evalZ F) (atFrame u p) (eastNorth (full p.2 v))).1 = full (send F u p).2 v := by
  have d : DifferentiableAt ℝ (evalZ F) (atFrame u p) :=
    h.contDiffAt.differentiableAt (by simp)
  change cut _ _ = full (restrict ((F u).block (p.pt 0)) * p.2) v
  rw [cut_deriv d, full_mul]
  have hd : IsDiag ((F u).block (p.pt 0)) := (h.passes.diag rfl).1
  rw [hd]
  rfl

end

/-! ## Frame error -/

open Trial

def Trial.formal (i : Trial) : Passage := fun u => (i.F u).dial (i.G u) 0
def Trial.err (T : Setup) (i : Trial) (z : Z) : Port 3 :=
  evalZ (i.H T) z - evalZ i.formal z

section
variable {δ M : ℝ} {i : Trial}

lemma Trial.Ready.scaled_G (t : Ready T k δ M i) (hd : 0 < δ) :
    T.Scaled i.G (𝓝 i.y) :=
  t.macroPass.scaled.mono (nhds_le_nhdsSet (mem_closedBall_self hd.le))

lemma Trial.Ready.formal_send (t : Ready T k δ M i) (hd : 0 < δ) :
    send i.formal i.u i.p = i.g := by
  have e : i.y = i.rhs (free x i) :=
    Prod.ext rfl (Prod.ext (base_send t.stage.localPass) rfl)
  have f₁ := t.stage.localPass.passes
  have g₀ := t.scaled_G hd
  rw [e] at g₀
  have g₁ := g₀.passes
  exact Cross.push_dial (r := i.p) (w := 0) (b := 0)
    f₁.planarAt g₁.planarAt f₁.diff g₁.diff

end

namespace Trials

variable {δ M : ℝ} {l : Filter Trial} (h : Trials T k δ M l)
include h

lemma local_H : ∀ᶠ i in l, T.Scaled (i.H T) (𝓝 i.x) :=
  (h.scaled zero_lt_one).mono fun _ s =>
    s.mono (nhds_le_nhdsSet (mem_closedBall_self (by rw [zero_mul])))

lemma est_err : CEst 1 l x r (err T) (fun i => i.B * i.d / i.r) := by
  have e : CMov 1 l x r (fun _ z => (z, (0 : ℝ))) r :=
    (CMov.id h.rpos).prodMk (CMov.const h.rpos _)
  have v : CEst 1 l x r (fun i z => i.pair T z - (z, 0)) d :=
    ((CEst.zero (F := Z) h.rpos).prodMk ((h.est_c (on_x l)).of_le h.one)).congr
      (Eventually.of_forall fun _ => Prod.ext (sub_self _) (sub_zero _))
  exact CMov.comp_sub (a := pair T) ((h.est_free (on_x l)).1.mov.of_le h.two)
    e v h.tiny le_rfl

lemma dest_eq : ∀ᶠ i in l, i.dest T - i.g =
    ((i.err T i.x).1.1, restrict (cut (fderiv ℝ (i.err T) i.x)) * i.p.2) := by
  filter_upwards [h.ready, h.local_H, h.est_err.jet.contDiffAt] with i t s e
  have d : DifferentiableAt ℝ (evalZ (i.H T)) i.x := s.contDiffAt.differentiableAt (by simp)
  have d' : DifferentiableAt ℝ (evalZ i.formal) i.x :=
    (d.sub (e.differentiableAt (by simp))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (sub_sub_cancel ..).symm)
  rw [← t.formal_send h.pos]
  exact send_sub (u := i.u) (p := i.p) d d'

lemma dest_err :
    (fun i => i.dest T - i.g) =O[l] (fun i => i.B * i.d / i.r / i.r) := by
  growth [h.dest_eq, h.est_err.isBigO,
    (h.est_err.fderiv (j := 0) le_rfl).isBigO, h.pok, h.rzero, h.rpos]

lemma dest_width :
    (fun i => i.dest T - i.g) =O[l] (fun i => i.b ^ (2 : ℕ)) := by
  apply h.dest_err.trans
  unfold d
  growth [h.rB, h.τzero, h.rb]

lemma macro_error :
    (fun i => i.g - i.q) =o[l] (fun i => i.τ ^ (22 : ℕ)) := by
  have s : ∀ᶠ i in l, dist i.g i.q ≤ δ⁻¹ * (i.τ ^ (9 : ℕ)) ^ (5/2 : ℝ) :=
    h.ready.mono fun _ t => t.macroPass.error
  growth [s, h.τzero]

lemma dest_ok : dest T =O[l] (fun _ => (1 : ℝ)) := by
  growth [h.dest_width, h.macro_error, h.qok, h.bzero, h.τzero]

lemma error : ∀ᶠ i in l, dist (i.dest T) i.q ≤ i.τ ^ (22 : ℕ) := by
  have e : (fun i => i.dest T - i.g) =o[l] (fun i => i.τ ^ (22 : ℕ)) := by
    have h₁ := h.dest_err
    unfold d at h₁
    growth [h₁, h.rB, h.rzero, h.τzero]
  growth [e, h.macro_error, fun i : Trial => sub_add_sub_cancel (i.dest T) i.g i.q, τpos]

end Trials

/-! ## Taylor estimate on a probe -/

section

variable {x : Z} {v : Z → Z} {s : ℝ} (h : Probe k x s v)

namespace Probe

include h

lemma bound : CBound k (fun w => v w - x) 0 s := h

lemma mono {t : ℝ} (ht : s ≤ t) : Probe k x t v := h.bound.mono ht

lemma variation : CBound k (fun w => v w - v 0) 0 s := by
  simpa only [sub_sub_sub_cancel_right] using h.bound.sub_center

lemma mem : v 0 ∈ closedBall x s :=
  mem_closedBall.mpr ((dist_eq_norm ..).trans_le h.bound.norm_le)

lemma eval {F : Passage} {A : ℝ} (hg : CBound k (evalZ F) (v 0) A) (hs : s ≤ 1) :
    CBound k (fun w => evalZ F (v w)) 0 (k.factorial * A) :=
  (hg.comp' h.variation).mono (by rw [max_eq_left hs, one_pow, mul_one])

lemma quad {F : Passage} {A : ℝ}
    (hg : ∀ z ∈ closedBall x s, CBound (k+2) (evalZ F) z A) (hs : s ≤ 1) :
    CBound k (fun w => evalZ F (v w) - evalZ F x -
      fderiv ℝ (evalZ F) x (v w - x)) 0 (2 ^ k * lipCoeff k 1 * A * s ^ (2 : ℕ)) :=
  CBound.comp_sub_quad (b := fun _ => x)
    (fun _ hz => hg _ ((convex_closedBall ..).segment_subset h.mem
      (mem_closedBall_self h.bound.nonneg) hz))
    (h.variation.mono hs) (by rw [sub_self]; exact CBound.zero.mono zero_le_one) h.bound

end Probe
end

section

def size (p : Frm) (b r : ℝ) : ℝ := max (‖full p.2‖ * b) r

/-- Transport cost beyond the input bound `b`. -/
def overhead (k : ℕ) (A s r b : ℝ) (g t : Frm) : ℝ :=
  ‖full (adj t.2)‖ *
    (2 ^ k * lipCoeff k 1 * A * s ^ (2 : ℕ) + A * r +
      ‖full (t.2 - g.2)‖ * b + ‖base t - base g‖)

variable {F : Passage} {p t : Frm} {u : ℝ}

/-- The exact part of the transport calculation: in the new frame, isolate the term
which is the incoming center coordinate (`ξ`); it passes through unchanged. -/
lemma transport_eq (hf : T.Scaled F (𝓝 (atFrame u p))) (hp : p.Good)
    (ht : t.Good) (z : Z) :
    let g := send F u p
    let ξ := read p z.2.1
    let x := atFrame u p
    let D := fderiv ℝ (evalZ F) x
    let v := z - x
    read t (evalZ F z).1 = ξ + full (adj t.2) (
      (evalZ F z - evalZ F x - D v).1 + (D (v.1, 0, v.2.2)).1 -
        full (t.2 - g.2) ξ - (base t - base g)) := by
  intro g ξ x D v
  have split : (v.1, (0:Center 3), v.2.2) = v - eastNorth (full p.2 ξ) :=
    (Prod.ext (sub_zero _) (Prod.ext (by
      change z.2.1 - base p - full p.2 (read p z.2.1) = 0
      rw [unread hp, sub_self]) (sub_zero _))).symm
  have hg : base g = (evalZ F x).1 := base_send hf
  have hD : (D (eastNorth (full p.2 ξ))).1 = full g.2 ξ := send_vector hf _
  have hid : full (adj t.2) (full t.2 ξ) = ξ := by
    change (full (adj t.2) * full t.2) ξ = _
    rw [← full_mul, FrmLin.Good.adj_mul ht, full_one]
    rfl
  rw [split, hg, show D (v - eastNorth (full p.2 ξ)) = _ from map_sub D _ _, map_sub full]
  simp only [Prod.fst_sub, hD, sub_apply]
  rw [sub_add_sub_cancel, sub_sub_sub_cancel_right]
  rw [sub_right_comm, sub_sub_sub_cancel_right, map_sub, hid, add_sub_cancel]
  rfl

/-- Transport using a corrector bounded in a fixed neighborhood. -/
lemma transport {v : Z → Z} {A r b : ℝ}
    (hf : T.Scaled F (𝓝 (atFrame u p))) (hp : p.Good) (ht : t.Good)
    (hb : ∀ z ∈ closedBall (atFrame u p) (size p b r), CBound (k+2) (evalZ F) z A)
    (hs : size p b r ≤ 1)
    (h₁ : CBound k (fun w => (v w).1 - u) 0 r)
    (h₂ : CBound k (fun w => (v w).2.2 - 0) 0 r)
    (hc : CBound k (fun w => read p (v w).2.1) 0 b) :
    CBound k (fun w => read t (evalZ F (v w)).1) 0
      (b + overhead k A (size p b r) r b (send F u p) t) ∧
    CBound k (fun w => evalZ F (v w)) 0 (k.factorial * A) := by
  let x := atFrame u p
  let D := fderiv ℝ (evalZ F) x
  let s := size p b r
  have hP : Probe k x s v := by
    have hw : CBound k (fun w => (v w).2.1 - base p) 0 (‖full p.2‖ * b) :=
      (hc.clm _).congr (Eventually.of_forall fun _ => (unread hp _).symm)
    exact (h₁.prodMk (hw.prodMk h₂)).mono (max_le (le_max_right ..) le_rfl)
  refine ⟨?_, hP.eval ((hb _ hP.mem).of_le (by omega)) hs⟩
  have hD : ‖D‖ ≤ A :=
    (hb _ (mem_closedBall_self hP.bound.nonneg)).norm_fderiv_le (by omega)
  have hv : CBound k (fun w => ((v w - x).1, (0 : Center 3), (v w - x).2.2)) 0 r :=
    (h₁.prodMk (CBound.zero.prodMk h₂)).mono (max_le le_rfl (max_le h₁.nonneg le_rfl))
  have e₁ := (hP.quad hb hs).fst
  have e₂ := (hv.clm D).fst.mono (mul_le_mul_of_nonneg_right hD h₁.nonneg)
  let g := send F u p
  have e₃ := hc.clm (full (t.2 - g.2))
  have e₄ := ((e₁.add e₂).sub e₃).sub (CBound.const (base t - base g))
  exact (hc.add (e₄.clm (full (adj t.2)))).congr
    (Eventually.of_forall fun w => transport_eq hf hp ht (v w))

end

/-! ## Propagating tests through the junction -/

def Trial.charge (T : Setup) (k : ℕ) (δ : ℝ) (i : Trial) : ℝ :=
  overhead k δ⁻¹ (size i.f i.b i.r) i.r i.b i.g (i.dest T)

lemma Trial.Ready.test {i : Trial} {δ M ρ w : ℝ} (t : Ready T k δ M i)
    (hd : 0 < δ) (hr : ρ ≤ i.r) (ht : (i.dest T).Good)
    (hs : size i.f i.b i.r ≤ min 1 δ)
    (hb : i.b + i.charge T k δ ≤ w)
    (hp : k.factorial * δ⁻¹ ≤ i.B)
    (hc : ∀ v, Probe k i.x ρ v → CBound k (fun z => i.c T (v z)) 0 i.r) :
    Tests k i.x ρ w i.B (i.dest T) (i.H T) := by
  intro v hv
  let l (z : Z) := lhs (i.pair T (v z))
  let r (z : Z) := i.rhs (i.pair T (v z))
  have hc' : CBound k (fun z => i.c T (v z) - 0) 0 i.r :=
    (hc v hv).congr (Eventually.of_forall fun _ => sub_zero _)
  have h := (hv.mono hr).bound
  have hl : Probe k i.x i.r l :=
    (h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk hc'))).mono
      (by rw [max_self, max_self, max_self])
  have hr₂ : CBound k (fun z => (r z).2.2 - 0) 0 i.r :=
    (hc'.prodMk h.snd.snd.snd).mono (by rw [max_self])
  obtain ⟨left, left'⟩ := t.stage.test l hl
  obtain ⟨right, right'⟩ := transport (v := r) (p := i.f) (t.scaled_G hd)
    (t.stage.good t.good) ht
    (fun _ hz => t.macroPass.bound _
      (closedBall_subset_closedBall (le_min_iff.mp hs).2 hz))
    (le_min_iff.mp hs).1 h.fst hr₂ left
  exact ⟨right.mono hb, (left'.fst.prodMk right'.snd.snd).mono (max_le le_rfl hp)⟩

namespace Trials

variable {δ M : ℝ} {l : Filter Trial} (h : Trials T k δ M l)
include h

lemma size_cost : (fun i => size i.f i.b i.r) =O[l] b := by
  unfold size
  growth [h.fok, h.rb, h.bzero]

lemma charge_cost : charge T k δ =o[l] b := by
  unfold charge overhead base
  have w : (fun i => (((i.dest T).1 - i.g.1), ((i.dest T).2 - i.g.2))) =O[l]
      (fun i => i.b ^ (2 : ℕ)) := h.dest_width
  growth [w, h.dest_ok, h.size_cost, h.rb, h.bzero]

lemma small_on_probe {θ : ℝ} (h₀ : 0 ≤ θ) (hθ : θ < 1) :
    ∀ᶠ i in l, ∀ v, Probe k i.x (θ * i.r) v →
      CBound k (fun z => i.c T (v z)) 0 i.r := by
  apply uniform
  · exact h.rpos.mono fun _ hr => ⟨_, probe (mem_closedBall_self
      (mul_nonneg h₀ hr.le))⟩
  intro v hv
  have hz : On l (fun i => v i 0) := ⟨θ, hθ, hv.mono fun _ hi => hi.mem⟩
  obtain ⟨D, -, hd⟩ := (h.est_c hz).jet.bound
  have cost : ∀ᶠ i in l, k.factorial * (D * |i.d|) ≤ i.r := by
    growth [h.tiny, h.rpos]
  filter_upwards [hv, h.rpos, hd, cost] with i hi hr he hc
  have t := hi.mono (mul_le_of_le_one_left hr.le hθ.le)
  exact (cScaled_one.mp (he.comp' (cScaled_one.mpr t.variation) hr)).mono hc

lemma tests_next {θ μ : ℝ} (h₀ : 0 ≤ θ) (hθ : θ < 1) (hμ : 1 < μ) :
    ∀ᶠ i in l, Tests k i.x (θ * i.r) (μ * i.b) i.B (i.dest T) (i.H T) := by
  have s : ∀ᶠ i in l, size i.f i.b i.r ≤ min 1 δ := by
    growth [h.size_cost, h.bzero, h.pos]
  have b : ∀ᶠ i in l, i.charge T k δ ≤ (μ - 1) * i.b := by
    growth [h.charge_cost, h.bpos, sub_pos.mpr hμ]
  have p := h.Btop.eventually (eventually_ge_atTop (k.factorial * δ⁻¹))
  filter_upwards [h.ready, h.rpos, h.local_H, s, b, p, h.small_on_probe h₀ hθ]
    with i t hr ht hs hb hp hc
  exact t.test h.pos (mul_le_of_le_one_left hr.le hθ.le)
    (ht.passes.push t.good) hs (by est [hb]) hp hc

end Trials

/-! ## Doubling step -/

lemma radius_mul (B S μ : ℝ) : radius B (μ*S) = μ⁻¹ * radius B S := by
  unfold radius
  rw [mul_assoc, mul_inv]
lemma width_mul (B S μ : ℝ) : width B (μ*S) = μ * width B S := mul_div_assoc ..

lemma tick_two (L : ℝ) : tick (2*L) ^ (11 : ℕ) = tick L ^ (22 : ℕ) := by
  unfold tick
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  est

def Achieve (T : Setup) (k : ℕ) (B L S u : ℝ) (p q : Frm) : Prop :=
  ∃ F, Stage T k B L S u p F ∧ dist (send F u p) q ≤ tick L ^ (11 : ℕ)

lemma Trials.double {δ M μ : ℝ} {l : Filter Trial} (h : Trials T k δ M l) (hμ : 1 < μ) :
    ∀ᶠ i in l, Achieve T k i.B (2*i.L) (μ*i.S) i.u i.p i.q := by
  have h₀ : 0 < μ⁻¹ := inv_pos.mpr (zero_lt_one.trans hμ)
  have h₁ : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have rt : ∀ᶠ i in l, ∀ z ∈ closedBall i.x (μ⁻¹ * i.r),
      |Real.log (transitZ (i.H T) z) + 25.5 * (2 * i.L)| ≤ i.B * Real.sqrt (2 * i.L) :=
    uniform (h.rpos.mono fun _ hr => ⟨_, mem_closedBall_self (mul_pos h₀ hr).le⟩)
      (fun _ hz => h.rate ⟨_, h₁, hz⟩)
  filter_upwards [h.rpos, h.scaled h₁, h.tests_next h₀.le h₁ hμ, rt, h.error] with i hr s t rt e
  exact ⟨i.H T,
    { pos := by rw [radius_mul]; exact mul_pos h₀ hr
      scaled := by rw [radius_mul]; exact s
      test := by rw [radius_mul, width_mul]; exact t
      rate := by rw [radius_mul]; exact rt },
    by rw [tick_two]; exact e⟩

lemma step_trial (ht : T.Good) (hk : 2 ≤ k) {δ μ : ℝ} (hd : 0 < δ)
    (M : ℝ) (hμ : 1 < μ) :
    ∃ D, ∀ i : Trial, D ≤ i.L → D ≤ i.B → Ready T k δ M i →
      Achieve T k i.B (2*i.L) (μ*i.S) i.u i.p i.q := by
  let m (i : Trial) := min i.L i.B
  let l := comap m atTop ⊓ 𝓟 {i | Ready T k δ M i}
  have w : Tendsto m l atTop := tendsto_comap.mono_left inf_le_left
  have h : Trials T k δ M l :=
    ⟨ht, hk, hd,
      tendsto_atTop_mono (fun _ => min_le_left ..) w,
      tendsto_atTop_mono (fun _ => min_le_right ..) w,
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi)⟩
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    (eventually_comap.mp (eventually_inf_principal.mp (h.double hμ)))
  exact ⟨D, fun i hi hb => hD _ (le_min hi hb) i rfl⟩

/-! ## Apply qualitative and macro steering -/

structure Available (T : Setup) (R : ℝ) (s : Set ℝ) : Prop where
  compact : IsCompact s
  start : ∀ u ∈ s, ∀ p : Frm, p.Good → ‖p.1‖ ≤ R → ∀ q : Frm, q.Good → ‖q.1‖ ≤ R →
    ∀ ε : ℝ, 0 < ε → ∃ F, T.Scaled F (𝓝 (atFrame u p)) ∧ dist (send F u p) q < ε
  correction : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ s, ∀ q ∈ Frm.ballSet R 2, ∀ a ∈ Set.Ioo (0 : ℝ) δ,
      ∃ p₀ ∈ Frm.ballSet R 2, ∀ p : Frm, p.Good → dist p p₀ ≤ δ * a →
        ∃ F, Correct T k δ a u p q F

lemma available {R : ℝ} (hq : Qual T R) (hm : Macro T R) :
    ∃ s ∈ 𝓝 1, Available T R s := by
  obtain ⟨t, ht, h⟩ := hm
  obtain ⟨s, ⟨hs, hc⟩, sub⟩ := (compact_basis_nhds _).mem_iff.mp (inter_mem hq ht)
  refine ⟨s, hs, hc, fun _ hu => (sub hu).1, ?_⟩
  exact fun k =>
    let ⟨δ, hd, ha⟩ := h k
    ⟨δ, hd, fun _ hu => ha _ (sub hu).2⟩

lemma norm_ballSet {R M : ℝ} {p : Frm} (hp : p ∈ Frm.ballSet R M) : ‖p‖ ≤ max R M :=
  Prod.norm_def p ▸ max_le_max hp.2.1 hp.2.2

/-! ## Starting at finite precision -/

lemma tests_fixed {F : Passage} {u r b B A : ℝ} {p : Frm}
    (hf : T.Scaled F (𝓝 (atFrame u p)))
    (h : ∀ z ∈ closedBall (atFrame u p) r, CBound (k+1) (evalZ F) z A)
    (hr : r ≤ 1) (hB : k.factorial * A ≤ B)
    (hb : ‖full (adj (send F u p).2)‖ * (lipCoeff k 1 * A * r) ≤ b) :
    Tests k (atFrame u p) r b B (send F u p) F := by
  intro v hv
  refine ⟨?_, (hv.eval ((h _ hv.mem).of_le (by omega)) hr).snd.mono hB⟩
  have w : CBound k (fun z => evalZ F (v z) - evalZ F (atFrame u p)) 0
      (lipCoeff k 1 * A * r) :=
    CBound.comp_sub (b := fun _ => atFrame u p)
      (fun _ hz => h _ ((convex_closedBall ..).segment_subset hv.mem
        (mem_closedBall_self hv.bound.nonneg) hz))
      (hv.variation.mono hr) (by rw [sub_self]; exact CBound.zero.mono zero_le_one)
      hv.bound
  unfold read
  rw [base_send hf]
  exact (w.fst.clm _).mono hb

section

variable {ι : Type} {l : Filter ι} {u : ι → ℝ} {p q : ι → Frm}
  {u' : ℝ} {p' q' : Frm}

lemma tendsto_atFrame (hu : Tendsto u l (𝓝 u')) (hp : Tendsto p l (𝓝 p')) :
    Tendsto (fun i => atFrame (u i) (p i)) l (𝓝 (atFrame u' p')) :=
  hu.prodMk_nhds ((hp.fst_nhds.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)

lemma tendsto_send {F : Passage} (hf : T.Scaled F (𝓝 (atFrame u' p')))
    (hu : Tendsto u l (𝓝 u')) (hp : Tendsto p l (𝓝 p')) :
    Tendsto (fun i => send F (u i) (p i)) l (𝓝 (send F u' p')) := by
  have w := tendsto_atFrame hu hp
  have t := hf.contDiffAt
  have tg := (Cross.contDiffAt_block_joint t (m := ∞) (by simp)).continuousAt
  exact (t.continuousAt.tendsto.comp w).fst_nhds.fst_nhds.prodMk_nhds
    ((restrict.continuous.continuousAt.tendsto.comp (tg.tendsto.comp w)).mul hp.snd_nhds)

lemma log_cont {F : Passage} {x : Z} (hf : T.Scaled F (𝓝 x)) :
    ContinuousAt (fun z => Real.log (transitZ F z)) x :=
  (Cross.contDiffAt_transit_joint hf.contDiffAt (m := ∞)
    (by simp)).continuousAt.log hf.passes.transit_ne

lemma patch_shrink {x : ι → Z} {x' : Z} {r : ι → ℝ} {s : Set Z}
    (hs : s ∈ 𝓝 x') (hx : Tendsto x l (𝓝 x')) (hr : Tendsto r l (𝓝 0)) :
    ∀ᶠ i in l, s ∈ 𝓝ˢ (closedBall (x i) (r i)) := by
  obtain ⟨d, hd, sub⟩ := Metric.mem_nhds_iff.mp hs
  have w : ∀ᶠ i in l, r i + dist (x i) x' < d := by growth [hx, hr, hd]
  exact w.mono fun i hi => mem_of_superset
    (isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball' hi)) sub

lemma init_local {F : Passage} {B L : ι → ℝ} {L' : ℝ} (α : ℝ)
    (hf : T.Scaled F (𝓝 (atFrame u' p')))
    (he : dist (send F u' p') q' < tick L' ^ (11 : ℕ))
    (hu : Tendsto u l (𝓝 u')) (hp : Tendsto p l (𝓝 p')) (hq : Tendsto q l (𝓝 q'))
    (hB : Tendsto B l atTop) (hL : Tendsto L l (𝓝 L')) (h : 0 < L') :
    ∀ᶠ i in l, Achieve T k (B i) (L i) (L i ^ α) (u i) (p i) (q i) := by
  let r := fun i => radius (B i) (L i ^ α)
  have s := hL.rpow_const (p := α) (Or.inl h.ne')
  have s' := Real.rpow_pos_of_pos h α
  have rpos : ∀ᶠ i in l, 0 < r i := by unfold r radius; growth [s, s', hB]
  have rz : Tendsto r l (𝓝 0) := by unfold r radius; growth [s, s', hB]
  have out := tendsto_send hf hu hp
  have prec := (out.dist hq).eventually_lt (((hL.neg.div_const 10).rexp).pow 11) he
  obtain ⟨t, ht, hs⟩ := hf.exists_principal
  obtain ⟨A, hA⟩ : ∃ A, ∀ᶠ z in 𝓝 (atFrame u' p'), CBound (k+1) (evalZ F) z A := by
    have a : ContDiffAt ℝ ↑(k+1:ℕ) (evalZ F) (atFrame u' p') :=
      hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    exact ⟨_, (cBound_jNorm a).eventually (lt_add_one _)⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ z in 𝓝 (atFrame u' p'), |Real.log (transitZ F z)| < C :=
    ⟨_, (log_cont hf).abs.eventually (gt_mem_nhds (lt_add_one _))⟩
  have budget : ∀ᶠ i in l, C + |25.5 * L i| ≤ B i * Real.sqrt (L i) := by
    growth [hB, hL, h]
  have width_ok : ∀ᶠ i in l, ‖full (adj (send F (u i) (p i)).2)‖ *
      (lipCoeff k 1 * A * r i) ≤ width (B i) (L i ^ α) := by
    unfold r radius width
    growth [out, hB, s, s']
  have x := tendsto_atFrame hu hp
  filter_upwards [rpos, rz.eventually (ge_mem_nhds zero_lt_one),
    patch_shrink ht x rz, patch_shrink hA x rz, patch_shrink hC x rz, budget, width_ok,
    hB.eventually (eventually_ge_atTop (k.factorial * A)), prec]
    with i hr hr' t a c hrate hb cost e
  have scaled := hs.mono (le_principal_iff.mpr t)
  refine ⟨F, ⟨hr, scaled,
    tests_fixed (scaled.mono (nhds_le_nhdsSet (mem_closedBall_self hr.le)))
      (fun _ hz => subset_of_mem_nhdsSet a hz) hr' cost hb, ?_⟩, e.le⟩
  intro z hz
  have w : |Real.log (transitZ F z)| < C := subset_of_mem_nhdsSet c hz
  exact (abs_add_le ..).trans ((add_le_add_left w.le _).trans hrate)

end

def Reach (T : Setup) (R : ℝ) (s : Set ℝ) (k : ℕ) (M α B L : ℝ) : Prop :=
  ∀ u ∈ s, ∀ p ∈ Frm.ballSet R M, ∀ q ∈ Frm.ballSet R 2,
    Achieve T k B L (L ^ α) u p q

namespace Available

variable {R : ℝ} {s : Set ℝ} (a : Available T R s)
include a

lemma init (k : ℕ) (M α : ℝ) {D : ℝ} (hd : 0 < D) :
    ∀ᶠ B in atTop, ∀ L ∈ Set.Icc D (2*D), Reach T R s k M α B L := by
  let K := Set.Icc D (2*D) ×ˢ s ×ˢ Frm.ballSet R M ×ˢ Frm.ballSet R 2
  have hc : IsCompact K := isCompact_Icc.prod (a.compact.prod
    ((Frm.isCompact_ballSet ..).prod (Frm.isCompact_ballSet ..)))
  have w : ∀ᶠ i in 𝓝ˢ K ×ˢ atTop, Achieve T k i.2 i.1.1 (i.1.1 ^ α)
      i.1.2.1 i.1.2.2.1 i.1.2.2.2 := by
    apply hc.mem_nhdsSet_prod_of_forall
    intro x hx
    obtain ⟨hL, hu, p, q⟩ := hx
    obtain ⟨F, hf, he⟩ := a.start _ hu _ p.1 p.2.1 _ q.1 q.2.1
      (tick x.1 ^ (11 : ℕ)) (pow_pos (Real.exp_pos _) _)
    have t : Tendsto Prod.fst (𝓝 x ×ˢ (atTop : Filter ℝ)) (𝓝 x) := tendsto_fst
    have u := t.snd_nhds
    have v := u.snd_nhds
    exact init_local α hf he u.fst_nhds v.fst_nhds v.snd_nhds tendsto_snd t.fst_nhds
      (hd.trans_le hL.1)
  obtain ⟨_, p, _, q, t⟩ := eventually_prod_iff.mp w
  exact q.mono fun _ h B b u hu f hf g hg =>
    t (@subset_of_mem_nhdsSet _ _ _ _ p (B, u, f, g) ⟨b, hu, hf, hg⟩) h

/-! ## Reach induction -/

variable (ht : T.Good) (hk : 2 ≤ k) (M : ℝ) {α : ℝ} (hα : 0 < α)
include ht hk hα

lemma double : ∃ D : ℝ, 0 < D ∧
    ∀ L ≥ D, ∀ B ≥ D, L ^ α ≤ B → Reach T R s k M α B L →
      Reach T R s k M α B (2*L) := by
  obtain ⟨δ, hd, hw⟩ := a.correction (k+2)
  let A := max (max R M) (max R 2 + 1)
  have hμ := Real.one_lt_rpow (by est : (1 : ℝ) < 2) hα
  obtain ⟨D, hD⟩ := step_trial ht hk hd A hμ
  have costs : ∀ᶠ L in (atTop : Filter ℝ),
      tick L ^ (9 : ℕ) < δ ∧ tick L ^ (11 : ℕ) ≤ δ * tick L ^ (9 : ℕ) ∧
        tick L ^ (11 : ℕ) ≤ 1 := by unfold tick; growth [hd]
  obtain ⟨C, hC⟩ := eventually_atTop.mp costs
  refine ⟨max 1 (max C D), lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun L hl B hb hs hr u hu p hp q hq => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hl hb
  obtain ⟨small, tol, c⟩ := hC L hl.2.1
  obtain ⟨f, hf, w⟩ := hw _ hu _ hq _ ⟨pow_pos (Real.exp_pos _) _, small⟩
  obtain ⟨F, h, e⟩ := hr u hu p hp f hf
  obtain ⟨G, hg⟩ := w _ (h.good hp.1) (e.trans tol)
  have le : ‖send F u p‖ ≤ max R 2 + 1 :=
    (norm_le_insert' _ f).trans (add_le_add (norm_ballSet hf)
      ((dist_eq_norm ..).symm.trans_le (e.trans c)))
  rw [Real.mul_rpow (by est) (by est [hl.1])]
  exact hD ⟨L, B, L ^ α, u, p, q, F, G⟩ hl.2.2 hb.2.2
    ⟨⟨Real.one_le_rpow hl.1 hα.le, hs⟩, hp.1,
      ⟨(norm_ballSet hp).trans (le_max_left ..), le.trans (le_max_right ..),
        (norm_ballSet hq).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right ..))⟩,
      h, hg⟩

lemma reach : ∀ᶠ L in atTop, Reach T R s k M α (L ^ α) L := by
  obtain ⟨D, hd, step⟩ := a.double ht hk M hα
  have tend : Tendsto (fun L : ℝ => L ^ α) atTop atTop := by growth [hα]
  filter_upwards [eventually_ge_atTop D, tend.eventually (eventually_ge_atTop D),
    tend.eventually (a.init k M α hd)] with L hl hb base
  have go (n : ℕ) (x : ℝ) (h₁ : D ≤ x) (h₂ : x ≤ L) (h₃ : x ≤ n * D) :
      Reach T R s k M α (L ^ α) x := by
    induction n generalizing x with
    | zero =>
      exact (not_le_of_gt hd (h₁.trans (by simpa only [Nat.cast_zero, zero_mul] using h₃))).elim
    | succ n ih =>
      rw [Nat.cast_succ, add_mul] at h₃
      rcases le_total x (2*D) with h|h
      · exact base x ⟨h₁, h⟩
      · have p : D ≤ x/2 := by est [h]
        have q : x/2 ≤ L := by est [hd, h₁, h₂]
        rw [show x = 2 * (x/2) by est]
        exact step _ p _ hb (Real.rpow_le_rpow (hd.le.trans p) q hα.le)
          (ih _ p q (by est [h, h₃]))
  obtain ⟨n, hn⟩ := exists_nat_gt (L/D)
  exact go n _ hl le_rfl ((div_lt_iff₀ hd).mp hn).le

end Available


/-! ## Return to physical coordinates -/

def dilate (α : ℝ) : Port 3 →L[ℝ] Port 3 :=
  (α • ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.id ℝ _)

def shrink (T : Setup) : Z →L[ℝ] Z :=
  (ContinuousLinearMap.id ℝ _).prodMap (dilate T.σ⁻¹)

def physical (T : Setup) (F : Passage) : Passage :=
  fun u => (F u).rescale T.σ

/-- Request the target `q` with matrix frames reset to the identity. -/
def reset (T : Setup) (q p : Frm) : Frm :=
  (T.σ⁻¹ • p.1, p.2 * adj q.2)

lemma shrink_at (T : Setup) (q p : Frm) (u : ℝ) :
    shrink T (atFrame u p) = atFrame u (reset T q p) :=
  Prod.ext rfl (Prod.ext (Prod.ext rfl (smul_zero _)) rfl)

def requestCap (M : ℝ) := M * (‖adj‖ * M)

lemma reset_ok {M R : ℝ} {p q : Frm}
    (ht : T.Good) (hr : T.r = R * T.σ)
    (hp : p ∈ Frm.ballSet T.r M) (hq : q ∈ Frm.ballSet T.r M) :
    reset T q p ∈ Frm.ballSet R (requestCap M) := by
  refine ⟨FrmLin.Good.mul hp.1 (FrmLin.Good.adj hq.1), ?_, ?_⟩
  · change ‖T.σ⁻¹ • p.1‖ ≤ R
    est [hp.2.1, hr, ht.σ_pos]
  · change ‖p.2 * adj q.2‖ ≤ M * (‖adj‖ * M)
    exact (norm_mul_le ..).trans (mul_le_mul hp.2.2
      ((adj.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hq.2.2 (norm_nonneg _)))
      (norm_nonneg _) ((norm_nonneg _).trans hp.2.2))

lemma reset_target {M R : ℝ} {q : Frm}
    (ht : T.Good) (hr : T.r = R * T.σ)
    (hq : q ∈ Frm.ballSet T.r M) :
    reset T q q ∈ Frm.ballSet R 2 :=
  have h := reset_ok ht hr hq hq
  ⟨h.1, h.2.1, by
    change ‖q.2 * adj q.2‖ ≤ 2
    rw [FrmLin.Good.mul_adj hq.1, norm_one]
    exact one_le_two⟩

def undo (T : Setup) (q p : Frm) : Frm :=
  (T.σ • p.1, p.2 * q.2)

lemma undo_reset (ht : T.Good) (p : Frm) {q : Frm} (hq : q.Good) :
    undo T q (reset T q p) = p :=
  Prod.ext (smul_inv_smul₀ ht.σ_pos.ne' _)
    ((mul_assoc p.2 (adj q.2) q.2).trans (by rw [FrmLin.Good.adj_mul hq, mul_one]))

lemma undo_bound (ht : T.Good) (f g : Frm) {q : Frm} {M : ℝ} (hq : ‖q.2‖ ≤ M) :
    dist (undo T q f) (undo T q g) ≤ max T.σ M * dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [Prod.norm_def, Prod.norm_def (f - g)]
  simp only [undo, Prod.fst_sub, Prod.snd_sub, ← smul_sub, ← sub_mul]
  rw [norm_smul, Real.norm_of_nonneg ht.σ_pos.le]
  have n := ht.σ_pos.le.trans (le_max_left _ M)
  refine max_le (mul_le_mul (le_max_left ..) (le_max_left ..) (norm_nonneg _) n) ?_
  exact (norm_mul_le ..).trans ((mul_comm ..).le.trans (mul_le_mul
    (hq.trans (le_max_right ..)) (le_max_right ..) (norm_nonneg _) n))

lemma send_physical {F : Passage} {p q : Frm} {u : ℝ}
    (ht : T.Good) (hq : q.Good)
    (hf : T.Scaled F (𝓝 (atFrame u (reset T q p)))) :
    send (physical T F) u p = undo T q (send F u (reset T q p)) := by
  have e : portScale T.σ⁻¹ (p.pt 0) = (reset T q p).pt 0 :=
    congrArg Prod.snd (shrink_at T q p u)
  have d : DifferentiableAt ℝ (F u) (portScale T.σ⁻¹ (p.pt 0)) := by
    rw [e]
    exact hf.passes.diff
  simp only [send, Cross.push, physical, undo, Cross.block_rescale ht.σ_pos.ne' d,
    Cross.rescale, e]
  refine Prod.ext rfl ?_
  change _ * p.2 = _ * (reset T q p).2 * q.2
  rw [mul_assoc, show (reset T q p).2 * q.2 = p.2 from
    congrArg Prod.snd (undo_reset ht p hq)]

def ceiling (R : ℝ) : ℝ :=
  let D := max R 2 + 1
  ‖full‖ * D + D

lemma stage_budget {B L u R : ℝ} {p q : Frm} {F : Passage}
    (h : Stage T k B L B u p F) (hp : p.Good)
    (hq : q ∈ Frm.ballSet R 2) (he : dist (send F u p) q ≤ 1)
    (hw : width B B ≤ 1) (hb : ceiling R ≤ B)
    {z : Z} (hz : z ∈ closedBall (atFrame u p) (radius B B)) :
    CScaled k (radius B B) (evalZ F) z B := by
  let f := send F u p
  let D := max R 2 + 1
  have norm : ‖f‖ ≤ D :=
    (norm_le_insert' _ q).trans (add_le_add (norm_ballSet hq)
      ((dist_eq_norm ..).symm.trans_le he))
  have h₁ : ‖base f‖ ≤ D := by
    rw [Prod.norm_def]
    exact max_le ((le_max_left ..).trans norm)
      ((norm_zero.trans_le (norm_nonneg _)).trans norm)
  have h₂ : ‖full f.2‖ ≤ ‖full‖ * D :=
    (full.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((le_max_right ..).trans norm) (norm_nonneg _))
  obtain ⟨c, p⟩ := h.test.scaled (h.good hp) h.pos hz
  have w := (mul_le_of_le_one_right (norm_nonneg _) hw).trans h₂
  have c' := (c.add (CScaled.const (base f))).mono ((add_le_add w h₁).trans hb)
  have both := (c'.prodMk p).mono (max_le le_rfl le_rfl)
  exact both.congr (Eventually.of_forall fun _ => Prod.ext (sub_add_cancel ..).symm rfl)

/-! ### Choosing exponents

Take `α` small, stage with `B = S = L^α`. Patch radius `L^(-5α)` in scaled
coordinates comfortably covers one of radius `t = L^(-6α)` in physical
coordinates; cost `O(L^α)` through `k` derivatives in `t` units.
-/

structure Slack (T : Setup) (k : ℕ) (M R ε L B t : ℝ) : Prop where
  precision : tick L ^ (11 : ℕ) ≤ 1
  err : max T.σ M * tick L ^ (11 : ℕ) ≤ Real.exp (-L)
  width_le : width B B ≤ 1
  cap : ceiling R ≤ B
  covers : L ^ (-ε) ≤ t
  pos : 0 < t
  small : t ≤ 1
  size : ‖shrink T‖ * t ≤ radius B B
  cost : ‖dilate T.σ‖ * B ≤ L ^ ε * t ^ k
  rate : B * Real.sqrt L ≤ ε * L

lemma has_slack (T : Setup) (k : ℕ) (M R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ L in atTop, ∃ t, Slack T k M R ε L (L ^ α) t := by
  obtain ⟨α, hα, h⟩ := exists_between (lt_min (show (0 : ℝ) < 1/2 by est)
    (show 0 < ε / (6 * (k + 1)) by est [he, Nat.cast_nonneg (α := ℝ) k]))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  refine ⟨α, hα, ?_⟩
  have kn := Nat.cast_nonneg (α := ℝ) k
  have h₃ : -ε < -6 * α := by est [h₂, hα, kn]
  have h₄ : α < ε + (-6 * α) * k := by est [h₂, hα, kn]
  have cost : ∀ᶠ L : ℝ in atTop,
      ‖dilate T.σ‖ * L ^ α ≤ L ^ (ε + (-6 * α) * k) := by growth [h₄]
  have ticke (L : ℝ) : Real.exp (-L) = tick L ^ (10 : ℕ) := by
    unfold tick
    rw [← Real.exp_nat_mul]
    congr 1
    est
  have a : ∀ᶠ L in atTop, tick L ^ (11 : ℕ) ≤ 1 ∧
      max T.σ M * tick L ^ (11 : ℕ) ≤ Real.exp (-L) := by
    simp_rw [ticke]
    unfold tick
    growth
  have b : ∀ᶠ L : ℝ in atTop, width (L ^ α) (L ^ α) ≤ 1 ∧ ceiling R ≤ L ^ α ∧
      ‖shrink T‖ * L ^ (-6 * α) ≤ radius (L ^ α) (L ^ α) := by
    unfold width radius
    growth [hα]
  have t : ∀ᶠ L : ℝ in atTop, L ^ (-ε) ≤ L ^ (-6 * α) ∧ L ^ (-6 * α) ≤ 1 ∧
      L ^ α * Real.sqrt L ≤ ε * L := by growth [hα, h₁, h₃, he]
  filter_upwards [cost, a, b, t, eventually_gt_atTop 0] with L hc p q w hl
  rw [Real.rpow_add hl, Real.rpow_mul_natCast hl.le] at hc
  exact ⟨_, p.1, p.2, q.1, q.2.1, w.1, Real.rpow_pos_of_pos hl _, w.2.1, q.2.2, hc, w.2.2⟩

lemma bound_of_scaled {f : Z → Port 3} {z : Z} {M A t : ℝ}
    (h : CScaled k t f z M) (hp : 0 < t) (ht : t ≤ 1) (hw : M ≤ A * t ^ k) :
    CBound k f z A := by
  refine ⟨h.contDiffAt, fun j hj => le_of_mul_le_mul_right ?_ (pow_pos hp k)⟩
  apply le_trans _ hw
  have w := h.bound j hj
  rw [abs_of_pos hp] at w
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le ht hj)
    (norm_nonneg _)).trans w

lemma steered {M R ε L B t u : ℝ} {p q : Frm} {m : ℕ} (hm : m ≤ k)
    (ht : T.Good) (hr : T.r = R * T.σ)
    (hp : p ∈ Frm.ballSet T.r M) (hq : q ∈ Frm.ballSet T.r M)
    (h : Achieve T k B L B u (reset T q p) (reset T q q))
    (s : Slack T k M R ε L B t) :
    ∃ F, Steered T m ε L u p q F := by
  obtain ⟨F, w, e⟩ := h
  have maps : Set.MapsTo (shrink T) (closedBall (atFrame u p) (L ^ (-ε)))
      (closedBall (atFrame u (reset T q p)) (radius B B)) := by
    intro z hz
    rw [mem_closedBall, ← shrink_at, dist_eq_norm, ← map_sub]
    apply le_trans _ s.size
    exact ((shrink T).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((dist_eq_norm ..).symm.trans_le
        ((mem_closedBall.mp hz).trans s.covers)) (norm_nonneg _))
  refine ⟨physical T F,
    w.scaled.rescale (one_mul _) ((shrink T).continuous.tendsto_nhdsSet maps), ?_, ?_, ?_⟩
  · change dist (send (physical T F) u p) q ≤ _
    rw [send_physical ht hq.1 w.localPass]
    exact calc
      _ = dist (undo T q (send F u (reset T q p))) (undo T q (reset T q q)) := by
        rw [undo_reset ht q hq.1]
      _ ≤ max T.σ M * tick L ^ (11 : ℕ) :=
        (undo_bound ht _ _ hq.2.2).trans (mul_le_mul_of_nonneg_left e
          (ht.σ_pos.le.trans (le_max_left ..)))
      _ ≤ _ := s.err
  · intro z hz
    have a := stage_budget w (reset_ok ht hr hp hq).1 (reset_target ht hr hq)
      (e.trans s.precision) s.width_le s.cap (maps hz)
    have b : CScaled k t (evalZ (physical T F)) z (‖dilate T.σ‖ * B) :=
      (a.comp_clm (s := t) (by rw [abs_of_pos s.pos, abs_of_pos w.pos]; exact s.size)).clm
        (dilate T.σ)
    exact (bound_of_scaled b s.pos s.small s.cost).of_le hm
  · intro z hz
    have pass := (w.scaled.mono (nhds_le_nhdsSet (maps hz))).passes
    have rate := w.rate _ (maps hz)
    have e' : ((physical T F) z.1).transit z.2 = transitZ F (shrink T z) :=
      Cross.transit_rescale pass.diff
    have ne : transitZ F (shrink T z) ≠ 0 := pass.transit_ne
    rw [e', ← Real.exp_log (abs_pos.mpr ne), Real.log_abs]
    exact ⟨Real.exp_le_exp.mpr (by est [s.rate, rate]),
      Real.exp_le_exp.mpr (by est [s.rate, rate])⟩

lemma conclusion {R : ℝ} (h : T.Good) (hr : T.r = R * T.σ)
    (hq : Qual T R) (hm : Macro T R) : CanSteer T := by
  obtain ⟨s, hs, a⟩ := available hq hm
  refine ⟨s, hs, fun m M ε he => ?_⟩
  obtain ⟨α, hα, w⟩ := has_slack T (max m 2) M R he
  filter_upwards [w, a.reach h (le_max_right m 2) (requestCap M) hα] with L hw r
  obtain ⟨_, t⟩ := hw
  intro u hu p hp q hq
  exact steered (le_max_left ..) h hr hp hq
    (r u hu _ (reset_ok h hr hp hq) _ (reset_target h hr hq)) t

end OAI.MathematicalPhysics.NewtonianGravity.Two.Frame

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Frame

public theorem canSteer {T : Setup} {R : ℝ} (h : T.Good) (hr : T.r = R * T.σ)
    (hq : Qual T R) (hm : Macro T R) : CanSteer T :=
  conclusion h hr hq hm

end OAI.MathematicalPhysics.NewtonianGravity.Two.Frame
