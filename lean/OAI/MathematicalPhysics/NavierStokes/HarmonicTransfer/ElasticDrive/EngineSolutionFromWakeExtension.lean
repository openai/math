module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
public import OAI.Analysis.AsymptoticField.AnalyticDisc.PowerSolve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Set
open scoped Pointwise FastPack

section

variable [Scale] [Challenge] [Reference]

/-- Inputs close enough to the reference. -/
def ticket : Set (Duo Input) :=
  {i | i - seedInput ∈ radius • inputBox}

theorem ticket_nearby : ticket ⊆ nearbyInput := fun _ hi =>
  box_input.smul_mono (by cost_le) hi

variable [FullOp] [DirectMap]

structure Extended (i : Duo Input) (r : Duo Rows) : Prop where
  close : r - seedRows ∈ precision • rowBox
  matched : Matched i r
  fixed : FullOp.step i r = r

/-- Can solve through the wake, staying close to the reference. -/
class Extension : Prop where
  solve : ∃ f, RigOn f ticket ∧ ∀ i ∈ ticket, Extended i (f i)

theorem Extended.nearby {i r} (h : Extended i r) : r ∈ nearbyRows :=
  box_row.smul_mono (by cost_le) h.close

variable [Capacity] [Rectification.Solver] [Demand]

/-- The run realizes the engine input determined by the request. -/
class Dispatched [Playbook] : Prop where
  input {q : Request} (hq : q.OK) (w) : (run q w).input = dispatch q w

end

theorem dry : WStep (ReferenceLaw CoreLaw CoreLocality DryOpLaw NarrowOnly) (: Extension) := by
  filter_upwards
  intros
  have h (w : World) : Direct false w.width := fun _ => w.fits NarrowOnly.eq
  constructor
  refine ⟨directRows false, (rig_directRows h).mono (ticket_nearby.trans nearbyInput.subset),
    fun i hi => ?_⟩
  have close : directRows false i - seedRows ∈ precision • rowBox := by
    have at_seed : directRows false seedInput = seedRows := by
      funext _
      exact congrArg State.rows ReferenceLaw.core.eq
    rw [← at_seed]
    exact directRows_bound h (by cost_le) (by cost_le) hi
  have hi' := ticket_nearby hi
  refine ⟨close, fun w => ?_, DryOpLaw.step_direct hi' (box_row.smul_mono (by cost_le) close)⟩
  have hw := (nearbyInput.subset hi').1 w
  have p := CoreLaw.solve (h w) hw
  have m := CoreLaw.solve (direct_mask _) hw
  exact (CoreLocality.front p.2 m.2 (p.1.trans m.1.symm)).rows

theorem assemble :
    WStep (Extension Rectification.AimLaw ReferenceLaw CoreLaw ElasticOpLaw)
      (Playbook Service SolvedLaw : Dispatched) := by
  filter_upwards
  intros
  obtain ⟨f, hf, he⟩ := Extension.solve
  let r := f ∘ dispatch
  have hi : MapsTo dispatch requestBox ticket := fun _ => dispatch_bound
  have hok {q} (hq : q ∈ requestBox) : Extended (dispatch q) (r q) := he _ (hi hq)
  let book : Playbook := ⟨fun q => form (dispatch q) (r q)⟩
  have hr : RigOn r requestBox := hf.comp rig_dispatch hi
  refine ⟨book, ⟨?_, ?_⟩, ⟨?_⟩, ⟨fun _ _ => rfl⟩⟩
  · have hh := rig_form.comp (rig_dispatch.prodMk hr)
      fun _ h => ⟨ticket_nearby (hi h), (hok h).nearby⟩
    exact hh
  · exact fun hq w => Rectification.AimLaw.feed (Request.OK.arg hq w)
  · rintro _ ⟨q, hq, rfl⟩
    have j := hok hq
    exact {
      input := box_input.smul_mono (by cost_le) (dispatch_bound hq)
      rows := j.close
      elastic := rfl
      fixed := j.fixed
      masked := form_match (ticket_nearby (hi hq)) j.nearby j.matched }

/-!
## Extending through the wake

Completion of the full Engine (wide case), assuming derivative gain of
the full step. See above for the reduction to extension.

We are perturbing the input to the reference solution. We can propagate
this change directly by the masked equations, resulting in a
perturbation of the moments. What remains is then purely in the waking
subspace. Restricted to this space we do an implicit function theorem:
unchanged derivative (the dependence on input and masked moments doesn't
matter), and coarse bounds in the wake suffice as all the delicate
through-front estimates come for free.
-/

namespace Extension
open PowerSolve

variable [Scale] [Challenge]

/-- The waking subspace of pairs of rows. -/
def V : Submodule 𝓡 (Duo Rows) := Submodule.pi univ (fun w => Rows.waking w.width)

theorem memV {x} : x ∈ V ↔ Waking x :=
  ⟨fun h w => h w (mem_univ w), fun h w _ => h w⟩

-- Input shifts `a`, wake rows `b`, allowed output loss `c`.
abbrev a : Set (Duo Input) := cpowN (-2e4) • inputBox
abbrev b : Set (Duo Rows) := reach • wakeBox
abbrev c : 𝓡 := cpowN 2e4

private theorem enter {x} (hx : x ∈ V) {s : 𝓡} (ne : s ≠ 0)
    (h : rowSize x ≤ ‖s‖ * Real.exp (-2e4)) :
    x ∈ s • b := by
  rw [b, smul_smul, mem_smul_set_iff_inv_smul_mem₀
    (mul_ne_zero ne (cpowN_pos _).ne')]
  apply Waking.mem_box ((memV.mp hx).smul _)
  rw [rowSize_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr
    (mul_ne_zero ne (cpowN_pos _).ne')), norm_mul, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (by cost_le) (norm_nonneg _))

theorem solid : Solid V b where
  toIsBox := box_wake.scale _
  sub := by
    rintro _ ⟨x, hx, rfl⟩
    exact memV.mpr ((Waking.of_box hx).smul _)
  thick := by
    have h : Continuous rowSize :=
      (continuous_apply _).norm.max duoDiffL.continuous.norm
    have g := h.comp V.subtypeL.continuous
    have h0 : rowSize 0 < ‖(1 : 𝓡)‖ * Real.exp (-2e4) := by
      simpa [rowSize, duoDiff] using Real.exp_pos (-2e4)
    filter_upwards [g.continuousAt (x := 0) |>.eventually (gt_mem_nhds h0)]
      with x hx using by simpa using enter x.property one_ne_zero hx.le

private theorem toRow {y} (hy : y ∈ b) : y ∈ reach • rowBox :=
  image_mono (show wakeBox ⊆ rowBox from fun _ h => h.1) hy

variable [Reference] [DirectMap]

/-- Add a shift to the reference input. -/
def feed (j : Duo Input) := seedInput + j

/-- Base rows: reference solution plus the *masked* change. -/
def start (j : Duo Input) :=
  seedRows + (directRows true (feed j) - directRows true seedInput)

section
variable [FullOp]

/-- Step for the wake-supported remainder. -/
def F (j) (y) :=
  FullOp.step (feed j) (start j + y) - start j

theorem F_ref (y) :
    F 0 y = FullOp.step seedInput (seedRows + y) - seedRows := by
  simp only [F, start, feed, add_zero, sub_self]

abbrev L := lineDeriv 𝓡 (F 0) 0

/-! ### Derivative gain -/

/-- Power estimate on waking directions, allowing an initial loss. -/
class WakeDecay : Prop where
  decay {x} (hx : x ∈ wakeBox) (n : ℕ) :
    rowSize (L^[n] x) ≤ Real.exp (1e5 - n * 0.002)

abbrev ratio : 𝓡 := cpowN (-0.002)
abbrev loss : 𝓡 := cpowN (-2e5)

private theorem power [WakeDecay] (hl : LinearOn V L) (n) :
    MapsTo (L^[n]) (loss • b) (ratio^n • b) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [(hl.iterate n).smul]
  have g := WakeDecay.decay (box_wake.smul_subset (by cost_le) hx) n
  have hv : L^[n] x ∈ V := (hl.iterate n).maps (solid.sub hx)
  apply enter (V.smul_mem _ hv) (pow_ne_zero _ (cpowN_pos _).ne')
  rw [rowSize_smul, norm_pow]
  apply (mul_le_mul_of_nonneg_left g (norm_nonneg _)).trans
  rw [loss, norm_cpowN, norm_cpowN, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only

end

/-! ### Admissibility for the full step -/

-- mem_setOf wrappers below: avoid expensive defeq in replay.
omit [DirectMap] in
private theorem near_feed {j} (hj : j ∈ a) : feed j ∈ nearbyInput := by
  refine Set.mem_ofPred.mpr ?_
  rw [feed, add_sub_cancel_left]
  exact box_input.smul_mono (by cost_le) hj

variable [Capacity] [Rectification.Solver] [Demand] [Elastic] [ReferenceLaw] [CoreLaw]

private theorem start_bound {j} {d θ : 𝓡} (hd : ‖d‖ < 1) (ht : ‖d‖ < ‖θ‖)
    (hj : j ∈ d • inputBox) :
    start j - seedRows ∈ θ • rowBox := by
  rw [start, add_sub_cancel_left]
  exact directRows_bound (fun _ => direct_mask _) hd ht
    (by simpa only [feed, add_sub_cancel_left])

private theorem near_start {j} (hj : j ∈ a) :
    start j - seedRows ∈ reach • rowBox :=
  start_bound (by cost_le) (by cost_le) hj

private theorem near {j} (hj : j ∈ a) {y} (hy : y ∈ b) :
    start j + y ∈ nearbyRows := by
  refine Set.mem_ofPred.mpr ?_
  rw [add_sub_right_comm]
  exact (box_row.scale _).add (near_start hj) (toRow hy)

private theorem rig_start : RigOn start a :=
  (RigOn.const _).add (((rig_directRows fun _ => direct_mask _).comp
    ((RigOn.const _).add RigOn.id)
    (fun _ hx => nearbyInput.subset (near_feed hx))).sub (.const _))

variable [CoreLocality]

private theorem matched_start (j) : Matched (feed j) (start j) := by
  intro w
  have h : (seedRows w).Match front (directRows true seedInput w) := (seed_match w).rows
  let x := directRows true (feed j) w - directRows true seedInput w
  change Rows.Match front _ (directRows true (feed j) w)
  simpa only [x, add_sub_cancel] using! h.add (Rows.Match.refl _ x)

private theorem matched (j) {y} (hy : y ∈ b) : Matched (feed j) (start j + y) := by
  intro w
  have vy := memV.mp (solid.sub hy)
  simpa only [add_zero] using! (matched_start j w).add (vy w).2

variable [FullOp] [WakeOpLaw]

theorem problem : Problem F a b V c where
  disk := (box_input.scale _).toIsDisk
  solid := solid
  zero := by rw [F_ref, add_zero, WakeOpLaw.seed, sub_self]
  rig := by
    let fst := (RigOn.id (s := a ×ˢ b)).fst
    have s := rig_start.comp fst (fun _ hx => hx.1)
    unfold F Function.uncurry
    exact (WakeOpLaw.rig.comp (((RigOn.const _).add fst).prodMk
      (s.add RigOn.id.snd)) (fun _ h => ⟨near_feed h.1, near h.1 h.2⟩)).sub s
  maps := by
    rintro ⟨j, y⟩ ⟨hj, hy⟩
    let z := FullOp.step (feed j) (start j + y)
    have h1 := near_feed hj
    have h2 := near hj hy
    obtain ⟨size, good⟩ := WakeOpLaw.maps h1 h2
    have matchz := WakeOpLaw.front h1 h2 (matched j hy)
    have hb := nearbyRows.subset (Set.mem_ofPred.mpr (near_start hj))
    simp only [Function.uncurry_apply_pair, F]
    change z - start j ∈ c • b
    apply enter (s := c) _ (cpowN_pos _).ne'
    · exact (rowSize_sub ..).trans (max_le (size.trans (by cost_le))
        ((rowSize_box hb).trans (by cost_le)))
    · rw [memV]
      intro w
      refine ⟨(Rows.test_good _).disk.sub (good w) (fun i => (hb.1 w i).good), ?_⟩
      simpa only [sub_self] using! (matchz w).sub (matched_start j w)

/-! ### Solution -/

-- Work in a much smaller correction box `ε • b`.
abbrev ε : 𝓡 := cpowN (-2e7)

theorem extend [WakeDecay] : Extension := by
  have ht : ‖ratio‖ < 1 := by cost_le
  have hs : ‖ε‖ < 1 := by cost_le
  have hq : ‖ε‖ < ‖ratio * loss / c‖ := by rw [norm_div, norm_mul]; cost_le
  obtain ⟨G, rig, law⟩ :=
    PowerSolve.solve problem (cpowN_pos _).ne' ht (power problem.linear) (cpowN_pos _).ne' hs hq
  let δ (i) := i - seedInput
  have m : MapsTo δ ticket (ε^2 • a) := by
    rw [a, smul_smul]
    exact fun _ hi => box_input.smul_mono (by cost_le) hi
  have r : RigOn δ ticket := RigOn.id.sub (.const _)
  have m' : MapsTo δ ticket a := fun _ hi => box_input.smul_mono (by cost_le) hi
  constructor
  refine ⟨_, (rig_start.comp r m').add (rig.comp r m), fun i hi => ?_⟩
  let j := δ i
  have e : feed j = i := add_sub_cancel ..
  obtain ⟨h, fix⟩ := law j (m hi)
  change Extended i (start j + G j)
  rw [← e]
  refine ⟨?_, matched j (solid.smul_subset hs.le h), ?_⟩
  · rw [add_sub_right_comm]
    have sub : b ⊆ rowBox := fun _ hy => box_row.smul_subset (by cost_le) (toRow hy)
    have inc : ε • b ⊆ ε • rowBox := image_mono sub
    exact (box_row.scale _).add
      (start_bound (d := radius) (by cost_le) (by cost_le) hi)
      (box_row.smul_mono (by cost_le) (inc h))
  · rw [F, sub_eq_iff_eq_add'] at fix
    exact fix

end Extension

theorem extend :
    WStep (ReferenceLaw CoreLaw CoreLocality WakeOpLaw Extension.WakeDecay) (: Extension) := by
  filter_upwards
  intros
  exact Extension.extend

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
