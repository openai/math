module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile.Rule
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# State estimates

How to keep scalars on the engine tape (Γ), and read them back.
Voiced signals and alignment.
The packed reference. The linear self rollback and its Neumann
approximate inverse.

Using decoder performance when the state is close to the reference
through cost 0.25ι (`Course`):

* Clearance for solutions of the update equation (through all orders),
  with no additive source.
* Leading properties of the reduced Picard step
  (`StepTest`): preserves cost 0.25ι, gets alignment to cost 0.4ι;
  two steps get this better cost also on send ticks, three steps
  everywhere.

Cf. Vj–Vk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile

set_option autoImplicit false
@[expose] public section
noncomputable section
section
open scoped FilterAll Ultra.Grow Ultra.LocalTactic Ultra.LocalTools Ultra.UPar

open CPU

open Ultra Param Cal CPU.Spec Leading
open Decoder (Slots)
open scoped ComplexConjugate Classical

attribute [local instance] hardware writer pacing hardwareOK writerOK pacingOK wireOK

variable [Press] [Device]

section
variable [Scale]

structure Sheet (f : Hy Tick) (p : Hy Printer) : Prop extends Phase f where
  pr : Ev (board.pr p)

structure Leaf (f : Hy Tick) (p : Hy Printer) : Prop where
  step : Step f
  pr : Ev (board.pr p)

variable {f : Hy Tick} {p : Hy Printer} {t : Hy Track} {y : Hy ℕ}

lemma Sheet.cell (h : Sheet f p) (ht : Ev (t ∈ Press.aut.tracks)) : Cell f p t :=
  h.toPhase.cell h.pr ht

lemma Cell.sheet (h : Cell f p t) : Sheet f p := ⟨h.phase, h.pr⟩

lemma Leaf.year (h : Leaf f p) : AliveYear f.y := h.step.year

lemma Leaf.sheet (h : Leaf f p) : Sheet f p := ⟨h.step.phase, h.pr⟩

lemma Leaf.next (h : Leaf f p) : Sheet f.succ p := ⟨h.step.succ, h.pr⟩

lemma Leaf.drive (h : Leaf f p) (ht : Ev (t ∈ Press.aut.tracks)) : Driver f (.s p t) :=
  (h.sheet.cell ht).driver h.step

lemma send_leaf (hy : AliveYear y) (hr : Ev (cal.stop = none)) (hp : Ev (board.pr p)) :
    Leaf (Tick.send y) p :=
  ⟨send_step hy hr, hp⟩

lemma land_sheet (hy : AliveYear y) (hr : Ev (cal.stop = none)) (hp : Ev (board.pr p)) :
    Sheet (Tick.land y) p :=
  ⟨land_phase hy hr, hp⟩

lemma Sheet.back (h : Sheet f p) {s : Hy ℤ} (hs : Ev (cal.Awake s ∧ s < f.t)) :
    Leaf ⟨f.y, s⟩ p :=
  ⟨⟨h.year, filter_all _ => (¡h.tick).back (¡hs).1 (¡hs).2⟩, h.pr⟩

lemma Sheet.prev (h : Sheet f p) (he : Ev (¬ cal.Lands f.t)) :
    ∃ g : Hy Tick, Leaf g p ∧ Ev (g.succ = f) := by
  refine ⟨⟨f.y, f.t - 1⟩, ⟨⟨h.year, filter_all _ => (¡h.tick).pred ¡he⟩, h.pr⟩, ?_⟩
  exact .of_forall (Tick.ext rfl (sub_add_cancel ..))

lemma Sheet.split [DeviceOK] (h : Sheet f p) :
    (∃ y : Hy ℕ, AliveYear y ∧ Ev (cal.stop = none) ∧ Ev (Tick.land (y+1) = f)) ∨
    (∃ g : Hy Tick, Leaf g p ∧ Ev (g.succ = f)) := by
  by_cases e : Ev (cal.Lands f.t)
  swap
  · exact .inr (h.prev (ev_not.mpr e))
  left
  refine ⟨f.y - 1, h.year.year_adj (.of_forall (by intro; omega)), e.mono And.left, ?_⟩
  filter_upwards [e, h.year.pos] with _ e he
  exact Tick.ext (Nat.sub_add_cancel he) e.2.symm

end

/-! ## Alignment algebra -/

def Same (f : Hy Tick) (p : Hy Printer) (x y : Hy Arr) :=
  ∀ t : Hy Track, Ev (t ∈ Press.aut.tracks) →
  ∀ s : Hy (Fin 4), Ev (f.pins (.s p t) x s = f.pins (.s p t) y s)

section
variable [Scale]
variable {c d : Hy ℝ} {x y : Hy Arr} {f : Hy Tick} {p : Hy Printer} {z w : Hy States}

/-- Scalar spectra of cost c. Here all tracks, not just valid ones. -/
def Volume (c : Hy ℝ) (z : Hy States) := ∀ t : Hy Track, Band c (z t)

section
omit [Press] [Device]

lemma Volume.zero : Volume c 0 := fun _ => .zero

lemma Volume.add [Band.Laws] (h : Volume c z) (j : Volume c w) : Volume c (z+w) :=
  fun t => (h t).add (j t)

lemma Volume.mono [Fact Scale.Ok] (h : Volume c z) (e : Ev (d ≤ c)) : Volume d z :=
  fun t => (h t).mono e

private lemma pool_neg {u : Hy Spec1} (h : Pool u) : Pool (-u) := by
  simpa only [neg_one_smul] using h.smul (c := -1) (by simp; ugrow [])

end

lemma Quiet.add [Band.Laws] (h : Quiet c x f p) (j : Quiet c y f p) : Quiet c (x+y) f p :=
  fun t ht s => (h t ht s).add (j t ht s)

lemma Quiet.mono [Fact Scale.Ok] (h : Quiet c x f p) (e : Ev (d ≤ c)) : Quiet d x f p :=
  fun t ht s => (h t ht s).mono e

lemma Quiet.congr (h : Quiet c x f p) (e : Same f p x y) : Quiet c y f p := by
  intro t ht s
  uswap h t ht s; exact e t ht s

variable [Pilot]

lemma Quiet.voiced [Fact Scale.Ok] (h : Quiet c x f p) (hc : Ev (0 ≤ c)) : Voiced c x f p 0 := by
  intro t ht s
  refine ⟨(h t ht s).mono hc, .zero, ?_, ?_⟩
  · exact fun _ => Slow.zero.calm
  · intro k hk q
    simpa only [Pi.zero_apply, mul_zero, sub_zero] using (h t ht s k hk).bound q

namespace Voiced

lemma unit (h : Voiced c x f p z) : Quiet 0 x f p :=
  fun t ht s => (h t ht s).unit

lemma congr (h : Voiced c x f p z) (e : Same f p x y) : Voiced c y f p z := by
  intro t ht s
  have a := h t ht s
  unfold Tone at a ⊢
  uswap a; exact e t ht s

lemma quiet (h : Voiced c x f p 0) : Quiet c x f p := by
  intro t ht s k hk
  refine { (h t ht s).unit k hk with bound := fun q => ?_ }
  simpa only [Pi.zero_apply, mul_zero, sub_zero] using (h t ht s).near k hk q

omit [Press] [Device] [Pilot] in
private lemma calm {u : Hy Spec1} {t : Hy Track} {s : Hy (Fin 4)}
    (e : Ev ((Label.s p t).aperture s = .I)) : Calm u := by
  obtain ⟨_, e⟩ := e.exists
  cases e

lemma neg (h : Voiced c x f p z) : Voiced c (-x) f p (-z) := by
  intro t ht s
  have j := h t ht s
  refine ⟨j.unit.neg, pool_neg j.pool, calm, fun k hk q => ?_⟩
  change ‖-f.pins (.s p t) x s k q - _ * -z t q‖ ≲[sub] _
  simpa only [mul_neg, neg_sub_neg, norm_sub_rev] using j.near k hk q

variable [Band.Laws]

lemma add (h : Voiced c x f p z) (j : Voiced c y f p w) : Voiced c (x+y) f p (z+w) :=
  fun t ht s => (h t ht s).add (j t ht s)

lemma sub (h : Voiced c x f p z) (j : Voiced c y f p w) : Voiced c (x-y) f p (z-w) := by
  simp only [sub_eq_add_neg]
  exact h.add j.neg

lemma quiet_sub (h : Voiced c x f p z) (j : Voiced c y f p z) : Quiet c (x-y) f p := by
  apply quiet
  simpa only [sub_self] using h.sub j

lemma move [Fact Scale.Ok] (h : Voiced c x f p z) (j : Quiet c (y-x) f p)
    (hc : Ev (0 ≤ c)) : Voiced c y f p z := by
  simpa only [sub_add_cancel, zero_add] using (j.voiced hc).add h

end Voiced

def Aligned (c : Hy ℝ) (x : Hy Arr) (f : Hy Tick) (p : Hy Printer) :=
  ∃ z : Hy States, Voiced c x f p z

lemma Voiced.aligned (h : Voiced c x f p z) : Aligned c x f p := ⟨_, h⟩

section
variable [Band.Laws]

lemma Aligned.add (h : Aligned c x f p) (j : Aligned c y f p) : Aligned c (x+y) f p := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, j⟩ := j
  exact (h.add j).aligned

lemma Aligned.sub (h : Aligned c x f p) (j : Aligned c y f p) : Aligned c (x-y) f p := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, j⟩ := j
  exact (h.sub j).aligned

lemma Aligned.move [Fact Scale.Ok] (h : Aligned c x f p) (j : Quiet c (y-x) f p)
    (hc : Ev (0 ≤ c)) : Aligned c y f p := by
  obtain ⟨_, h⟩ := h
  exact (h.move j hc).aligned

end

omit [Scale] in
@[local_rule]
lemma Aligned.loc : local_pred% YY (fun h => @Aligned _ _ ⟨h⟩ _) := by show_local

variable [PressOK] [DeviceOK] [PilotOK]

lemma Voiced.relabel (h : Voiced c x f p z) (hf : Sheet f p) (hw : Volume 0 w)
    (he : ∀ t : Hy Track, Ev (t ∈ Press.aut.tracks) → ∀ q : Hy ℝ,
      ‖z t q - w t q‖ ≲[CPU.sub] hh ^ c) :
    Voiced c x f p w := by
  intro t ht s
  have j := h t ht s
  have tag := (hf.cell ht).tagOK s
  have pool := pool_of_band (hw t)
  refine ⟨j.unit, pool, calm, fun k hk q => ?_⟩
  exact ((j.tie tag k hk q).trans (.mul (.refl (tag k hk))
    ⟨j.pool.bound q, pool.bound q, he t ht q⟩)).near

end

/-! ## Writing to tape -/

abbrev Tape := Tick → Printer → States

section
variable [Pilot]

section
variable [UIdx]

/-- Tag the spectra onto the tape. Zero off Γ. -/
def put : Tape →ₗ[ℝ] Arr where
  toFun v i g :=
    embed i g ((address g.gate i).elim 0 (fun a => v a.1 a.2.1 a.2.2))
  map_add' v w := by
    funext i g
    simp only [Pi.add_apply]
    cases address g.gate i <;> funext k <;> simp [embed]
  map_smul' c v := by
    funext i g
    simp only [RingHom.id_apply, Pi.smul_apply]
    cases address g.gate i <;> funext k <;> simp [embed, smul_comm c]

lemma put_off (v : Tape) {i g} (h : ¬Γ g.gate i) : put v i g = 0 := by
  change embed i g ((address _ i).elim 0 _) = _
  rw [address_none h]
  funext k; simp [embed]

end

/-- Exact encoding on the sheet. -/
def Packs (f : Hy Tick) (p : Hy Printer) (x : Hy Arr) (z : Hy States) :=
  ∀ t : Hy Track, Ev (t ∈ Press.aut.tracks) → ∀ s : Hy (Fin 4),
    Ev (∀ k, f.pins (.s p t) x s k = f.tags (.s p t) s k • z t)

variable {f : Hy Tick} {p : Hy Printer} {x y : Hy Arr} {z w : Hy States}

lemma Packs.congr (h : Packs f p x z) (e : Ev (z = w)) : Packs f p x w := by
  intro t ht s
  filter_upwards [h t ht s, e] with _ h e
  rwa [← e]

lemma Packs.sub (h : Packs f p x z) (j : Packs f p y w) : Packs f p (x-y) (z-w) := by
  intro t ht s
  filter_upwards [h t ht s, j t ht s] with _ h j k
  rw [Pi.sub_apply z w, smul_sub, ← h, ← j]
  rfl

variable [Scale] [PressOK] [DeviceOK]

lemma Sheet.put (h : Sheet f p) (v : Hy Tape) : Packs f p (put v) (v f p) := by
  intro t ht s
  filter_upwards [(h.cell ht).address] with _ ha k
  change embed _ _ ((address (f.gate (.s p t)) f.base).elim 0 _) k = _
  rw [ha]; rfl

variable [PilotOK] [Band.Laws] {c : Hy ℝ}

lemma Packs.quiet (h : Packs f p x z) (hf : Sheet f p) (hz : Volume c z) : Quiet c x f p := by
  intro t ht s k hk
  uswap (hz t).smul₀ ((hf.cell ht).tagOK s k hk)
  exact (h t ht s).mono fun e => (e k).symm

lemma Packs.voiced (h : Packs f p x z) (hf : Sheet f p) (hz : Volume 0 z) (c : Hy ℝ) :
    Voiced c x f p z := by
  intro t ht s
  refine ⟨h.quiet hf hz _ ht _, pool_of_band (hz t), Voiced.calm, fun k _ q => ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) .zero
  filter_upwards [h t ht s] with _ e
  rw [e k, Pi.smul_apply, smul_eq_mul, sub_self, norm_zero]

end

/-! ## Scalar readback

We read the first pin, with coefficients formed from join and the
other three tags; an exact left inverse by contraction.
-/

section
variable [Pilot]

namespace Tick
variable [UIdx] (f : Tick)

def dual (l : Label) (i : Input) : ℂ :=
  f.join l i * f.tags l 1 (i 1) * conj (f.tags l 2 (i 2)) * conj (f.tags l 3 (i 3))

lemma dual_eq (l i) :
    f.dual l i * f.tags l 0 (i 0) = f.join l i * quad (fun s => f.tags l s (i s)) := by
  unfold dual quad; ring

def pick (l : Label) : Arr →ₗ[ℝ] Spec1 where
  toFun x := ∑ i ∈ inputs, f.dual l i • f.pins l x 0 (i 0)
  map_add' x y := by simp [pins, Finset.sum_add_distrib]
  map_smul' c x := by simp [pins, Finset.smul_sum, smul_comm c]

def hear (p : Printer) : Arr →ₗ[ℝ] States :=
  LinearMap.pi fun t => if t ∈ Press.aut.tracks then f.pick (.s p t) else 0

lemma pick_eq (l x) : f.pick l x = ∑ i ∈ inputs, f.dual l i • f.pins l x 0 (i 0) := rfl

lemma hear_valid (p x) {t} (ht : t ∈ Press.aut.tracks) :
    f.hear p x t = f.pick (.s p t) x := by simp [hear, ht]

lemma hear_invalid (p x) {t} (ht : t ∉ Press.aut.tracks) :
    f.hear p x t = 0 := by simp [hear, ht]

end Tick

variable [Scale] [PressOK] [DeviceOK] [PilotOK]
variable {c : Hy ℝ} {x : Hy Arr} {f : Hy Tick} {p : Hy Printer} {z : Hy States}

namespace Driver
variable {l : Hy Label} (h : Driver f l)
include h

lemma dual_bound (i : Hy Input) (hi : Ev (i ∈ inputs)) : ‖f.dual l i‖ ≲[sub] 1 := by
  have tag (s : Hy (Fin 4)) := h.tagOK s (i s) (input_valid hi s)
  simp only [Tick.dual, norm_mul, RCLike.norm_conj]
  ugrow [h.dual.join i hi, tag 1, tag 2, tag 3]

lemma pair : Ev (∑ i ∈ inputs, f.dual l i * f.tags l 0 (i 0) = 1) := by
  simp only [Tick.dual_eq]
  exact h.dual.normed

lemma pick_band [Band.Laws] (hx : Cost c x f l) : Band c (f.pick l x) := by
  simp only [Tick.pick_eq]
  refine Band.sum ?_ (fun i hi =>
    (hx 0 _ (input_valid hi 0)).smul₀ (h.dual_bound i hi))
  exact (std_inputs.map (fun s => (s.card:ℝ))).level_bound.mono level_le_sub

lemma pick_tie {u : Hy Spec1} (hu : Tone c x f l 0 u) (q : Hy ℝ) :
    Tied c (f.pick l x q) (u q) := by
  simp only [Tick.pick_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h' : Tied c
      (∑ i ∈ inputs, f.dual l i * f.pins l x 0 (i 0) q)
      (∑ i ∈ inputs, f.dual l i * (f.tags l 0 (i 0) * u q)) :=
    Tied.sum std_inputs fun i hi => (Tied.refl (h.dual_bound i hi)).mul
      (hu.tie (h.tagOK 0) _ (input_valid hi 0) q)
  uswap h'
  filter_upwards [h.pair] with _ e
  simp only [← mul_assoc, ← Finset.sum_mul, e, one_mul]

end Driver

lemma Packs.hear (h : Packs f p x z) (hf : Leaf f p)
    (out : Ev (∀ t, t ∉ Press.aut.tracks → z t = 0)) :
    Ev (f.hear p x = z) := by
  suffices e : Ev (∀ t, f.hear p x t = z t) from e.mono fun e => funext e
  apply ev_forall.mpr
  intro t
  by_cases ht : Ev (t ∈ Press.aut.tracks)
  · filter_upwards [ht, h t ht 0, (hf.drive ht).pair] with _ ht hz e
    rw [f.hear_valid _ _ ht, Tick.pick_eq]
    simp only [hz, smul_smul, ← Finset.sum_smul, e, one_smul]
  · filter_upwards [ev_not.mpr ht, out] with _ ht out
    rw [f.hear_invalid _ _ ht, out t ht]

variable [Band.Laws]

lemma Quiet.hear (h : Quiet c x f p) (hf : Leaf f p) : Volume c (f.hear p x) := by
  intro t
  by_cases ht : Ev (t ∈ Press.aut.tracks)
  · uswap (hf.drive ht).pick_band (h t ht)
    exact ht.mono fun e => (f.hear_valid _ _ e).symm
  · uswap show Band c 0 from .zero
    exact (ev_not.mpr ht).mono fun e => (f.hear_invalid _ _ e).symm

lemma Aligned.hear (h : Aligned c x f p) (hf : Leaf f p) : Voiced c x f p (f.hear p x) := by
  obtain ⟨_, h⟩ := h
  refine h.relabel hf.sheet (h.unit.hear hf) (fun t ht q => Tied.near ?_)
  uswap ((hf.drive ht).pick_tie (h t ht 0) q).symm
  exact ht.mono fun e => congrFun (f.hear_valid _ _ e).symm _

end

/-! ## Between external costs and internal estimates -/

section
variable [Scale] {c B : Hy ℝ} {z : Hy States}

omit [Device] in
lemma volume_of_output {r : Hy ℝ} (hr : r ≲[sub] hh ^ e)
    (h : Ev (Reference.Output Press.aut r z B)) (hb : B ≲[sub] hh ^ c) :
    Volume c z := by
  intro t
  refine ⟨h.mono fun e => e.rapid t, fun q => ?_, fun q off j _ => ?_⟩
  · exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (h.mono fun e => e.bound t q)).trans hb
  · have far : Ev (r < |q-1|) := by ugrow [off, hr]
    have eq : Ev (‖z t q‖ = 0) := by
      filter_upwards [h, far] with _ h far
      exact norm_eq_zero.mpr (by_contra fun n => far.not_ge (h.supp t q n))
    ugrow [eq]

omit [Press] in
lemma radius_bound {y : Hy ℕ} (h : AliveYear y) (a : ℝ) :
    a * grid.radius y ≲[sub] hh ^ e := by
  ugrow [grid_radius.mono fun g => g y, h.same_rpow (a := eR) (by upar), level_le_sub,
    h.ok.rpow_le (by upar : Ev (e ≤ eR))]

omit [Press] [Device]

lemma volume_uniform {α : Type} [Nonempty α] (s : Hy (α → Prop)) {x : Hy (α → States)}
    (h : ∀ i : Hy α, Ev (s i) → Volume c (x i)) :
    ∃ B : Hy ℝ, B ≲[sub] hh ^ c ∧ Ev (0 ≤ B) ∧
      Ev (∀ i, s i → Reference.Ball (x i) B) := by
  obtain ⟨C,hC,hpos,un⟩ := sub.uniform
    (fun i : α × Track × ℝ => s i.1) (fun i => ‖x i.1 i.2.1 i.2.2‖)
    (fun _ => hh ^ c) (fun i e => (h i.1 e i.2.1).bound i.2.2)
  refine ⟨C * |hh ^ c|, by ugrow [hC], hpos.mono (by intro _ hp; positivity), ?_⟩
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
  have hm : Ev (∀ t, Measurable (x i t)) :=
    ev_forall.mpr fun t => (h i hi t).rapid.mono Rapid.meas
  filter_upwards [hi, hm, un] with _ hi hm un
  exact ⟨hm, fun t q => (le_abs_self _).trans (un (i,t,q) hi)⟩

lemma Volume.ball (h : Volume c z) :
    ∃ B : Hy ℝ, B ≲[sub] hh ^ c ∧ Ev (Reference.Ball z B) := by
  obtain ⟨B,hb,-,e⟩ := volume_uniform (x := fun _ : Unit => z) (fun _ => True) (fun _ _ => h)
  exact ⟨B,hb,e.mono fun e => e () trivial⟩

end

/-! ## Reference attached to the story -/

section
variable [Mailbox] [Shapes] [Reference]

/-- The digital printing and scalar reference guarantees. -/
class StoryOK : Prop where
  valid [Scale] {p : Hy Printer} {y : Hy ℕ} : AliveYear y → Ev (board.pr p) →
    Ev (PrintValid (story p) (request p) y)
  good [Scale] {p : Hy Printer} {y : Hy ℕ} : AliveYear y → Ev (board.pr p) →
    Ev (Reference.Good kernels (story p) y)

theorem storyOK [DeviceOK] [PressOK] [ShapesOK] [KernelsAPI]
    [MailOK] [MailExec] [PrintingOK] [ReferenceOK] : StoryOK where
  valid h hp := story_valid hp h.late
  good h hp := ReferenceOK.good h (kernels_ok h) (kernels_ok h.next)
    ((story_valid hp h.late).mono Frames.Valid.reference)
    ((story_valid hp h.next.late).mono Frames.Valid.reference)

section
variable [UIdx]

def state : Tape :=
  fun f p => Reference.run kernels (story p) f.y f.t

def D (f : Tick) (p : Printer) : States →ₗ[ℝ] States :=
  Reference.diff kernels (story p) f.y f.t

def basis [Pilot] : Arr := put state

end

section
variable [StoryOK] [Scale]

namespace Sheet
variable {f : Hy Tick} {p : Hy Printer} (h : Sheet f p)
include h

lemma good : Ev (Reference.Good kernels (story p) f.y) :=
  StoryOK.good h.year h.pr

lemma volume : Volume 0 (state f p) := by
  refine volume_of_output (radius_bound h.year 2) (h.good.mono fun g => g.output f.t) ?_
  simp only [Real.rpow_zero]
  exact (show Std YY (fun [UIdx] => (giant 1303 : ℝ)) by upar).level_bound.mono level_le_sub

lemma diff {c : Hy ℝ} {z : Hy States} (hz : Volume c z) :
    Volume c (D f p z) := by
  obtain ⟨B,hb,he⟩ := hz.ball
  have ho : Ev (Reference.Output Press.aut (3 * grid.radius f.y) (D f p z) (B / 2)) :=
    filter_all _ => (¡h.good).contracts.bound f.t ¡he
  exact volume_of_output (radius_bound h.year 3) ho (by ugrow [hb])

variable [PressOK] [DeviceOK] [Pilot] [PilotOK] [Band.Laws]

lemma voice (c : Hy ℝ) : Voiced c basis f p (state f p) :=
  (h.put state).voiced h h.volume c

end Sheet

end

/-! ## Rollback length -/

section
omit [Mailbox] [Press] [Shapes] [Reference]

def span (y : ℕ) := y^2 + 1

variable [Scale] [DeviceOK] {y : Hy ℕ} (h : AliveYear y)
include h

lemma span_size : ↑(span y) ≐[Budget.level YY] L^2 := by
  simp only [span, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  ugrow [h.same_year, h.ok.one_strict_L]

lemma send_far : Ev (span y < cal.sendTick y) := by
  have e : Ev ((span y : ℝ) < cal.M y) := by
    ugrow [span_size h, show Ev (0 < (cal.M y : ℝ)) from .of_forall (Nat.cast_pos.mpr (cal.M_pos _)),
        h.one_strict_M, level_le_sub, sub_le_powb, h.ok.L_sub]
  filter_upwards [e] with _ he
  rw [Calendar.sendTick, ← Int.natCast_add]
  exact Int.ofNat_lt.mpr ((Nat.cast_lt.mp he).trans_le
    ((Nat.le_mul_of_pos_left (cal.M y) (Nat.succ_pos (cal.finalPlate y))).trans
      (Nat.le_add_left _ _)))

lemma decay {c : Hy ℝ} (hc : Std YY c) :
    ((2:ℝ)^(span y + 1))⁻¹ ≲[sub] hh ^ c := by
  have e : Ev (c*L < (span y : ℝ) * Real.log 2) := by
    ugrow [span_size h, hc.level_bound, h.ok.one_strict_L,
      show Ev (0 < (span y : ℝ)) from .of_forall (Nat.cast_pos.mpr (Nat.succ_pos _)),
      show Ev (0 < Real.log 2) from .of_forall (Real.log_pos one_lt_two)]
  refine .of_le (.of_forall (by intro; positivity)) ?_
  filter_upwards [e, h.ok.pos] with _ e hp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_inv, Real.log_pow, Nat.cast_add, Nat.cast_one, Real.log_rpow hp]
  rw [L, Real.log_inv] at e
  linarith only [e, Real.log_pos one_lt_two]

lemma zone_earlier {t s : Hy ℤ} (hs : Ev (t - span y ≤ s ∧ s ≤ t)) :
    Zone (cal.time (cal.itick y t)) (cal.time (cal.itick y s)) := by
  have e : Ev (cal.time (cal.itick y t) - cal.time (cal.itick y s) =
      ((t:ℝ)-s) * cal.macroCycles y * cal.P) := by
    refine .of_forall ?_
    intro
    unfold Calendar.time Calendar.itick Calendar.step
    push_cast; ring
  have nn : Ev (0 ≤ (t:ℝ)-s) := hs.mono fun h => sub_nonneg.mpr (Int.cast_le.mpr h.2)
  have bd : Ev ((t:ℝ)-s ≤ span y) := hs.mono fun h =>
    by exact_mod_cast (show t - s ≤ span y by omega)
  constructor
  · have z : Ev (max (cal.time (cal.itick y t) - cal.time (cal.itick y s)) 0 =
        ((t:ℝ)-s) * cal.macroCycles y * cal.P) := by
      filter_upwards [e, nn] with _ e nn
      rw [e]; exact max_eq_left (mul_nonneg (by positivity) cal.P_pos.le)
    ugrow [z, nn, bd, span_size h, h.same_macroCycles,
      std_cal_P.level_bound, h.ok.one_strict_L]
  · have z : Ev (max (cal.time (cal.itick y s) - cal.time (cal.itick y t)) 0 = 0) := by
      filter_upwards [e, nn] with _ e nn
      rw [← neg_sub, e]
      exact max_eq_right (neg_nonpos.mpr (mul_nonneg (by positivity) cal.P_pos.le))
    ugrow [z, h.ok.one_strict_L]

end

/-! ## Rollback

`R`: read, shift by one (linearized), pack at successor tick.
`N`: read, use Neumann sum from 1 through the span, pack.
`x ↦ x + N x` inverts `1-R` to all orders.
-/

variable [Pilot]

inductive Roll
  | one
  | many

def Roll.length : Roll → ℕ → ℕ
  | .one => fun _ => 1
  | .many => span

section
variable [UIdx]

def series (y : ℕ) (p : Printer) : Arr →ₗ[ℝ] Reference.YearRun :=
  LinearMap.pi fun t => Tick.hear ⟨y,t⟩ p

def yearly (y : ℕ) (p : Printer) (t : ℤ) := D ⟨y,t⟩ p

def seqState (r : Roll) : Arr →ₗ[ℝ] Tape :=
  LinearMap.pi fun f => LinearMap.pi fun p =>
    (LinearMap.proj f.t).comp
      ((Reference.H cal (yearly f.y p) (r.length f.y)).comp (series f.y p))

def roll (r : Roll) : Arr →ₗ[ℝ] Arr := put.comp (seqState r)

abbrev R := roll .one
abbrev N := roll .many

lemma roll_off (r : Roll) (x) {i g} (h : ¬Γ g.gate i) : roll r x i g = 0 :=
  put_off _ h

lemma seqState_eq (r x f p) :
    seqState r x f p = Reference.H cal (yearly f.y p) (r.length f.y) (series f.y p x) f.t :=
  rfl

lemma seqState_land (hr : cal.stop = none) (r x y p) : seqState r x (Tick.land y) p = 0 :=
  Reference.H_land _ _ hr ..

lemma seqState_succ (x f p) (ht : cal.Awake f.t) :
    seqState .one x f.succ p = D f p (f.hear p x) := by
  change Reference.H cal _ (0+1) _ (f.t+1) = _
  rw [Reference.H_succ, Reference.H_zero, add_zero, Reference.shift_succ _ _ ht]
  rfl

end

variable [Scale]
variable {x : Hy Arr} {c : Hy ℝ} {f : Hy Tick} {p : Hy Printer}

/-- Uniform costs throughout the required window. -/
def Window (c : Hy ℝ) (x : Hy Arr) (f : Hy Tick) (p : Hy Printer) :=
  ∀ s : Hy ℤ, Ev (f.t - span f.y ≤ s ∧ cal.Awake s ∧ s < f.t) → Quiet c x ⟨f.y,s⟩ p

variable [DeviceOK] [PressOK]

namespace Sheet
variable (h : Sheet f p)
include h

lemma roll_packs (r : Roll) (x : Hy Arr) : Packs f p (roll r x) (seqState r x f p) :=
  h.put (seqState r x)

variable [PilotOK] [Band.Laws]

omit [Mailbox] [Shapes] [Reference] in
lemma vol_series {k : Hy ℤ}
    (hx : ∀ s : Hy ℤ, Ev (k ≤ s ∧ cal.Awake s ∧ s < f.t) → Quiet c x ⟨f.y,s⟩ p) :
    ∃ B : Hy ℝ, B ≲[sub] hh ^ c ∧ Ev (0 ≤ B) ∧
      Ev (∀ s, k ≤ s ∧ cal.Awake s ∧ s < f.t → Reference.Ball (series f.y p x s) B) :=
  volume_uniform _ (fun s hs => (hx s hs).hear (h.back (ev_and.mp hs).2))

variable [StoryOK]

lemma seq_volume (r : Roll) (hx : Window c x f p) :
    Volume c (seqState r x f p) := by
  obtain ⟨B,hb,hpos,hx⟩ := h.vol_series hx
  refine volume_of_output (radius_bound h.year 3) ?_ hb
  filter_upwards [h.good, hx, hpos] with _ g hx pos
  apply g.contracts.sum pos
  have len : r.length f.y ≤ span f.y := by
    cases r
    · exact Nat.succ_pos _
    · exact le_rfl
  exact fun s a ge lt => hx s ⟨by omega, a, lt⟩

/-- Local cost bound for a linear rollback. -/
theorem roll_quiet (r : Roll) (hx : Window c x f p) : Quiet c (roll r x) f p :=
  (h.roll_packs r x).quiet h (h.seq_volume r hx)

lemma roll_aligned (r : Roll) (hx : Window 0 x f p) (c : Hy ℝ) : Aligned c (roll r x) f p :=
  ((h.roll_packs r x).voiced h (h.seq_volume r hx) c).aligned

end Sheet

lemma Leaf.R_packs (h : Leaf f p) (x : Hy Arr) :
    Packs f.succ p (R x) (D f p (f.hear p x)) :=
  (h.next.roll_packs .one x).congr (h.sheet.tick.mono fun ht => seqState_succ x f p ht.awake)

lemma Sheet.R_land {y : Hy ℕ} (h : Sheet (Tick.land y) p)
    (hr : Ev (cal.stop = none)) (x : Hy Arr) :
    Packs (Tick.land y) p (R x) 0 :=
  (h.roll_packs .one x).congr (hr.mono fun hr => seqState_land hr ..)

omit [Scale] [DeviceOK] [PressOK] in
private lemma R_after_N_eq [UIdx] (p : Printer) (x : Arr) (y : ℕ) (t : ℤ)
    (h : cal.Awake (t-1) → Tick.hear ⟨y,t-1⟩ p (N x) = seqState .many x ⟨y,t-1⟩ p) :
    seqState .one (x + N x) ⟨y,t⟩ p = Reference.shift cal (yearly y p)
      (series y p x + Reference.H cal (yearly y p) (span y) (series y p x)) t := by
  change Reference.H cal _ (0+1) _ t = _
  rw [Reference.H_succ, Reference.H_zero, add_zero]
  by_cases ht : cal.Awake (t-1)
  · rw [Reference.shift_awake _ _ ht, Reference.shift_awake _ _ ht, Pi.add_apply]
    change _ = yearly y p _ (Tick.hear ⟨_,_⟩ p x + seqState .many x ⟨y,t-1⟩ p)
    rw [← h ht, ← map_add]
    rfl
  · rw [Reference.shift_zero _ _ ht, Reference.shift_zero _ _ ht]

variable [StoryOK] [PilotOK]

lemma Leaf.hear_N (h : Leaf f p) (x : Hy Arr) :
    Ev (f.hear p (N x) = seqState .many x f p) := by
  refine (h.sheet.roll_packs .many x).hear h ?_
  filter_upwards [h.sheet.good] with _ g t ht
  exact g.contracts.H_out ht (span f.y) (series f.y p x) f.t

lemma Sheet.after_N (h : Sheet f p) (x : Hy Arr) :
    Ev (seqState .one (x + N x) f p = Reference.shift cal (yearly f.y p)
      (series f.y p x + Reference.H cal (yearly f.y p) (span f.y) (series f.y p x)) f.t) := by
  have e : Ev (cal.Awake (f.t-1) → Tick.hear ⟨f.y,f.t-1⟩ p (N x) =
      seqState .many x ⟨f.y,f.t-1⟩ p) :=
    ev_imp.mpr fun ht => (h.back (ht.mono fun ht => ⟨ht, by omega⟩)).hear_N x
  exact e.mono fun e => R_after_N_eq _ _ _ _ e

/-- Inversion error to all orders. -/
theorem Sheet.invert [Band.Laws] (h : Sheet f p)
    (hx : ∀ g : Hy Tick, Leaf g p → Quiet 0 x g p) (hc : Std YY c) :
    Quiet c (N x - R (x + N x)) f p := by
  obtain ⟨B,hb,hpos,hx⟩ := h.vol_series (k := f.t - span f.y - 1)
    (fun _ hs => hx _ (h.back (ev_and.mp hs).2))
  refine ((h.roll_packs .many x).sub (h.roll_packs .one (x + N x))).quiet h ?_
  have hb' : B / 2^(span f.y + 1) ≲[sub] hh ^ c := by
    simp only [Real.rpow_zero] at hb
    ugrow [hb, decay h.year hc]
  refine volume_of_output (radius_bound h.year 3) ?_ hb'
  filter_upwards [h.good, h.after_N x, hx, hpos] with _ g eq hx pos
  rw [eq]
  exact g.contracts.error pos fun s a l r => hx s ⟨l,a,r⟩

end

/-! ## Stages in the solver

We collect results about a single Picard step of the solver, using
only conditions on Γ.

Let x denote the input deviation from the basis.
For the moment, suppose y is wired and agrees on Γ with
basis + x. Then define (on Γ, up to small errors)

`z := update y - basis - R x`.

We are interested in the step

`x ↦ z + N z`.

Say the input has cost `small` on sheets (which detect Γ).

* Then y voiced at basis, hence decoder performs. Thus guard.
* For the cost of z:
  * `small` everywhere.
  * if x also aligned through `better`, then `better` on nonlands.
  * if x also `better` on sends, then `better` on lands.
* Also z aligned (even if x isn't aligned).
* Adding N z maintains costs everywhere, alignment; and if z is
  `better` on nonlands then the gain also persists at least on sends.

Thus after one step we have alignment, after another also gain on
sends, after a third overall gain.
-/

@[upar_def] def small : Hy ℝ := 0.25*ι
@[upar_def] def better : Hy ℝ := 0.4*ι

section
variable [Scale]

def Low (c : Hy ℝ) (x : Hy Arr) :=
  ∀ ⦃f : Hy Tick⦄ ⦃p : Hy Printer⦄, Sheet f p → Quiet c x f p

def Coherent [Pilot] (x : Hy Arr) :=
  ∀ ⦃f : Hy Tick⦄ ⦃p : Hy Printer⦄, Sheet f p → Aligned better x f p

def SendLow (x : Hy Arr) :=
  ∀ ⦃y : Hy ℕ⦄ ⦃p : Hy Printer⦄, AliveYear y → Ev (cal.stop = none) → Ev (board.pr p) →
    Quiet better x (Tick.send y) p

variable {x : Hy Arr} {c : Hy ℝ} {f : Hy Tick} {p : Hy Printer}

lemma Low.mono (h : Low c x) {d : Hy ℝ} (e : Ev (d ≤ c)) : Low d x := by
  intro _ _ hf
  have : Fact Scale.Ok := ⟨hf.year.ok⟩
  exact (h hf).mono e

lemma Low.window (h : Low c x) (hf : Sheet f p) : Window c x f p :=
  fun _ e => h (hf.back (ev_and.mp e).2).sheet

variable [Mailbox] [Shapes] [Reference]

section
variable [StoryOK]

lemma Sheet.taylor (h : Sheet f p) {z : Hy States} (hz : Volume small z)
    (t : Hy Track) (q : Hy ℝ) :
    ‖Reference.selfRule f.y (kernels f.y) (state f p + z) t q -
      (state f.succ p + D f p z) t q‖ ≲[sub] hh ^ better := by
  obtain ⟨B,hb,he⟩ := hz.ball
  have b : Ev (B ≤ 1) := by
    ugrow [hb, h.year.ok.strict_rpow (a := small) (by upar) (by upar)]
  refine Budget.Bound.trans (y := giant 1304 * B^2 + cal.h f.y ^ ι)
    (.of_le (.of_forall (norm_nonneg _)) ?_) ?_
  · filter_upwards [he, b, h.good, h.tick] with _ he b g ht
    calc
      _ = ‖(Reference.selfRule f.y (kernels f.y) (state f p + z) t q -
        Reference.selfRule f.y (kernels f.y) (state f p) t q - D f p z t q) -
        (state f.succ p t q - Reference.selfRule f.y (kernels f.y) (state f p) t q)‖ :=
        congrArg _ (by simp only [Pi.add_apply]; ring)
      _ ≤ _ := (norm_sub_le ..).trans (add_le_add (g.taylor _ he b t q) (g.step ht.awake t q))
  · have hs : Std YY (fun [UIdx] => (giant 1304 : ℝ)) := by upar
    ugrow [hb, hs.level_bound, h.year.ok.pos, level_le_sub,
      h.year.same_rpow (a := ι) (by upar),
      h.year.ok.rpow_le (by upar : Ev (better ≤ ι)),
      h.year.ok.rpow_le (by upar : Ev (better ≤ 2*small))]

end

variable [Pilot]

section
variable [PressOK] [DeviceOK] [PilotOK] [StoryOK] [Band.Laws]

lemma Low.roll_quiet (h : Low c x) (r : Roll) : Low c (roll r x) :=
  fun _ _ hf => hf.roll_quiet r (h.window hf)

lemma Low.after (h : Low c x) : Low c (x + N x) :=
  fun _ _ hf => (h hf).add (h.roll_quiet .many hf)

lemma Low.roll_coherent (h : Low 0 x) (r : Roll) : Coherent (roll r x) :=
  fun _ _ hf => hf.roll_aligned r (h.window hf) better

lemma Coherent.after (h : Coherent x) (h' : Low 0 x) : Coherent (x + N x) :=
  fun _ _ hf => (h hf).add (h'.roll_coherent .many hf)

lemma sendLow_after
    (h : ∀ {f : Hy Tick} {p : Hy Printer}, Sheet f p → Ev (¬ cal.Lands f.t) → Quiet better x f p) :
    SendLow (x + N x) := by
  intro y p hy hr hp
  have hs := (send_leaf hy hr hp).sheet
  have lt := send_far hy
  have ne : Ev (¬ cal.Lands (Tick.send y).t) := .of_forall fun e => (cal.sendTick_pos y).ne' e.2
  refine (h hs ne).add (hs.roll_quiet .many ?_)
  intro s he
  apply h (hs.back (ev_and.mp he).2).sheet
  filter_upwards [lt, he] with _ lt he
  dsimp [Tick.send] at he
  rintro ⟨_,land⟩
  change s = 0 at land
  omega

end

variable [Cabinet]

/-- Already on course for digital decoding. -/
structure Course (n : Hy Fld) (x : Hy Arr) : Prop extends Test n x where
  voice {f : Hy Tick} {p : Hy Printer} (hf : Sheet f p) :
    Voiced small x f p (state f p)

/-- Test agrees on tape with basis + x, where x is low. -/
structure Try (n : Hy Fld) (x y : Hy Arr) : Prop extends Test n y where
  low : Low small x
  same {f : Hy Tick} {p : Hy Printer} (hf : Sheet f p) :
    Same f p (basis + x) y

/-- Also z has the desired update behavior, through cost better. -/
structure StepTest (n : Hy Fld) (x y z : Hy Arr) : Prop extends Try n x y where
  error : Low better (z - (update n y - (basis + R x)))

variable {n : Hy Fld} {y z : Hy Arr}
variable [PressOK] [DeviceOK] [PilotOK] [StoryOK]

section
variable [Band.Laws]

lemma Try.voiced (h : Try n x y) (hf : Sheet f p)
    (hc : Ev (0 ≤ c)) (hx : Quiet c x f p) :
    Voiced c y f p (state f p) := by
  have : Fact Scale.Ok := ⟨hf.year.ok⟩
  simpa only [add_zero] using ((hf.voice c).add (hx.voiced hc)).congr (h.same hf)

lemma Try.course (h : Try n x y) : Course n y :=
  ⟨h.toTest, fun hf => h.voiced hf (by upar) (h.low hf)⟩

end

variable [KernelsAPI] [ShapesOK] [SpecTheory]

namespace StepTest

/-- Alignment gives cost at the next tick. -/
lemma self_step (h : StepTest n x y z) (hf : Leaf f p) (hc : Ev (c ≤ better))
    (hx : Aligned c x f p) :
    Quiet c z f.succ p := by
  have : Fact Scale.Ok := ⟨hf.year.ok⟩
  have cap : Ev (c ≤ 0.8*ι) :=
    filter_all _ => (¡hc).trans ¡(show Ev (better ≤ 0.8*ι) by upar)
  have hv := ((hf.sheet.voice c).add (hx.hear hf)).congr (h.same hf.sheet)
  have hu := hv.self_step h.toTest cap hf.step hf.pr
  have vol := (h.low hf.sheet).hear hf
  have dv := hf.sheet.diff (vol.mono (by upar : Ev (0 ≤ small)))
  have va := (hf.next.voice c).add ((hf.R_packs x).voiced hf.next dv c)
  have vu := hu.relabel hf.next (hf.next.volume.add dv)
    (fun t _ q => (hf.sheet.taylor vol t q).trans (hf.year.ok.rpow_le hc))
  simpa only [sub_add_cancel] using ((h.error hf.next).mono hc).add (vu.quiet_sub va)

lemma after_send [Fact Scale.Ok] (h : StepTest n x y z) (hx : Coherent x) : SendLow (z + N z) := by
  apply sendLow_after
  intro f p hf pos
  obtain ⟨g, hg, e⟩ := hf.prev pos
  uswap h.self_step hg (.of_forall le_rfl) (hx hg.sheet)
  exact e

end StepTest

variable [StampAPI]

theorem Course.start (h : Course n x) {b : Hy Block} (showing : Showing f b)
    {bits : Hy (ℤ → Bool)}
    (eq : Ev (bits = Reference.bits f.y (story b.p) f.t b.track)) :
    Start n x f b bits := by
  have sheet : Sheet f b.p := ⟨showing.step.phase, showing.pr⟩
  refine showing.start h.toTest (h.voice sheet) (sheet.volume _).rapid (fun q => ?_)
  refine Budget.Bound.trans
    (.of_le (.of_forall (mul_nonneg (stamp_nonneg ..) (norm_nonneg _))) ?_)
    ((sheet.year.same_rpow (a := ι) (by upar)).1.mono level_le_sub)
  filter_upwards [eq, sheet.good] with _ e g
  rw [e]
  exact g.stamp _ (board.track_mem _) q

variable [DecoderData] [DecoderAPI]

lemma Course.guarded (h : Course n x) {i : Hy ℕ} (hi : AliveYear i)
    (hr : Ev (cal.stop = none)) (hp : Ev (board.pr p)) :
    Guarded x i p := by
  intro j hj s hs
  have showing : Showing (Tick.send i) ⟨p, some (j,s)⟩ :=
    ⟨send_step hi hr, filter_all _ => board.guard ¡hp ¡hj ¡hs⟩
  exact showing.mark h.toTest (showing.calibrated h.sharp)
    (h.start showing (filter_all _ => (funext ((¡(StoryOK.valid hi hp)).guard ¡hr)).symm))

namespace StepTest

variable [Fact Scale.Ok]

lemma handover (h : StepTest n x y z) {i : Hy ℕ} (hi : AliveYear i)
    (hr : Ev (cal.stop = none)) (hp : Ev (board.pr p))
    (hc0 : Ev (0 ≤ c)) (hc : Ev (c ≤ better))
    (hx : Quiet c x (Tick.send i) p) :
    Quiet c z (Tick.land (i+1)) p := by
  have cap : Ev (c ≤ 0.8*ι) :=
    filter_all _ => (¡hc).trans ¡(show Ev (better ≤ 0.8*ι) by upar)
  have start := (send_leaf hi hr hp).sheet
  have dst := land_sheet hi.next hr hp
  have hu := (h.voiced start hc0 hx).handover h.toTest cap hi hr hp (h.course.guarded hi hr hp)
  have va : Voiced c (basis + R x) (Tick.land (i+1)) p (state (Tick.land (i+1)) p) := by
    simpa only [add_zero] using (dst.voice c).add ((dst.R_land hr x).voiced dst Volume.zero c)
  have vu : Voiced c (update n y) (Tick.land (i+1)) p (state (Tick.land (i+1)) p) := by
    uswap hu
    exact filter_all _ => ((¡start.good).send ¡hr).symm
  simpa only [sub_add_cancel] using ((h.error dst).mono hc).add (vu.quiet_sub va)

private lemma improved (h : StepTest n x y z) (hc0 : Ev (0 ≤ c)) (hc : Ev (c ≤ better))
    (ha : ∀ {f : Hy Tick} {p : Hy Printer}, Sheet f p → Aligned c x f p)
    (hs : ∀ {i : Hy ℕ} {p : Hy Printer}, AliveYear i → Ev (cal.stop = none) → Ev (board.pr p) →
      Quiet c x (Tick.send i) p) :
    Low c z := by
  intro f p hf
  rcases hf.split with ⟨i, hi, hr, e⟩ | ⟨g, hg, e⟩
  · uswap h.handover hi hr hf.pr hc0 hc (hs hi hr hf.pr); exact e
  · uswap h.self_step hg hc (ha hg.sheet); exact e

lemma raw_low (h : StepTest n x y z) : Low small z :=
  h.improved (by upar) (by upar)
    (fun hf => ((h.low hf).voiced (by upar)).aligned)
    (fun hi hr hp => h.low (send_leaf hi hr hp).sheet)

theorem after_better (h : StepTest n x y z) (ha : Coherent x) (hs : SendLow x) :
    Low better (z + N z) :=
  (h.improved (by upar) (by upar) (fun hf => ha hf) (fun hi hr hp => hs hi hr hp)).after

theorem after_small (h : StepTest n x y z) : Low small (z + N z) :=
  h.raw_low.after

theorem after_coherent (h : StepTest n x y z) : Coherent (z + N z) := by
  refine Coherent.after ?_ (h.raw_low.mono (by upar))
  intro f p hf
  have hu : Aligned better (update n y) f p := by
    rcases hf.split with ⟨i, hi, hr, e⟩ | ⟨g, hg, e⟩
    · have hu : Aligned better (update n y) (Tick.land (i+1)) p :=
        h.toTest.handover (by upar) hi hr hf.pr (h.course.guarded hi hr hf.pr)
      uswap hu; exact e
    · have hu : Aligned better (update n y) g.succ p :=
        h.toTest.self_step (by upar) hg.step hf.pr
      uswap hu; exact e
  exact (hu.sub ((hf.voice better).aligned.add
    ((h.low.mono (by upar)).roll_coherent .one hf))).move (h.error hf) (by upar)

end StepTest

end

/-! ## Clearance

When x is on course *and* solves the update on state tape through
all orders (zero-source case), muted gates have high cost in pins
1–3. For decoder outputs this follows simply from being on course.
For the terminal state we exploit many quiet ticks of quartic
evolution after halt.
-/

@[upar_def] def clearCost : Hy ℝ := 30 * A

variable [Mailbox]

lemma mute_split [UIdx] {f : Tick} {l : Label} (h : f.Seat l)
    (hk : l.kind ≠ .write) (he : ¬ f.Enabled l) {s : Fin 4} (hs : s ≠ 0) :
    (∃ p t, f.Last ∧ l = .s p t) ∨
    ∃ b : Block, f.Run ∧ board.block b ∧ b.exit = l ∧ b.slot = s ∧
      (PrintValid (story b.p) (request b.p) f.y →
        (fun _ => false) = Reference.bits f.y (story b.p) f.t b.track) := by
  cases l with
  | s p t =>
    refine .inl ⟨_, _, ?_, rfl⟩
    exact Classical.byContradiction fun en => he ⟨h.has, ⟨h.tick, en⟩, hk, nofun, nofun⟩
  | e u =>
    have hr := h.run nofun
    have np : ¬ cal.Printing f.y f.t := fun hp => he ⟨h.has, hr, hk, fun _ => hp, nofun⟩
    exact .inr ⟨⟨(u,s), none⟩, hr, board.print h.has, rfl, rfl, fun v =>
      (funext (v.print_off np)).symm⟩
  | t p j =>
    have hr := h.run nofun
    have ns : ¬ cal.Sends f.y f.t := fun e => he ⟨h.has, hr, hk, nofun, fun _ => e⟩
    exact .inr ⟨⟨p, some (j,s)⟩, hr, board.guard h.has.1 h.has.2 hs, rfl, rfl, fun v =>
      (funext (v.guard_off ns)).symm⟩
  | _ =>
    exact (he ⟨h.has, h.run nofun, hk, nofun, nofun⟩).elim

variable [Scale] [Cabinet] [Pilot] [Shapes] [Reference]
variable {f : Hy Tick} {p : Hy Printer} {n : Hy Fld} {x : Hy Arr}

namespace Course
variable [DeviceOK] [PressOK] [StoryOK] [PilotOK]
variable (h : Course n x)
include h

lemma halted (hr : Ev (cal.stop = none)) (hf : Sheet f p)
    (he : Ev (cal.offTick f.y (grid.count f.y) + grid.count f.y ≤ f.t)) :
    Quiet small x f p := by
  apply Voiced.quiet
  refine (h.voice hf).relabel hf .zero (fun t _ q => ?_)
  simp only [Pi.zero_apply, sub_zero]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((hf.year.same_rpow (a := ι) (by upar)).1.mono level_le_sub |>.trans
      (hf.year.ok.rpow_le (by upar : Ev (small ≤ ι))))
  filter_upwards [hr, he, hf.good] with _ hr he g
  exact g.halt hr he _ _

variable [SpecTheory]
variable (err : ∀ c : Hy ℝ, Std YY c → Low c (x - update n x))
include err

lemma last (hf : Sheet f p) (he : Ev f.Last) :
    Quiet clearCost x f p := by
  have : Fact Scale.Ok := ⟨hf.year.ok⟩
  have hr := he.mono fun e => e.1
  let stop : Hy ℤ := cal.offTick f.y (grid.count f.y) + grid.count f.y
  let P := fun j : Hy ℕ => ∀ t : Hy ℤ, Ev (stop + j ≤ t ∧ Tick.On ⟨f.y,t⟩) →
    Quiet ((j+1:ℝ)*small) x ⟨f.y,t⟩ p
  have hl : Local YY P := by show_local
  have pos : Ev (0 < small) := by upar
  have ss : Std YY small := by upar
  have hz : P 0 := by
    intro t ht
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact h.halted hr ⟨⟨hf.year,(ev_and.mp ht).2⟩, hf.pr⟩
      (ht.mono fun e => by simpa only [Nat.cast_zero, add_zero] using e.1)
  have hs (j : Hy ℕ) (sj : Std YY j) (ih : P j) : P (j+1) := by
    intro t ht
    let c : Hy ℝ := (j+1:ℝ)*small
    have sc := sj.map₂ ss (fun j a => (j+1:ℝ)*a)
    have g : Step ⟨f.y,t-1⟩ :=
      ⟨hf.year, ht.mono fun e => e.2.pred fun l => by
        have lo := e.1
        have z : t = 0 := l.2
        dsimp [stop, Calendar.offTick] at lo
        omega⟩
    have hu := quiet_update h.toTest g hf.pr sc (pos.mono (by intro _ h; positivity))
      (ih (t-1) (filter_all _ => by
        have lo := (¡ht).1
        refine ⟨?_, (¡g.run).onTick⟩
        dsimp only at lo ⊢
        omega))
    have v := (err _ (sc.map (4 * ·)) ⟨g.succ,hf.pr⟩).add hu
    refine Quiet.mono (c := 4*c) ?_ ?_
    · uswap v
      exact .of_forall (by intro; rw [sub_add_cancel, Tick.succ, sub_add_cancel])
    · filter_upwards [pos] with _ pos
      dsimp [c]
      rw [← mul_assoc, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) j]) pos.le
  let k : Hy ℕ := ⌈clearCost / small⌉₊
  have sk : Std YY k := (show Std YY clearCost by upar).map₂ ss fun a b => ⌈a/b⌉₊
  have ht : Ev (stop + k ≤ f.t ∧ f.On) := by
    filter_upwards [he, hf.year.late.gt (sk.mono YY_le_TicketLvl), hf.tick] with _ e lt ht
    refine ⟨?_, ht⟩
    rw [e.2]
    dsimp [finalTick, stop, Calendar.offTick]
    omega
  refine (hl.induction hz hs k sk f.t ht).mono ?_
  filter_upwards [pos] with _ pos
  exact (div_le_iff₀ pos).mp ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))

variable [ShapesOK] [KernelsAPI] [StampAPI] [DecoderData] [DecoderAPI]

lemma disabled {l : Hy Label} (slot : Logic f l) (he : Ev (¬ f.Enabled l))
    {s : Hy (Fin 4)} (hs : Ev (s ≠ 0)) :
    SignalOK clearCost (f.pins l x s) := by
  rcases ev_or.mp (filter_all _ => mute_split ¡slot.seat ¡slot.hk ¡he ¡hs) with a|b
  · obtain ⟨p,a⟩ := ev_exists.mp a
    obtain ⟨t,a⟩ := ev_exists.mp a
    obtain ⟨last,e⟩ := ev_and.mp a
    have cell : Cell f p t := ⟨slot.year, by
      filter_upwards [slot.seat,e] with _ u e
      rw [← e]; exact u⟩
    uswap h.last err cell.sheet last t cell.track s
    exact e.mono fun e => by rw [e]
  · obtain ⟨b,he⟩ := ev_exists.mp b
    obtain ⟨hr, he⟩ := ev_and.mp he
    obtain ⟨hv, he⟩ := ev_and.mp he
    have showing : Showing f b := ⟨⟨slot.year, hr⟩, hv⟩
    have eq : Ev ((fun _ => false) = Reference.bits f.y (story b.p) f.t b.track) :=
      filter_all _ => (¡he).2.2 ¡(StoryOK.valid slot.year showing.pr)
    uswap showing.off h.toTest (h.start showing eq)
    filter_upwards [he] with _ he
    rw [he.1, he.2.1]
    rfl

/-- Clearance for solutions. -/
theorem clearance {i : Hy ℤ} (hi : AliveCycle i) {g : Hy Gate}
    (hg : Ev g.Emits) (e : Ev (emit g i = none))
    {s : Hy (Fin 4)} (hs : Ev (s ≠ 0)) :
    SignalOK clearCost (x i ⟨g, s⟩) := by
  by_cases o : Ev (locate g i = none)
  · uswap show SignalOK clearCost 0 from .zero
    filter_upwards [o, h.wired] with _ o hw
    rw [hw _ _ (fun k => k.1 o), offsite o]
  obtain ⟨f, loc⟩ := ev_exists.mp ((ev_not.mpr o).mono Option.ne_none_iff_exists'.mp)
  have pl := loc.mono locate_eq.mp
  have slot := slot_of hi pl
  have logic : Logic f (label g) := ⟨slot,
    filter_all _ => show (f.gate (label g)).Emits from (¡pl).gate ▸ ¡hg⟩
  have he : Ev (¬ f.Enabled (label g)) := by
    apply ev_not.mpr
    intro en
    obtain ⟨_, p, e0, e1⟩ := (pl.and (e.and (slot.emits en).eq)).exists
    rw [← p.gate, ← p.cycle, e0] at e1; cases e1
  uswap h.disabled err logic he hs
  filter_upwards [pl] with _ p
  rw [Tick.pins, Tick.port, ← p.gate, ← p.cycle]

end Course

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Compile.storyOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile
