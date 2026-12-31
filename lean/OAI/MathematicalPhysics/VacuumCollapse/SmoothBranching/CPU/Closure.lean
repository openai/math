module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftPays
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Closure

Cl4: given the two solutions and replay, use the soft side to
close out the remaining equation residual.

1. The low-frequency ball (`Force`) has the elasticity needed
   for germ solving.
2. Splice the replayed fields; the equation is already solved in
   high frequencies and we verify the splice causes little damage
   in low frequencies.
3. Apply the abstract solver: the error field on the low ball maps it
   to a strictly smaller one and preserves paths. Hence a fixed point,
   which gives us the requested prototype solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Closure

set_option autoImplicit false

noncomputable section
section
open scoped Ultra.UPar

open Ultra Param
open scoped ContDiff FastInstances

/-! ## Soundness of the enhanced ball -/

lemma stdB : Std YY b := by upar
lemma posB : Ev (0 < b) := by upar
lemma nnB : Ev (0 ≤ b) := posB.mono le_of_lt
lemma stdN : Std YY (S+1000) := by upar

lemma detector [Clock] [ClockOK] [Scale] {x : Hy (V 4)} {l : Hy (List (Fin 4))}
    (hx : InCh x) (sl : Std YY l.length) :
    Detector (Ch b) ChPath (x 0) (fun f : Fld => pds l f x) where
  add _ hf hg := (((hf.typed hx).jet sl).cd.and ((hg.typed hx).jet sl).cd).mono
    (fun g => pds_add g.1 g.2)
  smul _ _ _ := .of_forall (pds_const_smul _)
  raw := by
    refine ⟨-(l.length * b), by ustd [sl, stdB], fun a _ f hf => ?_⟩
    exact ((hf.typed hx).pds sl).val
  path sa hz p := p.pds hz stdB sa nnB sl x hx (Zone.refl hx.ok _)

public theorem provideForce : ForceAPI where
  sound := by
    refine (Ch.sound nnB).enhance local_Force (fun _ h => h.1) ?_
    intro a f _ hf test
    refine ⟨hf, DiskJet.mk fun x hx => Jet.of_pds stdN ((hf.typed hx).jet stdN).cd ?_⟩
    intro l hl
    have h : Reward Force (fun f => pds l f x) 0 :=
      fun a _ f hf => by simpa only [mul_zero, sub_zero, add_zero] using (hf.2.jet hx).val_pds hl
    simpa only [mul_zero, sub_zero, add_zero] using
      test _ hx.alive _ (detector hx (stdN.of_le hl)) 0 (.const _) h
  raised hf sa sk := hf.2.raise hf.1 stdN sa stdB nnB sa sk

/-! ## Splice estimates -/

local notation "N" => (S + 1000 : ℕ)
local notation "goal" => ((A : ℝ) + 1)

-- Target detector price.

local notation "fee(" r ")" => (goal + 4 * 1 + N * r)

lemma stdA : Std YY (fun [UIdx] => (A : ℝ)) := by upar
lemma stdFee : Std YY fee(b) := by upar
lemma posFee : Ev (0 < fee(b)) := by upar
lemma bOne : Ev (b ≤ 1) := by upar
lemma oneNN : Ev ((0 : ℝ) ≤ 1) := .of_forall zero_le_one

variable [Clock] [Drum] [Servo]

structure Test (R f H : Hy Fld) : Prop where
  force : Force A R
  impulse : Ch 1 (10*S) f
  soft : SoftLaw R
  hard : HardLaw R f H

namespace Test

variable {R f H : Hy Fld} (t : Test R f H)
include t

local notation "B₁" => Bsoft R
local notation "U₁" => pickup (Bsoft R) H

lemma soft_ch : Ch 1 0 B₁ :=
  t.soft.bound.mono_p (by upar)

lemma overlap : Ch 1 0 (B₁ - H) :=
  t.soft_ch.sub t.hard.bound

variable [ClockOK]

section
variable [FocusTheory] [Scale] {x k : Hy (V 4)} {r : Hy ℝ}

lemma overlap_pays (hx : InCh x) (hk : Freq k r) (hr : Ev (b ≤ r)) :
    Pays (B₁ - H) x k (fee(b) + 2 + 4 * 1) := by
  by_cases lo : Ev (r ≤ 1.1*b)
  · simpa only [neg_sub] using ((t.hard.replay hx hk (hr.and lo)).mono
      (b := fee(b) + 2 + 4 * 1) (by upar [hr])).neg
  · have hi := (ev_not.mpr lo).mono lt_of_not_ge
    have h := t.soft.healthy.pays hx hk std_health (.const _) (.of_forall le_rfl) (.const _)
    simp only [sub_zero, zero_add] at h
    have gain := hi.mono (fun hr => mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg health))
    exact (h.mono (by upar [gain])).sub ((t.hard.high hx hk hi).mono (by upar))

end

variable [CbLow]

lemma splice : Ch 1 0 U₁ :=
  t.hard.bound.add ((t.overlap.low stdB posB).mono_p bOne)

lemma change_cost [FocusTheory] : Ch 1 (fee(b) + 2) (U₁ - B₁) := by
  have rough : Ch 1 0 (U₁ - B₁) := t.splice.sub t.soft_ch
  refine Ch.mk rough.cd fun x hx =>
    typed_of_pays hx.ok (.const _) oneNN (by upar) (rough.mic_typed hx (.const _)) ?_
  intro k r hk
  exact (pays_low_residual stdB posB hx (t.overlap.mic_mod hx (.const _)) hk
    (t.overlap_pays hx hk)).congr_ev (.of_forall (by intro; unfold pickup; abel))

local notation "margin" => (0.9 * (A : ℝ))

omit [ClockOK] [CbLow] in
lemma soft_close : DiskJet 2 0 margin (B₁ - Z₀) := by
  refine DiskJet.trans (g := Z (softN R))
    ((t.soft.close.of_le (by upar)).mono_top (by upar)) ?_
  exact ((DiskJet.of_le t.soft.valid.2 (by upar)).mono_cost (by upar)).congr_ev
    (z_sub.mono (fun e => (e _).symm))

variable [DrumOK]

lemma soft_firm : DiskFirm B₁ :=
  DiskFirm.perturb (f := Z₀) ⟨fun hx => hx.parade.firm⟩ t.soft_close (by upar) (by upar)

variable [FocusTheory]

omit [DrumOK] in
lemma change_disk : DiskJet 2 0 fee(b) (U₁ - B₁) :=
  (t.change_cost.disk_jet (.const _)).mono_top (by upar)

lemma close : Ch 1 margin (U₁ - Z₀) := by
  have disk := (t.change_disk.mono_cost (by upar)).trans t.soft_close
  have rough : Ch 1 0 (U₁ - Z₀) := t.splice.sub (ch_z₀.mono_p (by upar))
  exact rough.sharpen (.const _) (by upar) oneNN fun _ hx => disk.val hx

lemma buttoned : Buttoned 1 U₁ where
  std := .const _
  nonneg := oneNN
  ch := t.splice
  firm := (t.soft_firm.perturb t.change_disk stdFee posFee).firm

lemma accel_change : DiskJet 0 0 fee(b) (accel U₁ - accel B₁) :=
  t.soft_firm.accel_diff (t.soft.healthy.of_le (by upar)) t.change_disk (.const _) stdFee posFee

/-! ## The residual -/

local notation "D₁" => (accel U₁ - R - f)

variable [Scale] {x : Hy (V 4)}

lemma cd (hx : InCh x) : Ev (ContDiffAt ℝ ∞ D₁ x) := by
  filter_upwards [(t.buttoned.crisp hx).accel_cd, t.force.1.cd, t.impulse.cd]
    with _ h r i using (h.sub r.contDiffAt).sub i.contDiffAt

lemma typed (hx : InCh x) : Typed 1 0 D₁ x :=
  letI := hx.ok.fact
  ((t.buttoned.crisp hx).accel_typed.sub ((t.force.1.typed hx).mono bOne (by upar))).sub
    ((t.impulse.typed hx).mono_cost (by upar))

lemma low_pays (hx : InCh x) {k : Hy (V 4)} {r : Hy ℝ} (hk : Freq k r) (hr : Ev (r ≤ b)) :
    Pays D₁ x k fee(r) := by
  refine Pays.sub (Pays.trans ((t.accel_change.pays_val hx stdFee).mono (by upar [hr]))
    ((t.soft.accel_pays hx hk (by upar [hr])).mono (by upar [hr])))
    ((t.impulse.pays_val hx (by upar)).mono (by upar [hr]))

lemma new_jet (hx : InCh x) {p : Hy ℝ} {j : Hy ℕ} (sp : Std YY p) (sj : Std YY j)
    (h : ∀ r : Hy ℝ, Ev (0 ≤ r) → Ev (r ≤ b) → Ev (j * max (r-p) 0 ≤ N * r)) :
    Jet j p goal D₁ x := by
  refine jet_of_pays hx.ok (.const _) oneNN (by upar) sj sp
    ⟨0, .const _, fun _ m => t.typed (hx.mic m)⟩ ?_
  intro k r hk
  by_cases hr : Ev (r ≤ b)
  · exact (t.low_pays hx hk hr).mono
      ((h r (hk.nonneg hx.ok) hr).mono (fun h => add_le_add le_rfl h))
  · exact fun _ sa h => (t.hard.solved hx hk ((ev_not.mpr hr).mono lt_of_not_ge) sa h).elim

lemma germ (hx : InCh x) : Ev (Filter.EventuallyEq (nhds x) (full D₁) D₁) :=
  full_inCh hx (fun _ => t.cd)

omit [Scale] in
lemma sink : Force goal (full D₁) := by
  refine ⟨Ch.mk (full_cd _) (fun _ hx _ sj =>
    (t.new_jet hx stdB sj ?_).congr (t.germ hx)),
    DiskJet.mk fun _ hx => (t.new_jet hx (.const _) stdN ?_).congr (t.germ hx)⟩
  · intro r nn hr
    filter_upwards [hr, nn] with _ h nn
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) nn
  · intro r nn _
    exact nn.mono (fun nn => by rw [sub_zero, max_eq_left nn])

lemma solved (hx : InCh x) {k : Hy ℕ} (sk : Std YY k)
    (err : ∀ a : Hy ℝ, Std YY a → Force a (-full D₁ - R)) :
    jnorm k (accel U₁ - f) x ≺[powb] 1 := by
  refine hx.ok.negl_iff.mpr fun a sa => (Jet.zero_iff.mp ?_).bound
  let := hx.ok.fact
  have rough := (err (a + k*b) (by ustd [sa, sk, stdB])).1.neg.disk_jet sk
  have d : DiskJet k 0 a (-(-full D₁ - R)) := rough.mono_top (by upar)
  refine (d.jet hx).congr ?_
  filter_upwards [t.germ hx] with _ e
  filter_upwards [e] with y ey
  simp only [Pi.sub_apply, Pi.neg_apply, ey]
  abel

end Test

/-! ## Final solve -/

variable [ClockOK] [DrumOK] [CbLow] [FocusTheory] [ForceAPI] [Soft] [Hard]

public theorem solution_exists : ∃ p : Prototype, @Formal _ _ p := by
  obtain ⟨H, hard, regular⟩ := Hard.solution
  let ball : Hy Fld → Prop := Ch 1 (10*S)
  let field : Hy (Fld → Fld → Fld) := fun f R => pickup (Bsoft R) (H R f)
  let feedback : Hy (Fld → Fld → Fld) := fun f R => -full (accel (field f R) - R - f)
  have sound : Sound Force ChPath := ForceAPI.sound
  have test {f R : Hy Fld} (hf : ball f) (hr : Force A R) : Test R f (H R f) :=
    ⟨hr, hf, Soft.law hr, hard R f hr hf⟩
  have raised : Std YY goal := by upar
  have gain {f R : Hy Fld} (hf : ball f) (hr : Force A R) :
      Force goal (feedback f R) :=
    sound.neg raised (test hf hr).sink
  have path [Scale] {c : Hy ℝ} (ac : Alive c) {f : Hy (ℝ → Fld)}
      (hf : ∀ t : Hy ℝ, Lim t → ball (f t)) (pf : ChPath c f)
      {R : Hy (ℝ → Fld)} (hr : ∀ t : Hy ℝ, Lim t → Force A (R t)) (pr : ChPath c R) :
      ChPath c (fun t => field (f t) (R t)) ∧
      ChPath c (fun t => feedback (f t) (R t)) := by
    have ph := regular c R f ac hr pr hf pf
    have cases := fun t ht => test (hf t ht) (hr t ht)
    have g : ChPath c (fun t => field (f t) (R t)) :=
      ph.add (((Soft.path ac hr pr).2.1.sub ph).low stdB posB (.const _)
        (fun t ht => (cases t ht).overlap))
    have e := ((g.accel fun t ht => (cases t ht).buttoned).sub pr).sub pf
    exact ⟨g, (e.full_of fun t ht _ => (cases t ht).cd).neg⟩
  obtain ⟨R, hr, err, reg⟩ := sound.solve ball feedback 1 stdA (.const 1) (.of_forall one_pos)
    (fun _ hf _ h => sound.mono raised stdA (by upar) (gain hf h))
    (fun f hf => fun _ ac _ h p =>
      (path (f := fun _ => f) ac (fun _ _ => hf) (.const (by upar) hf) h p).2)
    (fun _ hf _ h => sound.sub raised (gain hf h) (gain hf (sound.zero stdA)))
  let : Prototype := ⟨fun f => field f (R f)⟩
  exact
    ⟨inferInstance, {
      bound := fun hf => (test hf (hr _ hf)).splice
      close := fun hf => (test hf (hr _ hf)).close
      solved := fun hf hx sk => (test hf (hr _ hf)).solved hx sk (err _ hf)
      path := fun ac hf pf => (path ac hf pf (fun t ht => hr _ (hf t ht))
        (reg _ ac _ hf (fun _ h p => (path ac hf pf h p).2))).1
    }⟩

@[instance_reducible, expose] public def providePrototype : Prototype :=
  solution_exists.choose

public theorem provideFormal : @Formal _ _ providePrototype :=
  solution_exists.choose_spec

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Closure.provideForce
  SmoothBranching.CPU.Closure.providePrototype
  SmoothBranching.CPU.Closure.provideFormal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Closure
