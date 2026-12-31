module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Compute.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Shoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecODE
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary

/-!
# FEAS computation of seam and slots near a red reference

First part of computing the red alignment and coordinates: everything
except coordinates.

* Classical convergence at the reference: `Valid` scene, with filter of
  near worlds (metric, seam phase, normalizations).
* Row analysis: `Fit`, giving transfer from the convergent picture at YY.
  `Site` for metric access. `Snap` for rates/slot data near a reference
  instant. `Short` for times near the main period interval.
* `Job`: FEAS layer. Compute trial shooting arcs as short ODE (`arc`).
  Solve the seam problem by residual search at fixed reference
  normalizations, then dilate. For long times wrap using an approximate
  quotient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Compute

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Ultra Feas CPU
open Param (YY ReaderLvl TicketLvl)
open Ultra.Budget (level)

structure Spec where
  a : ℕ
  P : ℝ
  U : Set (V 4)
  g₀ : Met
  e₀ : Phase

abbrev World := Met × Phase × Rates

abbrev World.g (i : World) := i.1
abbrev World.e (i : World) := i.2.1
abbrev World.d (i : World) := i.2.2

namespace Spec

variable (b : Spec)

def m : ℕ := b.a+8
def s (i : World) := readSlots b.a b.P i.g i.e i.d
def r (i : World) := read b.a b.P i.g i.e
def shot (i : World) : Shot b.a := (b.s i 0, b.r i)
def point (t : ℝ) := Frame.point b.g₀ b.e₀ t
def ref (d : Rates) : World := (b.g₀, b.e₀, d)
def legit (i : World) := Function.Periodic i.g (tx b.P 0) ∧ Fixed b.P i.g i.e

end Spec

structure Scene extends Spec where
  d₀ : Rates
  raw : Filter Met

structure Valid (σ : Scene) : Prop where
  base : Present σ.a σ.P σ.g₀ σ.e₀
  path : Through σ.g₀ σ.U 0 σ.e₀ σ.P
  norm : σ.d₀.normsOK
  lim : MetLimit σ.m σ.g₀ σ.U σ.raw id

namespace Scene

def o (σ : Scene) := σ.ref σ.d₀

def anchor (σ : Scene) : Anchor World :=
  ⟨((σ.raw ×ˢ 𝓝 σ.o.2) ⊓ 𝓟 {i | σ.legit i}) ⊔ pure σ.o, σ.o, le_sup_right⟩

def l (σ : Scene) := σ.anchor.l

end Scene

namespace Scene
variable (σ : Scene)

lemma snd : Tendsto Prod.snd σ.l (𝓝 σ.o.2) :=
  tendsto_sup.mpr ⟨tendsto_snd.mono_left inf_le_left, tendsto_pure_nhds _ _⟩

lemma d : Tendsto World.d σ.l (𝓝 σ.d₀) := σ.snd.snd_nhds

lemma self {p : World → Prop} (h : ∀ᶠ i in σ.l, p i) : p σ.o :=
  (eventually_sup.mp h).2

lemma two : 2 ≤ σ.m := by unfold Spec.m; omega

end Scene

namespace Valid

variable {σ : Scene} (h : Valid σ)
include h

lemma legit : ∀ᶠ i in σ.l, σ.legit i :=
  eventually_sup.mpr ⟨mem_inf_of_right (by simp), show σ.legit σ.o from ⟨h.base.periodic, h.base.toFixed⟩⟩

lemma mem {t : ℝ} (ht : t ∈ Icc 0 σ.P) : σ.point t ∈ σ.U :=
  h.path.mem t (by rwa [uIcc_of_le h.base.pos.le])

lemma climate : MetLimit σ.m σ.g₀ σ.U σ.l World.g := by
  let l : Filter World := (σ.raw ×ˢ 𝓝 σ.o.2) ⊓ 𝓟 {i | σ.legit i}
  have g : Tendsto World.g l σ.raw := tendsto_fst.mono_left inf_le_left
  change MetLimit _ _ _ (l ⊔ pure σ.o) _
  refine ⟨h.lim.op, h.lim.sliced, fun z hz => ?_, fun z hz => ?_⟩
  · rw [sup_prod, eventually_sup, pure_prod, eventually_map]
    exact ⟨(g.prodMap tendsto_id).eventually (h.lim.eventually_sliced z hz),
      (h.lim.op.eventually_mem hz).mono h.lim.sliced⟩
  · have a := (h.lim.metric z hz).reindex g
    have b : TendsCAt σ.m (pure σ.o) World.g σ.g₀ z :=
      a.contDiffAt.tendsCAt.congr (by rw [pure_prod, eventually_map]; exact .of_forall fun _ => rfl) .rfl
    refine ⟨a.contDiffAt, fun hk e => ?_, fun k hk => ?_⟩
    · rw [sup_prod, eventually_sup]
      exact ⟨a.eventually_contDiffAt hk e, b.eventually_contDiffAt hk e⟩
    · rw [sup_prod, tendsto_sup]
      exact ⟨a.tendsto_jet k hk, b.tendsto_jet k hk⟩

lemma follow :
    Follow σ.a σ.m σ.l (fun _ _ => σ.P) (fun i _ => i.g) (fun i _ => i.e)
      (fun _ => σ.P) (fun _ => σ.g₀) (fun _ => σ.e₀) (0 : ℝ) := by
  refine ⟨⟨.of_forall fun _ => h.base.periodic, tendsto_fst.eventually (h.legit.mono fun _ => And.left),
      tendsCAt_fixed⟩, h.base, fun t ht => ?_, .of_forall fun _ => h.base.toFixed,
    tendsto_fst.eventually (h.legit.mono fun _ => And.right),
    continuousAt_const, σ.snd.fst_nhds.comp tendsto_fst⟩
  have hz := h.mem ht
  have pr : Tendsto Prod.snd (𝓝 ((0 : ℝ), σ.point t)) (𝓝 (σ.point t)) := continuousAt_snd
  have sl : ∀ᶠ z in 𝓝 (σ.point t), Sliced (σ.g₀ z) :=
    (h.lim.op.eventually_mem hz).mono h.lim.sliced
  exact plotAt_of_sliced (tendsCAt_snd.andThen (h.climate.metric _ hz)) (by exact_mod_cast σ.two)
    (pr.eventually sl)
    ((tendsto_id.prodMap pr).eventually (h.climate.eventually_sliced _ hz))

variable [ReadingAPI]

def Align (b : Spec) (i : World) :=
  Aligned b.P i.g (b.r i) (b.s i) ∧ seam (b.s i) = i.e ∧ (b.s i 0).norms = i.d ∧ i.d.normsOK

lemma at_align : ∀ᶠ i in σ.l, Align σ.toSpec i := by
  have f := h.follow.facts σ.two
  have l : Tendsto (fun i => (i, (0 : ℝ))) σ.l (σ.l ×ˢ 𝓝 0) := tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [l.eventually f.eventually_present, l.eventually f.eventually_rayReg,
    σ.d.eventually h.norm.eventually] with i p g n
  obtain ⟨a, b, c⟩ := p.facts.slots (fun t ht => (g t ht).of_le
    (Nat.cast_le.mpr (by unfold Spec.m; omega))) n
  exact ⟨a, b, c, n⟩

lemma aligned : Align σ.toSpec σ.o := σ.self h.at_align

lemma pt (t) : (σ.s σ.o t).pt t = σ.point t := by
  rw [h.aligned.1.facts.pt, h.aligned.2.1]
  rfl

lemma slot (t) : TendsCAt 4 σ.l σ.s (σ.s σ.o) t := by
  have f := (h.follow.facts σ.two).tends_slots (k := 4) (by unfold Spec.m; omega)
    (tendsCAt_const σ.d) h.norm t
  exact (tendsCAt_fixed.prodMk tendsCAt_id).andThen f

lemma rates : Tendsto σ.r σ.l (𝓝 (σ.r σ.o)) :=
  ((h.follow.facts σ.two).tends_read (k := 0) σ.two).tendsto.comp
    (tendsto_id.prodMk tendsto_const_nhds)

lemma shot : Tendsto σ.shot σ.l (𝓝 (σ.shot σ.o)) :=
  ((h.slot 0).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)).prodMk_nhds h.rates

lemma plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (t) :
    PlotAt σ.m σ.l (fun i _ => i.g) (fun _ => σ.g₀) (x, (σ.s σ.o t).pt t) := by
  rw [h.pt]
  exact ((h.follow.facts σ.two).plot_all t).precomp (b := x) (f := fun _ => 0) tendsCAt_fixed

lemma arc (t : ℝ) :
    TendsCAt 1 σ.l (fun i p => arcOf i.g p.1 p.2) (fun p => arcOf σ.g₀ p.1 p.2) (σ.shot σ.o, t) ∧
    ∀ᶠ z in σ.l ×ˢ 𝓝 (σ.shot σ.o, t), z.2.2 ∈ existsTo z.1.g z.2.1 :=
  shot_tends (k := 1) σ.anchor h.aligned.1 (h.plot _) le_rfl
    (by unfold Spec.m; omega) tendsCAt_fst rfl tendsCAt_snd

def residual (b : Spec) (i : World) : Shot b.a → Shot b.a := residualOf b.P i.g i.d

lemma zero : ∀ᶠ i in σ.l, residual σ.toSpec i (σ.shot i) = 0 := by
  filter_upwards [h.at_align] with i a
  rw [residual, ←a.2.2.1]
  exact a.1.shot_zero

lemma residual_tends :
    TendsCAt 1 σ.l (residual σ.toSpec) (residual σ.toSpec σ.o) (σ.shot σ.o) :=
  ((((tendsCAt_id.prodMk tendsCAt_fixed).andThen (h.arc σ.P).1).sub tendsCAt_fst).prodMk
    ((tendsCAt_fst.andThen Slot.contDiff_norms.contDiffAt.tendsCAt).sub (tendsCAt_const σ.d)))

end Valid

section
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma compare_zero {ι : Type} {l : Filter ι} {f : ι → E → E} {g : E → E}
    {x : E} {u v : ι → E} (h : TendsCAt 1 l f g x)
    (inv : (fderiv ℝ g x).IsInvertible)
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x)) (e : ∀ᶠ i in l, f i (u i) = 0) :
    ∃ a : ℝ × ℝ, ∀ᶠ i in l,
      ‖f i (v i)‖ ≤ a.1 * ‖v i-u i‖ ∧ ‖v i-u i‖ ≤ a.2 * ‖f i (v i)‖ := by
  obtain ⟨A, hA⟩ := inv
  let d := ‖(A.symm : E →L[ℝ] E)‖₊⁻¹
  have : ∃ c > (0 : ℝ≥0), Subsingleton E ∨ c < d := by
    rcases A.subsingleton_or_nnnorm_symm_pos with hs|hp
    · exact ⟨1, zero_lt_one, .inl hs⟩
    · obtain ⟨c, hc, h⟩ := exists_between (inv_pos.mpr hp)
      exact ⟨c, hc, .inr h⟩
  obtain ⟨c, hc, hc'⟩ := this
  obtain ⟨r, hr, m⟩ := h.approximatesLinear (NNReal.coe_pos.mpr hc)
  rw [←hA] at m
  let B := (A : E →L[ℝ] E)
  refine ⟨(c+‖B‖, ↑((d-c)⁻¹)), ?_⟩
  have b := Metric.closedBall_mem_nhds x hr
  filter_upwards [e, m, hu b, hv b] with i hi m hu hv
  rw [← sub_zero (f i (v i)), ←hi]
  constructor
  · exact (norm_le_norm_sub_add _ (B (v i-u i))).trans
      ((add_le_add (m _ hu _ hv) (B.le_opNorm _)).trans_eq (add_mul _ _ _).symm)
  · rw [←dist_eq_norm, ←dist_eq_norm]
    have h : ApproximatesLinearOn (f i) (A : E →L[ℝ] E) (Metric.closedBall x r) c :=
      fun _ hz _ hy => m _ hy _ hz
    exact (h.antilipschitz hc').le_mul_dist ⟨_, hv⟩ ⟨_, hu⟩

end

local notation "Y" => level YY

namespace Track

variable {R : Type} {I E : R → Type} {ρ : Hy R} {l : ∀ r, Filter (I r)}
    {i : Family (I ρ)}

variable [∀ r, NormedAddCommGroup (E r)]

lemma close (h : Track ρ l i) (f : ∀ r, I r → E r) (x : ∀ r, E r)
    (e : Ev (Tendsto (f ρ) (l ρ) (𝓝 (x ρ)))) : ‖f ρ i - x ρ‖ ≺[Y] 1 := by
  have n := h.near (fun r i => ‖f r i-x r‖) (fun _ => 0) (filter_all _ => by
    simpa using ((¡e).sub (tendsto_const_nhds (x := x ρ))).norm)
  simpa using (nearAt_real_iff n.std).mp n.near

lemma bound (h : Track ρ l i) (f : ∀ r, I r → E r) (x : ∀ r, E r)
    (e : Ev (Tendsto (f ρ) (l ρ) (𝓝 (x ρ)))) : ‖f ρ i‖ ≲[Y] 1 :=
  (h.near (fun r i => ‖f r i‖) (fun r => ‖x r‖) (filter_all _ => (¡e).norm)).bound

lemma pair (h : Track ρ l i) (x : ∀ r, E r)
    {y : Family (E ρ)} (e : ‖y - x ρ‖ ≺[Y] 1) :
    Track ρ (fun r => l r ×ˢ 𝓝 (x r)) (i, y) :=
  h.prod (.of_dist h.std x (by simpa only [dist_eq_norm]))

lemma negligible (h : Track ρ l i) (x y : ∀ r, I r → E r) {b : Budget} (eb : Y ≤ b)
    (e : Ev (∃ a : ℝ × ℝ, ∀ᶠ i in l ρ,
      ‖y ρ i‖ ≤ a.1 * ‖x ρ i‖ ∧ ‖x ρ i‖ ≤ a.2 * ‖y ρ i‖)) :
    ‖x ρ i‖ ≺[b] 1 ↔ ‖y ρ i‖ ≺[b] 1 := by
  let f (r : R) (a : ℝ × ℝ) (i : I r) :=
    ‖y r i‖ ≤ a.1 * ‖x r i‖ ∧ ‖x r i‖ ≤ a.2 * ‖y r i‖
  obtain ⟨a, ha, he⟩ := (h.std.map fun r a => ∀ᶠ i in l r, f r a i).ev_exists.mp e
  have k := h.test (ha.map fun a r => f r a) he
  dsimp only [f] at k
  constructor
  · intro p
    ugrow [p, k.left, ((ha.map Prod.fst).level_bound.mono eb)]
  · intro p
    ugrow [p, k.right, ((ha.map Prod.snd).level_bound.mono eb)]

end Track

/-! ## Row analysis -/

structure Fit (σ : Hy Scene) (i : Hy World) : Prop where
  valid : Ev (Valid σ)
  tr : Track σ Scene.l i

structure Site (σ : Hy Scene) (i : Hy World) (z : Hy (V 4)) : Prop extends Fit σ i where
  near : ∃ x : Hy (V 4), Ev (x ∈ σ.U) ∧ NearStd YY x z

namespace Site

variable {σ : Hy Scene} {i : Hy World}
variable {z : Hy (V 4)} (h : Site σ i z)
include h

lemma inc {δ : Hy (V 4)} (e : ‖δ‖ ≺[Y] 1) : Site σ i (z+δ) :=
  let ⟨x, hx, n⟩ := h.near
  ⟨h.toFit, x, hx, Compute.inc n e⟩

lemma ok : Ev (z ∈ σ.U) ∧ ‖z‖ ≲[Y] 1 :=
  let ⟨_, hx, n⟩ := h.near
  ⟨n.near _ (h.tr.std.map (fun σ => σ.U)) (filter_all _ => (¡h.valid).lim.op.mem_nhds ¡hx),
    n.bound_norm⟩

lemma jet : JetAt Y σ.m 1 i.g z :=
  let ⟨_, hx, n⟩ := h.near
  (h.tr.jet (fun σ => σ.m) (fun _ => World.g) (fun σ => σ.g₀) n
    (filter_all _ => (¡h.valid).climate.metric _ ¡hx)).jet

lemma safe : SafeSlice (i.g z) := by
  obtain ⟨x, hx, n⟩ := h.near
  refine ⟨(h.tr.extra n).ev (fun _ y => Sliced (y.1.g y.2))
    (filter_all _ => (¡h.valid).climate.eventually_sliced _ ¡hx), σ.g₀ x,
    (filter_all _ => (¡h.valid).lim.sliced _ ¡hx), ?_⟩
  exact (h.tr.jet (fun σ => σ.m) (fun _ => World.g) (fun σ => σ.g₀) n
    (filter_all _ => (¡h.valid).climate.metric _ ¡hx)).value

lemma tape_bound : ‖tape σ.a i.g z‖ ≲[Y] 1 := by
  obtain ⟨x, hx, n⟩ := h.near
  refine (h.tr.extra n).bound (fun u y => tape u.1.a y.1.g y.2)
    (fun u => tape u.1.a u.1.g₀ u.2) ?_
  exact filter_all _ => by
    replace hx := (¡h.valid).climate.metric _ ¡hx
    have t := Tape.tc (n := 0) (x := ((0 : ℝ), x)) (¡h.valid).base.valid.one_le
      (tendsCAt_snd.andThen (hx.of_le (Nat.cast_le.mpr (by unfold Spec.m; omega))))
    exact ((tendsCAt_fixed.prodMk tendsCAt_id).andThen t).tendsto

lemma spatial : Around (σ.a+1) (fun v => i.g (z+tx 0 v)) (0 : Hy (V 3)) := by
  obtain ⟨x, hx, n⟩ := h.near
  intro δ e
  refine ((h.tr.extra n).jet (fun u => u.1.a+1) (fun _ y v => y.1.g (y.2+tx 0 v))
    (fun u v => u.1.g₀ (u.2+tx 0 v)) (Compute.inc (.const 0) e) ?_).jet
  exact filter_all _ => by
    dsimp only
    refine ((tendsCAt_const tendsto_snd).add ((contDiffAt_const (c := 0)).tx contDiffAt_id).tendsCAt).andThen
      (g := fun y : World × V 4 => y.1.g) (g₀ := σ.g₀) ?_
    simpa using (((¡h.valid).climate.metric _ ¡hx).of_le
      (Nat.cast_le.mpr (show σ.a+1 ≤ σ.m by unfold Spec.m; omega))).reindex
      (show Tendsto Prod.fst (σ.l ×ˢ 𝓝 x) σ.l from tendsto_fst)

end Site

attribute [local irreducible] Frame.field

structure Snap (σ : Hy Scene) (i : Hy World) (t₀ t : Hy ℝ) (r : Hy Rates)
    (s : Family (Slot σ.a)) : Prop extends Fit σ i where
  span : Ev (t₀ ∈ Icc 0 σ.P)
  nt : NearStd YY t₀ t
  nr : NearStd YY (σ.r σ.o) r
  ns : ‖s-σ.s σ.o t₀‖ ≺[Y] 1

namespace Snap

def vec (b : Spec) (i : World × Rates) (u : ℝ × Slot b.a) : Slot b.a :=
  Frame.field i.1.g i.2 u.1 u.2

variable [ReadingAPI]

lemma tends_vec {σ : Scene} (h : Valid σ) (t₀ : ℝ) :
    TendsCAt 1 (σ.l ×ˢ 𝓝 (σ.r σ.o)) (vec σ.toSpec) (vec σ.toSpec (σ.o, σ.r σ.o))
      (t₀, σ.s σ.o t₀) := by
  unfold vec
  exact TC.tc_field (l := σ.l ×ˢ 𝓝 (σ.r σ.o)) (n := 1) (x := (t₀, σ.s σ.o t₀)) (g := fun _ => σ.o.g)
    (gi := fun i _ => i.1.g) h.base.valid.one_le tendsCAt_fst
    (tendsCAt_const tendsto_snd) tendsCAt_snd
    (((h.plot (t₀, σ.s σ.o t₀) t₀).tends.of_le
      (Nat.cast_le.mpr (show 1 + σ.a ≤ σ.m by unfold Spec.m; omega))).reindex tendsto_fst)
    (h.aligned.1.good t₀).reg.sliced (h.aligned.1.ok t₀)

variable {σ : Hy Scene} {i : Hy World}
variable {t₀ t : Hy ℝ} {r : Hy Rates} {s : Family (Slot σ.a)}
    (h : Snap σ i t₀ t r s)
include h

omit [ReadingAPI] in
lemma slot :
    Track (σ, t₀) (fun x : Scene × ℝ => 𝓝 (x.1.s x.1.o x.2)) s :=
  .of_dist (h.tr.extra h.nt).std (fun x => x.1.s x.1.o x.2) (by simpa [dist_eq_norm] using h.ns)

omit [ReadingAPI] in
lemma timeSlot :
    Track (σ, t₀) (fun x : Scene × ℝ => 𝓝 (x.2, x.1.s x.1.o x.2)) (t, s) := by
  simp only [nhds_prod_eq]
  exact (Track.fixed _ h.slot.std h.nt.halo).prod h.slot

lemma reg :
    Ev (DifferentiableAt ℝ (vec σ.toSpec (i, r)) (t, s)) ∧
    ‖vec σ.toSpec (i, r) (t, s)‖ ≲[Y] 1 ∧ ‖fderiv ℝ (vec σ.toSpec (i, r)) (t, s)‖ ≲[Y] 1 := by
  have k := ((h.tr.lift h.nt.std).prod (Track.fixed
    (fun x => 𝓝 (x.1.r x.1.o)) h.slot.std h.nr.halo)).prod h.timeSlot
  refine ⟨k.ev (fun x y => DifferentiableAt ℝ (vec x.1.toSpec y.1) y.2)
    (filter_all _ => (tends_vec ¡h.valid _).eventually_differentiableAt le_rfl), ?_, ?_⟩
  · exact k.bound (fun x y => vec x.1.toSpec y.1 y.2)
      (fun x => vec x.1.toSpec (x.1.o, x.1.r x.1.o) (x.2, x.1.s x.1.o x.2))
      (filter_all _ => (tends_vec ¡h.valid t₀).tendsto)
  · exact k.bound (fun x y => fderiv ℝ (vec x.1.toSpec y.1) y.2)
      (fun x => fderiv ℝ (vec x.1.toSpec (x.1.o, x.1.r x.1.o)) (x.2, x.1.s x.1.o x.2))
      (filter_all _ => (tends_vec ¡h.valid t₀).tendsto_fderiv le_rfl)

lemma site : Site σ i (s.pt t) :=
  ⟨h.toFit, _, filter_all _ => by dsimp only; rw [(¡h.valid).pt]; exact (¡h.valid).mem ¡h.span,
   h.timeSlot.near (fun _ y => y.2.pt y.1) (fun x => (x.1.s x.1.o x.2).pt x.2)
     (filter_all _ => (Slot.cd_pt (k := 1) contDiffAt_snd contDiffAt_fst).continuousAt)⟩

lemma ok : Ev s.OK :=
  h.slot.ev (fun _ s => s.OK) (filter_all _ => ((¡h.valid).aligned.1.ok t₀).eventually)

lemma det : 1 ≲[Y] s.A.det :=
  ((h.slot.near (fun _ s => s.A.det) (fun x => (x.1.s x.1.o x.2).A.det)
     (filter_all _ => (Slot.contDiff_A (k := 1)).continuous.matrix_det.continuousAt)).order_one
       (filter_all _ => ((¡h.valid).aligned.1.ok t₀).det_ne)).2

end Snap

def Short (b : Hy Spec) (t : Hy ℝ) := ∃ t₀ : Hy ℝ, Ev (t₀ ∈ Icc 0 b.P) ∧ NearStd YY t₀ t

lemma Short.sub {b : Hy Spec} {t u : Hy ℝ} (h : Short b t) (e : Ev (u ∈ uIcc 0 t)) : Short b u := by
  obtain ⟨_, ht, n⟩ := h
  obtain ⟨x, s, m⟩ := NearStd.of_between (.const 0) n e
  exact ⟨x, filter_all _ => by
    have hs := (¡s)
    rw [uIcc_of_le (¡ht).1] at hs
    exact ⟨hs.1, hs.2.trans (¡ht).2⟩, m⟩

namespace Fit
variable {σ : Hy Scene} {i : Hy World}
variable [ReadingAPI] (h : Fit σ i)
include h

lemma aligned : Ev (Valid.Align σ.toSpec i) :=
  h.tr.ev (fun σ => Valid.Align σ.toSpec) (filter_all _ => (¡h.valid).at_align)

lemma rates : NearStd YY (σ.r σ.o) (σ.r i) :=
  h.tr.near (fun σ => σ.r) (fun σ => σ.r σ.o) (filter_all _ => (¡h.valid).rates)

lemma shot : ‖σ.shot i - σ.shot σ.o‖ ≺[Y] 1 :=
  h.tr.close (fun σ => σ.shot) (fun σ => σ.shot σ.o) (filter_all _ => (¡h.valid).shot)

lemma snap {t₀ t : Hy ℝ} (s : Ev (t₀ ∈ Icc 0 σ.P)) (n : NearStd YY t₀ t) :
    Snap σ i t₀ t (σ.r i) (σ.s i t) :=
  ⟨h, s, n, h.rates, (h.tr.extra n).close (fun x y => x.1.s y.1 y.2)
    (fun x => x.1.s x.1.o x.2) (filter_all _ => ((¡h.valid).slot _).tendsto)⟩

variable {p : Family (Shot σ.a)} (e : ‖p - σ.shot σ.o‖ ≺[Y] 1)
include e

lemma test (b : Budget) (eb : Y ≤ b) :
    ‖p - σ.shot i‖ ≺[b] 1 ↔ ‖Valid.residual σ.toSpec i p‖ ≺[b] 1 := by
  refine (h.tr.pair (fun σ => σ.shot σ.o) e).negligible (fun σ y => y.2 - σ.shot y.1)
    (fun σ y => Valid.residual σ.toSpec y.1 y.2) eb ?_
  exact filter_all _ => compare_zero ((¡h.valid).residual_tends.reindex tendsto_fst)
    ((¡h.valid).aligned.1.invertible _) ((¡h.valid).shot.comp tendsto_fst)
    tendsto_snd (tendsto_fst.eventually (¡h.valid).zero)

variable {t₀ t : Hy ℝ} (n : NearStd YY t₀ t)
include n

omit [ReadingAPI] in
lemma path : Track (σ, t₀) (fun x : Scene × ℝ => x.1.l ×ˢ 𝓝 (x.1.shot x.1.o, x.2)) (i, p, t) := by
  simp only [nhds_prod_eq]
  have k := h.tr.lift n.std
  exact k.prod ((Track.of_dist k.std (fun x => x.1.shot x.1.o) (by simpa [dist_eq_norm] using e)).prod
    (.fixed _ k.std n.halo))

lemma arc_deriv :
    Ev (HasDerivAt (arcOf i.g p) (Frame.field i.g p.2 t (arcOf i.g p t)) t) := by
  have l := (h.path e n).ev (fun _ y => y.2.2 ∈ existsTo y.1.g y.2.1)
    (filter_all _ => ((¡h.valid).arc t₀).2)
  exact filter_all _ => (arcOf_arc (¡h.valid).base.valid.two_le i.g p).deriv _ ¡l

lemma arc_snap (bt : Ev (t₀ ∈ Icc 0 σ.P)) {s : Family (Slot σ.a)}
    (es : ‖s - arcOf i.g p t‖ ≺[Y] 1) : Snap σ i t₀ t p.2 s := by
  have k := h.path e n
  refine ⟨h, bt, n, k.near (fun _ y => y.2.1.2) (fun x => x.1.r x.1.o)
    (filter_all _ => tendsto_snd.fst_nhds.snd_nhds), ?_⟩
  have z := k.close (fun _ y => arcOf y.1.g y.2.1 y.2.2)
    (fun x => x.1.s x.1.o x.2) (filter_all _ => by
      dsimp only
      rw [← ((¡h.valid).aligned.1.base_arc _).2]
      exact ((¡h.valid).arc t₀).1.tendsto)
  have m : Ev (‖s - σ.s σ.o t₀‖ ≤ ‖s - arcOf i.g p t‖ + ‖arcOf i.g p t - σ.s σ.o t₀‖ ∧
    0 ≤ ‖s - σ.s σ.o t₀‖) := filter_all _ => ⟨norm_sub_le_norm_sub_add_norm_sub .., norm_nonneg _⟩
  dsimp only at z
  ugrow [z, es, m.left, m.right]

end Fit

/-! ## FEAS -/

structure Job [Session] (p : Precision) (W : Work) (b : Hy Spec) (i : Var World) : Prop where
  req : RedRequest p W b.a b.P b.g₀ b.U b.e₀ i.g i.e
  dilation : DilationRequest p W i.d

/-- Per-row site of availability. -/
def OnSite (b : Hy Spec) (i : Hy World) (z : Hy (V 4)) :=
  ∃ d : Hy Rates, ∃ l : Hy (Filter Met), Site ⟨b, d, l⟩ i z

def AtSnap (b : Hy Spec) (i : Hy World) (t : Hy ℝ) (r : Hy Rates) (s : Family (Slot b.a)) :=
  ∃ d : Hy Rates, ∃ l : Hy (Filter Met), ∃ t₀ : Hy ℝ, Snap ⟨b, d, l⟩ i t₀ t r s

namespace Job

variable [Session] {p : Precision} {W : Work} {b : Hy Spec} {i : Var World}

local notation "C" => Comp (plan p) W
local notation "On" => Feas.Active W

variable (j : Job p W b i)
include j

lemma mono {W' : Work} (r : W' ⊒[model] W) : Job p W' b i := ⟨j.req.mono r, j.dilation.mono r⟩

lemma spec : Std YY b := by
  change Std YY (Spec.mk b.a b.P b.U b.g₀ b.e₀)
  have g := j.req.degree.mono (show ReaderLvl ≤ YY by decide)
  exact ((((g.map Spec.mk).app j.req.period₀).app j.req.region).app j.req.metric₀).app j.req.phase₀

lemma at_d [Point] (o : On) {d : Hy Rates} (v : Ev d.normsOK) (n : NearStd YY d i.d) :
    ∃ l : Hy (Filter Met), Fit ⟨b, d, l⟩ i := by
  obtain ⟨l, g, e⟩ := (j.req.scenery o).limit
  refine ⟨l, filter_all _ => ⟨¡j.req.present, ¡j.req.through, ¡v, ¡e⟩, ?_⟩
  let σ : Hy Scene := ⟨b, d, l⟩
  have s : Std YY σ := by unfold σ; ustd [j.spec, n.std, g.std]
  refine ⟨s, ?_⟩
  intro f hf he
  have w := g.prod ((j.req.close o).prod n).halo
  have a := w.ev (hf.map₂ s fun f σ i => σ.legit i → f σ i) (filter_all _ => by
    have t := (eventually_sup.mp ¡he).1
    rw [eventually_inf_principal] at t
    exact t)
  exact filter_all _ => (¡a) ⟨¡(j.req.periodic.ev o), ¡(j.req.fixed.ev o)⟩

lemma fit [Point] (o : On) : ∃ d : Hy Rates, ∃ l : Hy (Filter Met), Fit ⟨b, d, l⟩ i :=
  let ⟨_, h, n⟩ := j.dilation.close o
  ⟨_, j.at_d o h n⟩

lemma metric {z : Var (V 4)} (c : C z) (m : ∀ [Point], On → OnSite b i z) :
    C (i.g z) :=
  j.req.metric .rfl z c fun o => let ⟨_, _, s⟩ := m o; s.ok

lemma metric_inc {z : Var (V 4)} (c : C z) (m : ∀ [Point], On → OnSite b i z)
    (δ : Var (V 4)) (h : C δ) (e : ∀ [Point], On → ‖δ‖ ≺[Y] 1) :
    C (i.g (z+δ)) :=
  j.metric (c.add h) fun o =>
    let ⟨_, _, s⟩ := m o; ⟨_, _, s.inc (e o)⟩

lemma read_tape {z : Var (V 4)} (c : C z) (m : ∀ [Point], On → OnSite b i z) :
    C (tape b.a i.g z) := by
  unfold tape
  refine Comp.prod (.pi (c_coeffs j.req.degree _ ?_ ?_))
    (c_fderiv i.g (Spin.comp_single 0 .one) ?_ (j.metric_inc c m))
  · exact fun o => let ⟨_, _, s⟩ := m o; s.spatial
  · exact fun _ h e => j.metric_inc c m _ (c_tx .zero h)
      (fun o => by simpa [norm_tx] using e o)
  · intro _ o δ e
    obtain ⟨_, _, s⟩ := m o
    exact (s.inc e).jet.of_le (filter_all _ => Scene.two _)

lemma deg : Ev (2 ≤ b.a) := filter_all _ => (¡j.req.present).valid.two_le

variable [ReadingAPI] [InstantAPI] [SlotExecAPI]

lemma field_snap {t : Var ℝ} {r : Var Rates} {s : Vars (Slot b.a)}
    (ct : C t) (cr : C r) (cs : C s)
    (m : ∀ [Point], On → AtSnap b i t r s) :
    C (Frame.field i.g r t s) := by
  have k := j.read_tape (c_tx ct (c_X j.req.degree cs (x := 0) .zero))
    (fun o => let ⟨_, _, _, h⟩ := m o; ⟨_, _, h.site⟩)
  change C (tape b.a i.g (s.pt t)) at k
  refine (comp_factory j.req.degree j.deg k cr cs ?_).congr (.of ?_)
  · intro _ o
    obtain ⟨_, _, _, h⟩ := m o
    simp only [InstantAPI.fake_tape]
    exact ⟨h.site.safe, h.site.tape_bound, h.nr.bound_norm,
      h.slot.bound (fun _ => id) (fun x => x.1.s x.1.o x.2)
        (filter_all _ => tendsto_id), h.det⟩
  · intro _ o
    obtain ⟨_, _, _, h⟩ := m o
    exact filter_all _ => InstantAPI.factory_tape ¡j.deg ¡h.ok ¡h.site.safe.sliced
      ((¡h.site.jet.cd).of_le (Nat.cast_le.mpr (Nat.le_add_right b.a 8))) r

lemma arc {q : Vars (Shot b.a)} (cq : C q)
    (h : ∀ [Point], On → ∃ d : Hy Rates, ∃ l : Hy (Filter Met),
      Fit ⟨b, d, l⟩ i ∧ ‖q - b.shot (b.ref d)‖ ≺[Y] 1)
    {t : Var ℝ} (ct : C t) (e : ∀ [Point], On → Short b t) :
    C (arcOf i.g q t) := by
  refine Comp.ode_short (k := YY) (s := 0) (plan p) Param.YY_le_TicketLvl
    ((j.req.degree.mono (r_le p)).map (fun a => Nat.card (Coords.Index (Slot a))))
    (arcOf i.g q) (fun x => Frame.field i.g q.2 x.1 x.2) ?_ (ct.sub .zero) ?_ (.of ?_) ?_ ?_
  · simpa only [arcOf_zero] using cq.fst
  · intro _ o
    obtain ⟨_, _, n⟩ := e o
    simpa using n.bound
  · intro _ o
    rw [ev_forall]
    intro u
    rw [ev_imp]
    intro v
    obtain ⟨_, _, f, m⟩ := h o
    obtain ⟨_, _, n⟩ := (e o).sub v
    exact filter_all _ => (¡(f.arc_deriv m n)).hasDerivWithinAt
  · intro _ o u x v g
    obtain ⟨_, _, f, m⟩ := h o
    obtain ⟨_, k, n⟩ := (e o).sub v
    exact (f.arc_snap m n k g).reg
  · intro U r u x c cx v g
    simp only [sub_zero] at c
    refine (j.mono r).field_snap c (cq.snd.mono r) cx (fun o => ?_)
    obtain ⟨_, _, f, m⟩ := h (o.up r)
    obtain ⟨_, k, n⟩ := (e (o.up r)).sub (v.ev o)
    exact ⟨_, _, _, f.arc_snap m n k (g o)⟩

lemma solve {d : Hy Rates} (hd : Std YY d)
    (h : ∀ [Point], On → ∃ l : Hy (Filter Met), Fit ⟨b, d, l⟩ i) : C (b.shot i) := by
  have sd : SmallDim model (Shot b.a) := (j.req.degree.mono (r_le p)).map
    (fun a => Nat.card (Coords.Index (Shot a)))
  refine Comp.of_halo_residual (k := YY) (plan p) (show YY < TicketLvl by decide) sd sd
    (Valid.residual b i) ((j.spec.map₂ hd (fun b d => ‖b.shot (b.ref d)‖)).level_bound)
    (fun o => let ⟨_, f⟩ := h o; f.shot) ?_
    (fun o _ e => let ⟨_, f⟩ := h o; f.test e _ (poly p))
  intro U r q cq e
  have k := (j.mono r).arc cq
    (fun o => let ⟨_, f⟩ := h (o.up r); ⟨_, _, f, e o⟩)
    (j.req.period.mono r) (fun _ => ⟨_, filter_all _ => ⟨(¡j.req.present).pos.le, le_rfl⟩,
      .refl j.req.period₀⟩)
  exact Comp.prod (k.sub cq.fst)
    ((comp_slot j.req.degree cq.fst).norms.sub (j.dilation.comp.mono r))

end Job

lemma Snap.phase_sep [ReadingAPI] {σ : Hy Scene} {i : Hy World}
    {t₀ t : Hy ℝ} {r : Hy Rates} {s : Family (Slot σ.a)} (h : Snap σ i t₀ t r s) :
    (1 ≲[Y] s.c) ∧ (1 ≲[Y] rad s.ray.2) := by
  have a := h.slot.near (fun _ => Slot.c) (fun x => (x.1.s x.1.o x.2).c)
    (filter_all _ => (Slot.contDiff_c (k := 1)).continuous.continuousAt)
  have b := h.slot.near (fun _ s => rad s.ray.2) (fun x => rad (x.1.s x.1.o x.2).ray.2)
    (filter_all _ => continuous_rad.continuousAt.comp ((Slot.cd_ray (k := 1) contDiffAt_id
      ((¡h.valid).aligned.1.ok t₀)).continuousAt.snd))
  exact ⟨(a.order_one (filter_all _ => ((¡h.valid).aligned.1.ok t₀).c_pos.ne')).2,
    (b.order_one (filter_all _ => by simpa [Slot.ray] using ((¡h.valid).aligned.1.ok t₀).normal_ne 0)).2⟩

def World.unit (i : World) : World := (i.g, i.e, unitNorms)

lemma unitReq [Session] (p : Precision) (W : Work) : DilationRequest p W unitNorms :=
  ⟨Comp.prod .one (.prod (.pi_fixed fun _ => Comp.one) .zero),
   fun _ => ⟨_, filter_all _ => unitNorms_OK, .const _⟩⟩

namespace Job

variable [Session] {p : Precision} {W : Work} {b : Hy Spec} {i : Var World}

local notation "C" => Comp (plan p) W
local notation "On" => Feas.Active W

variable (j : Job p W b i)
include j

lemma unit : Job p W b i.unit := ⟨j.req, unitReq ..⟩

lemma aligned [ReadingAPI] : Here W (Valid.Align b i) :=
  .of fun o => let ⟨_, _, f⟩ := j.fit o; f.aligned

lemma snap [ReadingAPI] [Point] (o : On) {t : Hy ℝ} (e : Short b t) :
    AtSnap b i t (b.r i) (b.s i t) :=
  let ⟨_, bt, n⟩ := e
  let ⟨_, _, f⟩ := j.fit o
  ⟨_, _, _, f.snap bt n⟩

variable [ReadingAPI] [InstantAPI] [SlotExecAPI]

lemma shot : C (b.shot i) := by
  have c := j.unit.solve (.const unitNorms)
    (fun o => j.unit.at_d o (filter_all _ => unitNorms_OK) (.const _))
  refine Comp.prod (((comp_slot j.req.degree c.fst).dilate j.dilation.comp).congr ?_) c.snd
  exact here_all by
    have k := (¿j.unit.aligned)
    have e := k.1.facts.readSlots_dilate (¿j.aligned).2.2.2
    have r : i.d.ratio i.unit.d = i.d := by
      simp [Rates.ratio, World.unit, World.d, unitNorms, Rates.κ, Rates.b, Rates.ω]
    rw [k.2.1, k.2.2.1, r] at e
    exact congrFun e.symm 0

lemma slot_short {t : Var ℝ} (c : C t) (e : ∀ [Point], On → Short b t) :
    C (b.s i t) :=
  (j.arc j.shot (fun o => let ⟨_, _, f⟩ := j.fit o; ⟨_, _, f, f.shot⟩) c e).congr
    (here_all ((¿j.aligned).1.base_arc t).2)

lemma field_short {t : Var ℝ} (c : C t) (e : ∀ [Point], On → Short b t) :
    C (Frame.field i.g (b.r i) t (b.s i t)) :=
  j.field_snap c j.shot.snd (j.slot_short c e) (fun o => j.snap o (e o))

lemma phase : C i.e := by
  have h [Point] (o : On) := j.snap o (t := 0)
    ⟨_, filter_all _ => ⟨le_rfl, (¡j.req.present).pos.le⟩, .const _⟩
  have c := (comp_slot j.req.degree j.shot.fst).ray
    (fun o => let ⟨_, _, _, g⟩ := h o; g.phase_sep.1.mono (poly p))
    (fun o => let ⟨_, _, _, g⟩ := h o; g.det.mono (poly p))
  have d := (c.snd.dot c.snd).sqrt.inv (fun o =>
    let ⟨_, _, _, g⟩ := h o; g.phase_sep.2.mono (poly p))
  exact (show C (seam (b.s i)) from .prod c.fst (d.smul c.snd)).congr
    (here_all (¿j.aligned).2.1)

end Job

abbrev Spec.field (b : Spec) (i : World) (t : ℝ) :=
  Frame.field i.g (b.r i) t (b.s i t)

structure Echo (b : Spec) (i : World) (t u : ℝ) : Prop where
  slot : b.s i t = b.s i u
  field : b.field i t = b.field i u
  met (x : V 3) : i.g (tx t x) = i.g (tx u x)

lemma echo {b : Spec} {i : World} (a : Aligned b.P i.g (b.r i) (b.s i)) (t : ℝ) (n : ℤ) :
    Echo b i (t + ↑n*b.P) t := by
  have e := a.periodic.zsmul n
  simp only [zsmul_eq_mul] at e
  refine ⟨e t, ?_, fun x => ?_⟩
  · have d := (a.hasDerivAt (t + ↑n*b.P)).comp_add_const t _
    exact (d.congr_of_eventuallyEq (.of_forall fun t => (e t).symm)).unique (a.hasDerivAt _)
  · have p : Function.Periodic (fun t => i.g (tx t x)) b.P := by
      intro y
      simpa only [←tx_add, add_zero] using a.periodic_g (tx y x)
    simpa using p.zsmul n t

namespace Job
variable [Session] {p : Precision} {W : Work} {b : Hy Spec} {i : Var World}

local notation "C" => Comp (plan p) W
local notation "On" => Feas.Active W

variable (j : Job p W b i)
include j

lemma wrap [ReadingAPI] {t : Var ℝ} (c : C t) :
    ∃ u : Var ℝ, C u ∧ (∀ [Point], On → Short b u) ∧ Here W (Echo b i u t) := by
  have p₀ := NearStd.refl j.req.period₀
  have pos : Ev (0 < b.P) := j.req.present.mono Red.pos
  have d := c.div j.req.period (fun _ =>
    (p₀.order_one (pos.mono ne_of_gt)).2.mono (poly p))
  obtain ⟨z, cz, e⟩ := d.approx
  have f := cz.floor_int.feasible (plan p) (fun o => by
    have k : Ev (0 ≤ z-⌊z⌋ ∧ z-⌊z⌋ < 1) :=
      filter_all _ => ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
    ugrow [d.modest.bound o, neglig_iff.mp e o, k.left, k.right])
  refine ⟨_, c.sub (f.mul j.req.period), ?_, here_all by
    simpa [sub_eq_add_neg] using echo (¿j.aligned).1 t (-⌊z⌋)⟩
  intro _ o
  let v : Hy ℝ := (z-⌊z⌋) * b.P
  have m : Ev (v ∈ uIcc 0 b.P) := filter_all _ => by
    have p := (¡pos).le
    rw [uIcc_of_le p]
    exact ⟨mul_nonneg (Int.fract_nonneg z) p, mul_le_of_le_one_left p (Int.fract_lt_one z).le⟩
  obtain ⟨_, a, n⟩ := NearStd.of_between (.const 0) p₀ m
  refine ⟨_, filter_all _ => by simpa only [uIcc_of_le (¡pos).le] using ¡a, n.of_close ?_⟩
  have w : Ev (t-⌊z⌋*b.P-v = (t/b.P-z)*b.P) := filter_all _ => by
    dsimp only [v]
    rw [sub_mul (t/_), div_mul_cancel₀ _ (¡pos).ne']
    ring
  have err : t/b.P-z ≺[Y] 1 := fun g => neglig_iff.mp e o (g.mono (poly p))
  simp only [Real.dist_eq]
  ugrow [p₀.bound, err, w]

variable [ReadingAPI] [InstantAPI] [SlotExecAPI]

lemma slot {t : Var ℝ} (c : C t) : C (b.s i t) := by
  obtain ⟨_, d, e, f⟩ := j.wrap c
  exact (j.slot_short d e).congr (here_all (¿f).slot)

lemma field {t : Var ℝ} (c : C t) : C (b.field i t) := by
  obtain ⟨_, d, e, f⟩ := j.wrap c
  exact (j.field_short d e).congr (here_all (¿f).field)

end Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Compute
