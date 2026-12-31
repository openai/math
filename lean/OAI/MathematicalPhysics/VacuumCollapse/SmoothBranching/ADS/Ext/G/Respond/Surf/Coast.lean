module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Resolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Grade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Pricing and solving the regular wave equations

Reflecting proof. Here we set up profile estimates for the regular
equations and the linearizations in the wall collar. This is common
to the soft (no oscillation) and hard problems; the soft case uses
a trivial profile system.

* Estimates of the requisite differential polynomials, in particular
  at a background (with cheap lower order coefficients for the wave).
* A secant estimate: the differential-polynomial estimates also work
  in families, so we have bounds on planes.
* At a background, obtain linear solvers from profile theory.
* Propagation and linear uniqueness: compare systems at a perturbation
  of a background with systems at the background.
* Solve nonlinear via the graded inversion theorem.
* Estimates on the wall data from potentials.

Main results here are `Tour.respond`, uniqueness and Einstein
for `FoamSolution`, and `Tour.mixed_kernel` for linearized uniqueness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc Filter AxK Drums Profile
open scoped Matrix FastAdd

variable [Zoom]

abbrev FieldOn (I Y : Type) := I → Ang → KV 4 → Y

variable {I I₀ : Type} [Reps I I₀]

structure Venue (B : Shore) (P : Pad I) (a : I → Profile.Prism (KV 4)) : Prop where
  ready : B.Ready
  sound : Sound P B.M a

structure Tour (B : Shore) (P : Pad I) (a : I → Profile.Prism (KV 4)) : Prop
    extends Venue B P a where
  mirror : Mirror P B.M a atWall
  cert : a = (fun _ => .blank) ∨ (B.c = wallFee ∧ B.a = 3*σG ∧ Canon P B.r a B.baseKit.u)

variable {B : Shore} {P : Pad I} {a : I → Profile.Prism (KV 4)}
  {p q : ℝ}

section
variable {J J₀ : Type} [Reps J J₀] {Q : Pad J} {j : J → I}

lemma Venue.reindex (h : Venue B P a) (u : Q.Map P j) : Venue B Q (a ∘ j) :=
  ⟨h.ready, h.sound.reindex u⟩

lemma Tour.reindex (h : Tour B P a) (u : Q.Map P j) : Tour B Q (a ∘ j) where
  toVenue := h.toVenue.reindex u
  mirror := h.mirror.reindex u
  cert := by
    rcases h.cert with e | ⟨hc, hb, t⟩
    · left; rw [e]; rfl
    · exact .inr ⟨hc, hb, t.reindex u⟩

lemma Tour.at_param (h : Tour B P a) {i} (hi : i ∈ P.s) : Tour B soloPad (fun _ => a i) :=
  h.reindex (.const hi)

end

section
variable {x : KV 4}

lemma atWall_self (hx : z x = 0) : atWall x = x :=
  show setZ 0 x = x from hx ▸ setZ_self x

lemma wall_mem (hx : z x = 0) : x ∈ B.U :=
  ⟨0, .zero, by rw [hx, abs_zero]; zprice +sign []⟩

namespace Shore.Ready
variable [SpoolTheory] (h : B.Ready)
include h

lemma wall (hx : x ∈ B.U) : z (atWall x) = 0 :=
  h.belt.z_set hx (anchor_zero h.size)

lemma wall_near (hx : x ∈ B.U) : High B.r (atWall x - x) := by
  change High _ (setZ 0 x - x)
  rw [setZ, add_sub_cancel_left, sub_zero]
  zprice [price_z_yard hx, h.belt.fringe_dr.price hx, h.rate.2]

lemma blank : Tour B P (fun _ => .blank) where
  ready := h
  sound := .blank h.cozy (h.fee.trans (by show 4*σG ≤ 1; rarith))
  mirror := .blank (map_atWall h.size h.belt.rate) fun x hx y hy => by
    have k := h.cozy.sub hx hy
    rw [cord_yard_iff (wall_mem (h.wall hx)), h.wall hx, h.wall k, sub_self]
    exact ⟨(h.wall_near k).sub_trans (hy.1.sub_trans (h.wall_near hx).sub_symm), .zero⟩
  cert := .inl rfl

end Shore.Ready
end

section
variable [Profile.Theory]

/-! ## Differential polynomial estimates -/

abbrev Shore.kit (B : Shore) (A : KV 4 → Paint K) := potKit B.s A

variable {y : FieldOn I (Paint K)}

namespace Shore.Ready
variable (h : B.Ready)
include h

lemma baseStitch [ArcTheory] [SpoolTheory] :
    Stitch P B.M a swell (fun _ _ => B.y₀) :=
  .soft h.base.right

variable [FrameTheory]

lemma basic {v : Scalar} (hv : Basic v) :
    Stitch P B.M a 0 (fun i θ => v (B.kit (y i θ))) :=
  let f := h.framed
  let w := f.velvet
  match hv with
  | .rate => .const f.rate
  | .rate_inv => .const f.rate_inv
  | .spin => .const f.spin
  | .sdir j => .soft (h.velvet (w.direction.apply j)).right
  | .srad => .soft (h.velvet w.radius).right
  | .srad_inv => .soft (h.velvet w.radius_inv).right
  | .omega => .soft (h.velvet w.scale).right
  | .sin => .soft (h.velvet w.sin).right
  | .sin_inv => .soft (h.velvet w.sin_inv).right

omit [Profile.Theory] in
lemma cloth_fringe {x} (m : P.Map B.M.pad x) {f : I → Paint K} (k : Fringe P 0 f) :
    Fringe P 0 (fun i => B.s.seed.drum.fabricAt (x i) (f i)) := by
  let w := h.framed.velvet
  have co j : Fringe P 0 (fun i => B.s.seed.drum.coframe (x i) (f i) j) := by
    have a := ((h.velvet (w.coframe.apply j)).comp m)
    have b := (k.apply j).mulVec ((h.velvet w.X).comp m)
    rw [zero_add] at b
    simpa [Drum.coframe, Matrix.add_mulVec, add_assoc] using a.add b
  have g i := ((h.velvet (w.scale.dif (.const (price_basis i)))).comp m)
  refine .matrix fun i j => ?_
  have b := (Fringe.const form_price).mulVec (co j)
  rw [zero_add] at b
  exact (((co i).dot b).add ((g i).mul (g j))).mono (zero_add _).ge

variable [Drums.Theory] [ArcTheory]

lemma u (hy : Stitch P B.M a swell y) :
    Stitch P B.M a 0 (fun i θ => (B.kit (y i θ)).u) := by
  refine hy.nonlinear (half_lt_self swell_pos) (fun _ x t =>
    (B.s.seed.drum.fabricAt x t)⁻¹) ?_
  have k : Fringe (Pad.whole (disc (swell/2) 0)) (swell/2) (id : Paint K → _) :=
    .whole .id (fun _ ht => by rw [mem_disc, sub_zero] at ht; exact ht.price) .id
  refine (h.cloth_fringe (.comp .right .left) ((k.mono (half_pos swell_pos).le).right)).invMatrix ?_
  exact fun _ ht =>
    (fabric_cheap h.framed (h.around ht.1.2) (half_pos swell_pos) (k.price ht.2)).2.1.low

end Shore.Ready

namespace Venue
variable [FrameTheory] [Drums.Theory] [SpoolTheory] (h : Venue B P a)
include h

lemma fit (hy : Stitch P B.M a swell y) {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ B.U) :
    (B.kit (y i θ)).FitAt x :=
  h.ready.fit hx (hy.holAt h.sound hi θ hx) (hy.price _ hi θ _ hx)

lemma soundAt (hy : Stitch P B.M a swell y) {i} (hi : i ∈ P.s) (θ)
    (hs : ∀ x ∈ B.U, Drum.skew (y i θ x) = y i θ x)
    {x} (hx : x ∈ B.U) :
    (B.kit (y i θ)).SoundAt x :=
  ⟨h.fit hy hi θ hx, (h.ready.eventually hx).mono hs⟩

variable [ArcTheory]

open Cal (D) in
lemma poly_at (hy : Stitch P B.M a swell y) (hq : 0 ≤ q)
    (jets : ∀ (j : PaintIx) (c d : Fin 4),
      let f := fun i θ x => paintRow j (y i θ x)
      Stitch P B.M a (-q) (fun i θ => D d (f i θ)) ∧
      Stitch P B.M a (-2*q) (fun i θ => D c (D d (f i θ))))
    {n v} (k : Poly n v) :
    Stitch P B.M a (-n*q) (fun i θ => v (B.kit (y i θ))) := by
  induction k with
  | rat r =>
    norm_num
    exact .const (by rw [← map_ratCast K.real]; zprice [])
  | basic k =>
    norm_num
    exact h.ready.basic k
  | A j =>
    norm_num
    exact ((hy.apply j.1).entry j.2.1 j.2.2.1).mono swell_pos.le
  | u c d =>
    norm_num
    exact (h.ready.u hy).entry c d
  | dA d j =>
    norm_num
    exact (jets j d d).1
  | ddA c d j =>
    rw [Nat.cast_ofNat]
    exact (jets j c d).2
  | target j =>
    change Stitch P B.M a _ (fun _ _ x => gaugeRow j (B.baseKit.target x))
    norm_num
    exact .soft (((h.ready.target.entry j.1 j.2.1).mono (by price [h.ready.size, hq])).right)
  | dtarget c j =>
    change Stitch P B.M a _ (fun _ _ => D c (fun x => gaugeRow j (B.baseKit.target x)))
    norm_num
    exact .soft (((h.ready.dtarget j c).mono (by price [hq])).right)
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb =>
    rw [Nat.cast_add, neg_add, add_mul]
    exact ha.mul hb
  | mono _ e ha => exact ha.mono (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr e)) hq)
  | congr _ e ha => exact ha.congr fun _ hi θ _ hx => e _ _ (h.fit hy hi θ hx)

lemma poly (hy : Stitch P B.M a swell y) {n v} (k : Poly n v) :
    Stitch P B.M a (-n*ΛG) (fun i θ => v (B.kit (y i θ))) := by
  refine h.poly_at hy (by rarith) ?_ k
  intro j c d
  have f := ((hy.apply j.1).entry j.2.1 j.2.2.1).diff h.sound (price_basis d)
  exact ⟨f.mono (by price [swell_pos]),
    (f.diff h.sound (price_basis c)).mono (by price [swell_pos])⟩

lemma cloth (hy : Stitch P B.M a swell y) :
    Stitch P B.M a 0 (fun i θ => (B.kit (y i θ)).g) :=
  .matrix fun i j => (h.poly hy (Drums.Theory.weights.g i j)).mono (by norm_num)

lemma wave (hy : Stitch P B.M a swell y) :
    Stitch P B.M a (-2*ΛG) (fun i θ => (B.kit (y i θ)).wave) :=
  .pi fun i => .matrix fun j k => (h.poly hy
    (Drums.Theory.weights.wave (i, j, k, ()))).mono (by rw [Nat.cast_ofNat])

lemma gauge (hy : Stitch P B.M a swell y) :
    Stitch P B.M a (-ΛG) (fun i θ => (B.kit (y i θ)).gauge) :=
  .matrix fun i j => (h.poly hy (Drums.Theory.weights.gauge (i, j, ()))).mono (by norm_num)

lemma tone (hy : Stitch P B.M a swell y) :
    Stitch P B.M a (-ΛG) (fun i θ => (B.kit (y i θ)).tone) := by
  have r j := (h.poly hy (Drums.Theory.weights.tone j)).mono
    (show -ΛG ≤ _ by norm_num)
  change Stitch _ _ _ _ (fun i θ x => ( ((B.kit (y i θ)).tone x).1,
    ((B.kit (y i θ)).tone x).2))
  exact .pair (.pi fun i => .pi fun j => .pi fun k => r (.inl (i, j, k, ())))
    (.pi fun i => .pi fun j => r (.inr (i, j, ())))

variable {J : Type} [Finite J] {C : Coeff J}

lemma op (c : C.Polynomial) (hy : Stitch P B.M a swell y)
    {v : I → Ang → J → KV 4 → K}
    (hv : ∀ j, Stitch P B.M a p (fun i θ => v i θ j)) (k) :
    Stitch P B.M a (p-2*ΛG) (fun i θ => C.op (B.kit (y i θ)) (v i θ) k) := by
  let := Fintype.ofFinite J
  unfold Coeff.op
  simp only [finsum_eq_sum_of_fintype]
  refine .add (.add (.sum (fun m _ => .sum (fun n _ => ?_)))
    (.sum (fun m _ => .sum (fun j _ => ?_)))) (.sum (fun j _ => ?_))
  · exact (((h.ready.u hy).entry m n).mul
      (((hv k).diff h.sound (price_basis n)).diff h.sound (price_basis m))).mono (by rarith)
  · exact ((h.poly hy (c.first m k j)).mul ((hv j).diff h.sound (price_basis m))).mono
      (by rw [Nat.cast_one]; rarith)
  · exact ((h.poly hy (c.zero k j)).mul (hv j)).mono (by rw [Nat.cast_ofNat]; rarith)

lemma lin {L : Systems} (l : Laws L) {v} (hv : Stitch P B.M a p v) :
    Stitch P B.M a (p-2*ΛG) (fun i θ => L.linOp B.baseKit (v i θ)) :=
  .pi fun i => .matrix fun j k => h.op l.lin h.ready.baseStitch
    (v := fun i θ j x => paintRow j (v i θ x)) (fun j => (hv.apply j.1).entry j.2.1 j.2.2.1) (i, j, k, ())

end Venue

/-! ## Secant estimates

Perturbations have high price; amplify to price 1 and estimate
in analytic planes at that larger width.
-/

private abbrev plain := Pad.whole (disc 0 (0 : K × K))

omit [Profile.Theory] in
private lemma plain_fringe : Fringe plain 0 (id : K × K → _) :=
  .whole .id (fun _ ht => by rw [mem_disc, sub_zero] at ht; exact ht.price) .id

variable [ArcTheory] [SpoolTheory]
private lemma Shore.Ready.plane (b : B.Ready) {v w : FieldOn I (Paint K)}
    (hv : Stitch P B.M a q v) (hw : Stitch P B.M a p w)
    {i} (hi : i ∈ P.s) :
    Stitch plain B.M (fun _ => a i) swell (fun t θ =>
      B.y₀ + (t.1 • mon (-(q-1)) • v i θ + t.2 • mon (-(p-1)) • w i θ)) := by
  have V := hv.reindex (Q := plain) (.const hi)
  have W := hw.reindex (Q := plain) (.const hi)
  have t : Stitch plain B.M (fun _ => a i) 0 (fun t _ _ => t) := .soft plain_fringe.left
  exact b.baseStitch.add
    (((t.fst.smul ((Stitch.const (.mon _)).smul V)).mono (by unfold swell; rarith)).add
     ((t.snd.smul ((Stitch.const (.mon _)).smul W)).mono (by unfold swell; rarith)))

variable [FrameTheory] [Drums.Theory]

/-- On this ball the nonlinearity is good enough to gain more
than the linear inversion loss. -/
abbrev chop : ℝ := 10^60

omit [Zoom] [ArcTheory] [SpoolTheory] [FrameTheory] [Drums.Theory] [Profile.Theory] in
lemma chop_swell : swell ≤ chop := by unfold chop swell; rarith

namespace Venue
variable (h : Venue B P a) {v w : FieldOn I (Paint K)}
include h

lemma secant (hp : chop ≤ p) (hv : Stitch P B.M a chop v) (hw : Stitch P B.M a p w)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ B.U) :
    Price (p+10^55) (
      (B.kit (B.y₀ + (v i θ + w i θ))).wave x -
      (B.kit (B.y₀ + v i θ)).wave x -
      difZ (fun A => (B.kit A).wave x) B.y₀ (w i θ)) := by
  let f := fun A => (B.kit (B.y₀ + A)).wave x
  have u := h.reindex (Q := plain) (.const hi)
  have k := ((u.wave (h.ready.plane hv hw hi)).physical u.sound).fixRight
    (y := (θ, x)) ⟨trivial, hx⟩
  have a : SecantPlane f (-2*ΛG) (chop-1) (v i θ) (p-1) (w i θ) :=
    ⟨fun _ hg hd => k.arc ⟨hg, hd⟩, fun _ ht => k.price ht⟩
  have d : difZ (fun A => (B.kit A).wave x) B.y₀ (w i θ) = difZ f 0 (w i θ) :=
    difZ_congr_line (.of_forall fun _ => by rw [zero_add])
  rw [d]
  exact (a.price_secant (by unfold chop; rarith) (sub_le_sub hp le_rfl)).mono
    (by unfold chop; rarith)

lemma op_sub {J : Type} [Finite J] {C : Coeff J} (c : C.Polynomial)
    (hw : Stitch P B.M a chop w)
    {f : I → Ang → J → KV 4 → K} (hf : ∀ j, Stitch P B.M a p (fun i θ => f i θ j))
    {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ B.U) (j) :
    Price (p+10^55)
      (C.op (B.kit (B.y₀ + w i θ)) (f i θ) j x - C.op B.baseKit (f i θ) j x) := by
  let g := fun A => C.op (B.kit (B.y₀ + A)) (f i θ) j x
  have u := h.reindex (Q := plain) (.const hi)
  have m := h.ready.plane (q := chop) (v := 0) .zero hw hi
  have k := ((u.op c m (v := fun _ => f i) (fun j => (hf j).reindex (.const hi)) j).physical
    u.sound).fixRight (y := (θ, x)) ⟨trivial, hx⟩
  have a : SecantPlane g (p-2*ΛG) (chop-1) 0 (chop-1) (w i θ) :=
    ⟨fun _ hg hd => k.arc ⟨hg, hd⟩, fun _ ht => k.price ht⟩
  have pos : 0 < chop-1 := by unfold chop; rarith
  have e := a.price_sub pos pos
  simp only [g, zero_add, add_zero] at e
  exact e.mono (by unfold chop; rarith)

end Venue

/-! ## Bounds at the background and profile resolution -/

namespace Shore.Ready
variable (h : B.Ready)
include h

lemma cheap {n v} (k : Poly n v) :
    Fringe B.M.pad (-n*B.a) (v B.baseKit) := by
  have t := (h.blank (P := soloPad)).toVenue
  have s := t.poly_at h.baseStitch h.a_pos.le (fun j c d =>
    ⟨.soft (h.jets j c d).1.right, .soft (h.jets j c d).2.right⟩) k
  exact (s.blank_fringe 0).fixLeft (x := 0) trivial

lemma wallBounds {Y : Type} [Bins Y] {C : Coeff (Bins.Belt Y)} (c : C.Polynomial)
    {m} (eq : Set.EqOn B.baseKit.u m B.U) :
    WallBounds B.M B.a (pipe Y C B.baseKit m) where
  symm x hx := by
    change (m x).IsSymm
    rw [← eq hx]
    exact (Drum.fabric_symm ..).inv
  normal x hx := by
    change Low 0 (dr x ⬝ᵥ m x *ᵥ dr x)
    rw [← eq hx]
    have e : Price swell ((dr x ⬝ᵥ B.baseKit.u x *ᵥ dr x)-1) :=
      fabric_normal h.framed (h.around hx) (h.base.price hx)
    zprice [e, swell_pos]
  g := (Fringe.matrix (M := B.baseKit.u) (fun i j =>
    (h.cheap (.u i j)).mono (by norm_num))).congr eq
  j i u v := ((h.cheap (c.first i u v)).mono (by norm_num)).ofK
  k u v := ((h.cheap (c.zero u v)).mono (by rw [Nat.cast_ofNat])).ofK

end Shore.Ready

lemma Tour.key [ResolveTheory] (h : Tour B P a)
    (Y : Type) {Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
    [Module KC Y] [IsScalarTower K KC Y] [Bins Y] [Binned Y] [Racked Y]
    {C : Coeff (Bins.Belt Y)} (c : C.Polynomial) :
    WallKey P B.M a (pipe Y C B.baseKit B.baseKit.u).yy :=
  ResolveTheory.collar rfl h.ready.rate h.ready.fee h.sound h.mirror
    ⟨h.ready.a_pos, h.ready.room⟩ (h.ready.wallBounds c (fun _ _ => rfl)) h.cert

omit [Profile.Theory] [SpoolTheory] [FrameTheory] [Drums.Theory] in
lemma wallDesk (D : Mono.Desk I (KV 4)) {Y : Type} [Bins Y] {l : Mono.Coeff Y}
    (w : WallBounds D.M p l) (d : Fringe D.M.pad 0 dr) :
    Mono.CollarBound D p (fun _ => l) ∧ Mono.Normal D (fun _ => l.g) := by
  refine ⟨⟨fun _ _ _ hx _ => w.symm _ hx, w.g.right.cut,
    fun b r s => (w.j b r s).right.cut, fun r s => (w.k r s).right.cut⟩, ?_⟩
  have t := d.dot (w.g.mulVec d)
  rw [zero_add, zero_add] at t
  exact ⟨fun _ _ _ hx _ => (w.normal _ hx).ne_zero,
    ((t.inv w.normal).mono (neg_zero.symm.le)).right.cut⟩

omit [Profile.Theory] [ArcTheory] [SpoolTheory] [FrameTheory] [Drums.Theory] in
lemma real_eq {d : Day} (h : d.Sound) (r) :
    Set.EqOn (Shore.realDay d r).baseKit.u (fun x => (d.g x)⁻¹) Yard :=
  fun _ hx => congrArg Inv.inv (h.fabric _ (hall_sub hx)).symm

lemma toll {d : Day} (h : d.Sound) : ∃ l, Toll d l := by
  obtain ⟨L, l⟩ := Drums.Theory.systems
  let B := Shore.realDay d σG
  have b : B.Ready := Shore.real_ready h ⟨le_rfl, by rarith⟩
  let m := fun x => (d.g x)⁻¹
  refine ⟨pipe (Paint KC) L.lin B.baseKit m, rfl, ?_, ?_, ?_⟩
  · intro _ _ _ D r hr e
    have h' := Shore.real_ready h hr
    apply wallDesk D
    · rw [e]
      exact h'.wallBounds l.lin (real_eq h r)
    · rw [e]
      exact h'.belt.fringe_dr
  · intro x hx v hv hs
    rw [pipe_wash L _ (real_eq h σG hx).symm hv, ← true_lin l (b.base_sound hx) hv hs]
    rfl
  · exact fun hx _ hv hs => pipe_var l (b.base_sound hx) (real_eq h σG hx).symm hv hs

end

/-! ## Kernel of systems at a perturbed connection -/

open Tint (re wash)

section
variable {A Z : Type} [Tint Z A] [Prices A] [Prices Z] [Tint.Priced Z A]

omit [Zoom] in
lemma re_price {x : Z} (h : Price p x) : Price p (re x) :=
  (Tint.Priced.price_iff.mp h).1

omit [Zoom] in
lemma wash_price [AddCommGroup A] [PriceGroup A] [Hue A Z] {x : A} (h : Price p x) :
    Price p (wash x : Z) :=
  Tint.Priced.price_iff.mpr ⟨by rw [Tint.re_wash]; exact h, by rw [Tint.im_wash]; exact .zero⟩

end

section
variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
    {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
    [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A] [Tint.Priced Z A]

-- Also useful on wall profiles.

lemma re_stitch {f : FieldOn I Z} (h : Stitch P B.M a p f) :
    Stitch P B.M a p (re f) :=
  h.linearMap reLin (fun _ => re_price)

lemma wash_stitch [Hue A Z] {f : FieldOn I A} (h : Stitch P B.M a p f) :
    Stitch P B.M a p (wash f : FieldOn I Z) :=
  h.linearMap washLin (fun _ => wash_price)

end

section
variable [Profile.Theory] [ArcTheory] [SpoolTheory] [FrameTheory] [Drums.Theory] [ResolveTheory]
variable {y : FieldOn I (Paint K)}

omit [FrameTheory] [Drums.Theory] [ResolveTheory] in
lemma small_of_close (b : B.Ready)
    (e : Stitch P B.M a chop (fun i θ => y i θ - B.y₀)) :
    Stitch P B.M a swell y :=
  ((e.mono chop_swell).add b.baseStitch).congr
    (fun _ _ _ _ _ => sub_add_cancel ..)

namespace Tour
variable (h : Tour B P a)
include h

section
variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
    {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
    [Module KC Z] [IsScalarTower K KC Z] [Bins Z] [Binned Z] [Racked Z]
    [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A] [Tint.Priced Z A] [Hue A Z]
    {C : Coeff (Bins.Belt Z)}
    {v : FieldOn I A}

include Z₀

/-- Vanishing kernel of a homogeneous system (with zero data
or on fields with only mixed signals). We have an estimate at `B.y₀`.
Evaluated on a kernel element at `y`, the operator at `B.y₀`
gains more than it should (via `op_sub`). This can be iterated
to force vanishing.

Here `r` extracts scalar entries; `Z` is a complex version. -/
lemma kernel
    (close : Stitch P B.M a chop (fun i θ => y i θ - B.y₀))
    (c : C.Polynomial) (hv : Stitch P B.M a p v)
    (r : Bins.Belt Z → A → K)
    (real : ∀ j u, bin j (wash u) = KC.mk (r j u) 0)
    (zero : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, ∀ j,
      C.op (B.kit (y i θ)) (fun l t => r l (v i θ t)) j x = 0)
    (trace : ∀ i ∈ P.s,
      (∀ θ x, z x = 0 → Cache.traceZ (v i (double θ)) x = 0) ∨
      (∀ s : Signal, ¬ s.both → ∀ θ, ∀ x ∈ B.U, sectionOf s (v i) θ x = 0)) :
    ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, v i θ x = 0 := by
  let W : FieldOn I Z := wash v
  have k := h.key Z c
  have step (q) (w : Stitch P B.M a q W) : Stitch P B.M a (q+1) W := by
    have row j : Stitch P B.M a q (fun i θ x => r j (v i θ x)) := by
      let f : Z →ₗ[K] KC := ⟨⟨bin j, bin_add _⟩, bin_smulk _⟩
      refine (w.linearMap (KC.reₗ.comp f)
        (fun _ hx => (Racked.price_iff.mp hx j).1)).congr (fun _ _ _ _ _ => ?_)
      exact (congrArg KC.re (real _ _)).trans (KC.mk_re ..)
    refine w.reprice fun i hi => ?_
    have bulk θ x (hx : x ∈ B.U) : Price (q+1+lossG)
        ((pipe Z C B.baseKit B.baseKit.u).yy (W i θ) x) := by
      refine Racked.price_iff.mpr fun j => ?_
      rw [pipe_bin _ rfl (w.holAt h.sound hi θ hx)]
      have e t l : bin l (W i θ t) = _ := real l (v i θ t)
      simp only [e, KC.mk_re, KC.mk_im, op_zero]
      have d := h.toVenue.op_sub c close
        (f := fun i θ j x => r j (v i θ x)) row hi θ hx j
      rw [add_sub_cancel, zero i hi θ x hx j, zero_sub] at d
      exact ⟨(by simpa using (d.mono (by rarith : q+1+lossG ≤ _)).neg), by rw [KC.mk_im]; exact .zero⟩
    rcases trace i hi with t|t
    · rw [← add_sub_cancel_right (q+1) lossG]
      refine k.bound hi (w.at_param hi) bulk (fun θ x hx hx' => ?_)
      change Price _ (Cache.traceZ (wash (v i (double θ))) x)
      rw [wash_trace (hv.holAt h.sound hi _ hx), t _ x hx', wash_zero]
      exact .zero
    · rw [← add_sub_cancel_right (q+1) lossG]
      refine k.mixed hi (w.at_param hi) ?_ bulk
      intro s hs θ x hx
      change sectionOf s (fun θ x => washLin (v i θ x)) θ x = 0
      rw [← map_sectionOf, t _ hs _ _ hx, map_zero]
  have grow (n : ℕ) : Stitch P B.M a (p+n) W := by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]; exact wash_stitch hv
    | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact step _ ih
  intro i hi θ x hx
  refine eq_of_price (fun q => ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt (q-p)
  have k := re_price ((grow n).price i hi θ x hx)
  change Price _ (re (wash (v i θ x))) at k
  rw [Tint.re_wash] at k
  rw [sub_zero]
  exact k.mono (sub_le_iff_le_add'.mp hn.le)

end

lemma mixed_kernel
    (close : Stitch P B.M a chop (fun i θ => y i θ - B.y₀))
    (skew : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, Drum.skew (y i θ x) = y i θ x)
    {v} (hv : Stitch P B.M a p v)
    (hs : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, Drum.skew (v i θ x) = v i θ x)
    (mix : ∀ i ∈ P.s, ∀ s : Signal, ¬ s.both →
      ∀ θ, ∀ x ∈ B.U, sectionOf s (v i) θ x = 0)
    (zero : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U,
      difZ (fun A => (B.kit A).wave x) (y i θ) (v i θ) = 0) :
    ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, v i θ x = 0 := by
  obtain ⟨L, l⟩ := Drums.Theory.systems
  refine h.kernel close l.lin hv paintRow (fun _ _ => rfl) ?_ (fun i hi => .inr (mix i hi))
  intro i hi θ x hx j
  have sound := h.toVenue.soundAt (small_of_close h.ready close) hi θ (skew i hi θ) hx
  change paintRow j (L.linOp _ (v i θ) x) = 0
  rw [← true_lin l sound (hv.holAt h.sound hi θ hx)
    ((h.ready.eventually hx).mono (hs i hi θ))]
  change paintRow j (difZ (fun A => (B.kit A).wave x) (y i θ) (v i θ)) = 0
  rw [zero i hi θ x hx]
  rfl

/-- From reduced wave through subsidiary systems to Einstein. -/
lemma propagate
    (close : Stitch P B.M a chop (fun i θ => y i θ - B.y₀))
    (skew : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, Drum.skew (y i θ x) = y i θ x)
    (wave : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, (B.kit (y i θ)).wave x = 0)
    (wall : ∀ i ∈ P.s, ∀ θ x, z x = 0 → ∃ τ, (B.kit (y i (double θ))).WallAt τ x) :
    ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, (B.kit (y i θ)).ein x = 0 := by
  obtain ⟨L, l⟩ := Drums.Theory.systems
  have k := small_of_close h.ready close
  have sound i hi θ {x} (hx : x ∈ B.U) := h.toVenue.soundAt k hi θ (skew i hi θ) hx
  have g : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, (B.kit (y i θ)).gauge x = 0 := by
    refine h.kernel close l.gauge (h.toVenue.gauge k) gaugeRow (fun _ _ => rfl)
      (fun i hi θ x hx => l.op_gauge_zero (sound i hi θ hx)
        ((h.ready.eventually hx).mono (wave i hi θ)))
      (fun i hi => .inl (fun θ x hx => ?_))
    obtain ⟨_, w⟩ := wall i hi θ x hx
    have f := Drums.Theory.wall w
    refine Prod.ext f.gauge ?_
    have e := f.gauge_dif
    rw [wave i hi _ x (wall_mem hx)] at e
    simpa [Cache.traceZ] using e
  have yg : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, (B.kit (y i θ)).yang x = 0 :=
    fun i hi θ x hx => Kit.yang_zero (wave i hi θ x hx) ((h.ready.eventually hx).mono (g i hi θ))
  have t : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, (B.kit (y i θ)).tone x = 0 := by
    refine h.kernel close l.tone (h.toVenue.tone k) toneRow
      (fun j _ => by cases j <;> rfl)
      (fun i hi θ x hx => l.op_tone_zero (sound i hi θ hx)
        ((h.ready.eventually hx).mono (yg i hi θ)))
      (fun i hi => .inl (fun θ x hx => ?_))
    obtain ⟨_, w⟩ := wall i hi θ x hx
    exact Prod.ext (Drums.Theory.wall w).tone (w.difZ_tone (yg i hi _ x (wall_mem hx)))
  exact fun i hi θ x hx => (sound i hi θ hx).ein_zero ((h.ready.eventually hx).mono (t i hi θ))

end Tour

end

/-! ## Filtrations

Use stitched bulk and trace. For trace fields only values on
the wall matter; for bulk, only on the collar.
-/

abbrev EdgePair := Paint K × Paint K
abbrev Brush (I : Type) := FieldOn I (Paint K)
abbrev ChartData (I : Type) := Brush I × FieldOn I EdgePair

-- Cache instance for the grades.

@[reducible] local instance : AddCommGroup (Paint K) := inferInstance

namespace Shore

def paintGrade (B : Shore) (P : Pad I) (a : I → Profile.Prism (KV 4)) :
    Grade (Brush I) where
  fits := Stitch P B.M a
  zero := .zero
  sub h g := h.sub g
  mono := Stitch.mono

def wallGrade (B : Shore) (P : Pad I) (a : I → Profile.Prism (KV 4)) :
    Grade (FieldOn I EdgePair) where
  fits p f := Stitch P B.M (fun i => (a i).wall atWall) p (fun i θ x => f i θ (atWall x))
  zero := .zero
  sub h g := h.sub g
  mono h := h.mono

abbrev dataGrade (B : Shore) (P : Pad I) (a : I → Profile.Prism (KV 4)) :
    Grade (ChartData I) :=
  (B.paintGrade P a).prod (B.wallGrade P a)

lemma complete [Profile.Theory] :
    (B.paintGrade P a).Complete := by
  refine Grade.complete_fields (P.s ×ˢ Set.univ ×ˢ B.U)
    (fun f t => f t.1 t.2.1 t.2.2) (fun _ _ _ => rfl)
    (fun g => ⟨fun i θ x => g (i, θ, x), rfl⟩)
    (fun _ _ h _ ht => Stitch.price h _ ht.1 _ _ ht.2.2) ?_
  exact fun _ _ h => Stitch.limit fun q =>
    let ⟨f, k, e⟩ := h q
    ⟨f, k, fun i hi θ x hx => e (i, θ, x) ⟨hi, trivial, hx⟩⟩

lemma wallPrice {f} (h : (B.wallGrade P a).fits p f)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : z x = 0) :
    Price p (f i θ x) := by
  have e := Stitch.price h i hi θ x (wall_mem hx)
  rwa [atWall_self hx] at e

lemma Ready.wallZero [SpoolTheory] (b : B.Ready) {f}
    (e : ∀ i ∈ P.s, ∀ θ x, z x = 0 → f i θ x = 0) :
    (B.wallGrade P a).fits p f :=
  Stitch.zero.congr (fun i hi θ _ hx => (e i hi θ _ (b.wall hx)).symm)

lemma Ready.data_eq [SpoolTheory] (b : B.Ready) (g g' : ChartData I) :
    (∀ p, (B.dataGrade P a).fits p (g-g')) ↔
      (∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, g.1 i θ x = g'.1 i θ x) ∧
      (∀ i ∈ P.s, ∀ θ x, z x = 0 → g.2 i θ x = g'.2 i θ x) :=
  ⟨fun h =>
    ⟨fun _ hi θ _ hx => eq_of_price fun p => Stitch.price (h p).1 _ hi θ _ hx,
     fun _ hi θ _ hx => eq_of_price fun p => wallPrice (h p).2 hi θ hx⟩,
   fun ⟨e, w⟩ _ =>
    ⟨Stitch.zero.congr (fun i hi θ x hx => (sub_eq_zero.mpr (e i hi θ x hx)).symm),
     b.wallZero (fun i hi θ x hx => sub_eq_zero.mpr (w i hi θ x hx))⟩⟩

end Shore

/-- Bulk projection to skew. -/
def rim (v : Brush I) : Brush I :=
  fun i θ x => Drum.skew (v i θ x)

lemma rim_stitch {v} (hv : Stitch P B.M a p v) : Stitch P B.M a p (rim v) :=
  hv.linearMap Drum.skewLinear (fun _ => skew_price)

/-- Trace operators here already evaluate at the doubled angle;
as usual we don't restrict to the wall as part of the definition. -/
def sent (v : Brush I) : FieldOn I EdgePair :=
  fun i θ => Cache.traceZ (v i (double θ))

namespace Shore

omit [Reps I I₀]
variable (B)

def ground : Brush I := fun _ _ => B.y₀

def lin (L : Systems) (v : Brush I) : Brush I :=
  fun i θ => L.linOp B.baseKit (v i θ)

def wave (v : Brush I) : Brush I :=
  fun i θ => (B.kit (v i θ)).wave

def op (L : Systems) (v : Brush I) : ChartData I :=
  (B.lin L v, sent v)

/-- We want the nonlinear equation `wave` on skew unknowns. We also
want full (unrestricted) linear inversion. So we take corrections
on all entries, using `wave` for the skew part and simply the linear
equation on its complement.

Variable `v` perturbs `ground`. We target bulk RHS zero and wall
trace equal to the desired correction. -/
def nonlinear (L : Systems) (v : Brush I) : ChartData I :=
  (B.wave (B.ground + rim v) + (B.lin L v - rim (B.lin L v)), sent v)

end Shore

/-! ## Inversion -/

namespace Tour
variable [Profile.Theory] [ArcTheory] [SpoolTheory]
variable (h : Tour B P a) {v w : Brush I}
include h

lemma sent_fits (hv : Stitch P B.M a p v) :
    (B.wallGrade P a).fits (p-ΛG) (sent v) :=
  (hv.traceZ h.sound h.ready.belt.fringe_dr).collapse h.mirror.map h.mirror.prism

section
omit [SpoolTheory]

lemma sent_sub (hv : Stitch P B.M a p v) (hw : Stitch P B.M a q w)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : z x = 0) :
    sent (v-w) i θ x = sent v i θ x - sent w i θ x :=
  Prod.ext rfl ((hv.holAt h.sound hi _ (wall_mem hx)).difZ_sub
    (hw.holAt h.sound hi _ (wall_mem hx)) _)

lemma sent_add (hv : Stitch P B.M a p v) (hw : Stitch P B.M a q w)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : z x = 0) :
    sent (v+w) i θ x = sent v i θ x + sent w i θ x :=
  Prod.ext rfl ((hv.holAt h.sound hi _ (wall_mem hx)).difZ_add
    (hw.holAt h.sound hi _ (wall_mem hx)) _)

lemma sent_rim (hv : Stitch P B.M a p v)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : z x = 0) :
    sent (rim v) i θ x = Prod.map Drum.skew Drum.skew (sent v i θ x) :=
  Prod.ext rfl ((hv.holAt h.sound hi _ (wall_mem hx)).difZ_linear Drum.skewLinear _)

end

variable [FrameTheory] [Drums.Theory] {L : Systems} (l : Laws L)
include l

lemma grips [ResolveTheory] :
    Grips (B.paintGrade P a) (B.dataGrade P a) (B.op L) lossG where
  bound :=
    ⟨2*ΛG, fun _ _ hv => ⟨h.toVenue.lin l hv,
      (B.wallGrade _ _).mono (h.sent_fits hv) (by rarith)⟩⟩
  onto {p g} hg := by
    -- Solve complex system for washed sources, and take real part.
    obtain ⟨u, hu, e, t⟩ := (h.key (Paint KC) l.lin).solve (wash_stitch hg.1) (wash_stitch hg.2)
    refine ⟨re u, re_stitch hu, (h.ready.data_eq _ _).mpr ⟨?_, ?_⟩⟩
    · intro i hi θ x hx
      have k := e i hi θ x hx
      change _ = wash (g.1 i θ x) at k
      rw [pipe_paint L _ rfl (hu.holAt h.sound hi θ hx)] at k
      have z := congrArg re k
      rw [Tint.re_pack, Tint.re_wash] at z
      exact z
    · intro i hi θ x hx
      change Cache.traceZ (re (u i (double θ))) x = _
      rw [re_trace (hu.holAt h.sound hi _ (wall_mem hx)), t i hi θ x (wall_mem hx) hx]
      change re (wash (g.2 i θ (atWall x))) = _
      rw [Tint.re_wash, atWall_self hx]
  est {p q v} hv hg := by
    change Stitch _ _ _ _ _ at hv
    refine hv.reprice fun i hi θ x hx => ?_
    suffices k : Price (p-lossG) (wash (v i θ x)) by
      have e := re_price k
      rwa [Tint.re_wash] at e
    refine (h.key (Paint KC) l.lin).bound hi ((wash_stitch hv).at_param hi) ?_ ?_ θ x hx
    · intro ρ y hy
      change Price _ ((pipe _ _ _ _).yy (wash (v i ρ)) y)
      rw [pipe_wash L _ rfl (hv.holAt h.sound hi _ hy)]
      exact wash_price (Stitch.price hg.1 _ hi _ _ hy)
    · intro ρ y hy hy'
      change Price _ (Cache.traceZ (wash (v i (double ρ))) y)
      rw [wash_trace (hv.holAt h.sound hi _ hy)]
      exact wash_price (Shore.wallPrice hg.2 hi _ hy')

lemma slope :
    Slope (B.paintGrade P a) (B.dataGrade P a) (B.nonlinear L) (B.op L) chop (10^55) := by
  intro p hp v w hv hw
  refine ⟨?_, h.ready.wallZero ?_⟩
  swap
  · intro i hi θ x hx
    change sent (v+w) _ _ _ - sent v _ _ _ - sent w _ _ _ = _
    rw [h.sent_add hv hw hi θ hx, add_sub_cancel_left, sub_self]
  -- The secant defect is `wave` increment minus skew linear output.
  let r := rim v
  let s := rim w
  have z : rim (v+w) = r+s := funext fun _ => funext fun _ =>
    funext fun _ => map_add Drum.skewLinear _ _
  have k : Stitch P B.M a chop (v+w) :=
    Stitch.add hv (Stitch.mono hw hp)
  have e : Stitch P B.M a (-2*ΛG) (B.wave (B.ground+rim (v+w))) :=
    h.toVenue.wave (h.ready.baseStitch.add ((rim_stitch k).mono chop_swell))
  have e' : Stitch P B.M a (-2*ΛG) (B.wave (B.ground+r)) :=
    h.toVenue.wave (h.ready.baseStitch.add ((rim_stitch hv).mono chop_swell))
  have eL : Stitch P B.M a (-2*ΛG) (rim (B.lin L w)) :=
    (rim_stitch (h.toVenue.lin l hw)).mono (by unfold chop at hp; price [hp])
  have d : Stitch P B.M a (p+10^55)
      (B.wave (B.ground+rim (v+w)) - B.wave (B.ground+r) - rim (B.lin L w)) := by
    refine ((e.sub e').sub eL).reprice fun i hi θ x hx => ?_
    have t := h.toVenue.secant hp (rim_stitch hv) (rim_stitch hw) hi θ hx
    have l' : difZ (fun A => (B.kit A).wave x) B.y₀ (rim w i θ) = rim (B.lin L w) i θ x :=
      l.lin_eq (h.ready.base_sound hx) (Stitch.holAt hw h.sound hi _ hx)
    rw [l'] at t
    rw [z]
    exact t
  refine d.congr fun i hi θ x hx => ?_
  have sub : B.lin L (v+w) i θ x - B.lin L v i θ x = B.lin L w i θ x := by
    have a : B.lin L ((v+w)-v) i θ x = _ :=
      lin_sub L B.baseKit (k.holAt h.sound hi θ hx)
        (Stitch.holAt hv h.sound hi θ hx)
    rw [add_sub_cancel_left] at a
    exact a.symm
  change B.wave _ _ _ _ - B.wave (B.ground+rim v) _ _ _ - Drum.skewLinear (B.lin L w i θ x) =
    (B.wave _ _ _ _ + (B.lin L (v+w) i θ x - Drum.skewLinear _)) -
    (B.wave _ _ _ _ + (B.lin L v i θ x - Drum.skewLinear _)) -
    B.lin L w i θ x
  rw [add_sub_add_comm, sub_sub_sub_comm (B.lin L (v+w) i θ x), ← map_sub, sub,
    ← add_sub_assoc, sub_right_comm (_+_), add_sub_cancel_right]

lemma nonlinear_eq
    (hv : Stitch P B.M a p (v-B.ground))
    (skew : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, Drum.skew (v i θ x) = v i θ x)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ B.U) :
    (B.nonlinear L (v-B.ground)).1 i θ x = B.wave v i θ x := by
  let δ := v - B.ground
  have e : rim δ i θ =ᶠ[nhdsZ x] δ i θ :=
    (h.ready.eventually hx).mono fun t ht => by
      change Drum.skewLinear (v i θ t - B.y₀ t) = _
      rw [map_sub, Drum.skewLinear_apply, Drum.skewLinear_apply, skew i hi θ t ht, h.ready.skew]
      rfl
  have sym : B.lin L δ i θ x = rim (B.lin L δ) i θ x :=
    (linOp_congr L B.baseKit e.symm).trans
      (l.skew_comm (h.ready.base_sound hx) (hv.holAt h.sound hi θ hx))
  change B.wave (B.ground + rim δ) i θ x +
    (B.lin L δ i θ x - rim (B.lin L δ) i θ x) = _
  rw [sub_eq_zero.mpr sym, add_zero]
  exact wave_congr _ (e.mono fun t ht => by
    change B.y₀ t + rim δ i θ t = _
    rw [ht]
    exact add_sub_cancel _ _) .rfl

end Tour

abbrev Splash (I : Type) := FieldOn I (Potential K)

/-- Solution with full potential `f`, and proximity price `p`. -/
structure FoamSolution (B : Shore) (P : Pad I) (a : I → Profile.Prism (KV 4))
    (f : Splash I) (p : ℝ) (v : Brush I) : Prop where
  bound : chop ≤ p
  close : Stitch P B.M a p (v-B.ground)
  skew : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, Drum.skew (v i θ x) = v i θ x
  wave : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ B.U, B.wave v i θ x = 0
  wall : ∀ i ∈ P.s, ∀ θ x, z x = 0 →
    B.s.seed.drum.CauchyAt B.s.seed.charge (f i θ) (v i (double θ)) x

def Shore.trace (B : Shore) (f : Splash I) : FieldOn I EdgePair :=
  fun i θ x => (0, B.s.seed.drum.initial B.s.seed.charge (f i θ) x)

variable {f : Splash I} {v w : Brush I}

namespace FoamSolution
variable (e : FoamSolution B P a f p v)
include e

lemma near : Stitch P B.M a chop (v-B.ground) := e.close.mono e.bound

lemma trace {i} (hi : i ∈ P.s) (θ) {x} (hx : z x = 0) :
    sent v i θ x = B.trace f i θ x :=
  Prod.ext (e.wall i hi θ x hx).1 (e.wall i hi θ x hx).2

variable [Profile.Theory] [ArcTheory] [SpoolTheory]

lemma stitch (b : B.Ready) : Stitch P B.M a swell v :=
  small_of_close b e.near

variable [FrameTheory] [Drums.Theory] (h : Tour B P a)
include h

lemma sound {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ B.U) :
    (B.kit (v i θ)).SoundAt x :=
  h.toVenue.soundAt (e.stitch h.ready) hi θ (e.skew i hi θ) hx

lemma wallAt [Silk.Ward] {i} (hi : i ∈ P.s) (θ) {x} (hx : z x = 0) (k : HolAt (f i θ) x) :
    (B.kit (v i (double θ))).WallAt
      (Wall.stress B.s.seed.drum B.s.seed.charge (f i θ)) x :=
  Surf.wall h.ready.framed hx (e.sound h hi _ (wall_mem hx)) k (e.wall i hi θ)

lemma ein [Silk.Ward] [ResolveTheory]
    (k : ∀ i ∈ P.s, ∀ θ x, z x = 0 → HolAt (f i θ) x)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ B.U) :
    (B.kit (v i θ)).ein x = 0 :=
  h.propagate e.near e.skew e.wave
    (fun j hj θ y hy => ⟨_, e.wallAt h hj θ hy (k j hj θ y hy)⟩) i hi θ x hx

lemma solves {L} (l : Laws L) (q : ℝ) :
    (B.dataGrade P a).fits q
      (B.nonlinear L (v-B.ground) - (0, B.trace f - sent B.ground)) :=
  (h.ready.data_eq _ _).mpr
    ⟨fun i hi θ x hx =>
      (h.nonlinear_eq l e.close e.skew hi θ hx).trans (e.wave i hi θ x hx),
     fun _ hi θ _ hx =>
      (h.sent_sub (e.stitch h.ready) h.ready.baseStitch hi θ hx).trans
        (congrArg (· - _) (e.trace hi θ hx))⟩ q

lemma unique [ResolveTheory] (e' : FoamSolution B P a f q w)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ B.U) :
    v i θ x = w i θ x := by
  obtain ⟨L, l⟩ := Drums.Theory.systems
  refine eq_of_price fun s => ?_
  have k := (h.slope l).uniqueness (h.grips l) (by rarith) e.near e'.near
    (fun r => (B.dataGrade P a).sub_trans (e.solves h l r)
      ((B.dataGrade P a).sub_symm (e'.solves h l r))) s
  rw [sub_sub_sub_cancel_right] at k
  exact Stitch.price k _ hi _ _ hx

end FoamSolution

def rimPair : EdgePair →ₗ[K] EdgePair :=
  Drum.skewLinear.prodMap Drum.skewLinear

omit [Reps I I₀] in
lemma trace_rim (i) (θ x) : rimPair (B.trace f i θ x) = B.trace f i θ x :=
  Prod.ext (map_zero Drum.skewLinear) (Drum.skew_slope ..)

omit [Reps I I₀] in
lemma nonlinear_zero (B : Shore) (L) :
    B.nonlinear L (0 : Brush I) = (B.wave B.ground, 0) := by
  have r : rim (0 : Brush I) = 0 :=
    funext fun _ => funext fun _ => funext fun _ => map_zero Drum.skewLinear
  have l : B.lin L (0 : Brush I) = 0 :=
    funext fun _ => funext fun _ => funext fun _ => lin_zero ..
  rw [Shore.nonlinear, r, add_zero, l, r, sub_self, add_zero]
  exact Prod.ext rfl (funext fun _ => funext fun _ => funext fun _ =>
    Prod.ext rfl (difZ_const 0 _ _))

lemma Tour.solve [Profile.Theory] [ArcTheory] [SpoolTheory] [FrameTheory] [Drums.Theory] [ResolveTheory]
    (h : Tour B P a) (hp : chop ≤ p)
    (cost : ∀ x ∈ B.U, Price (p+lossG) (B.baseKit.wave x))
    (data : (B.wallGrade P a).fits (p+lossG) (B.trace f - sent B.ground)) :
    ∃ v, FoamSolution B P a f p v := by
  obtain ⟨L, l⟩ := Drums.Theory.systems
  let w : ChartData I := (0, B.trace f - sent B.ground)
  have k : (B.dataGrade P a).fits (p+lossG) (B.nonlinear L 0 - w) := by
    rw [nonlinear_zero]
    refine ⟨?_, (B.wallGrade P a).sub (B.wallGrade P a).zero data⟩
    change Stitch _ _ _ _ (B.wave B.ground - 0)
    rw [sub_zero]
    exact (h.toVenue.wave h.ready.baseStitch).reprice (fun _ _ _ => cost)
  obtain ⟨δ, d, e⟩ := (h.slope l).onto (h.grips l) (by rarith) Shore.complete
    (add_le_add hp le_rfl) k
  rw [add_sub_cancel_right] at d
  obtain ⟨wave, wall⟩ := (h.ready.data_eq _ _).mp e
  -- Project equations to skew.
  let v := B.ground + rim δ
  have skew i θ x : Drum.skew (v i θ x) = v i θ x := by
    change Drum.skewLinear (B.y₀ x + Drum.skew (δ i θ x)) = _
    rw [map_add, Drum.skewLinear_apply, Drum.skewLinear_apply, Drum.skew_skew, h.ready.skew]
    rfl
  have rd := rim_stitch d
  refine ⟨v, hp, by rw [show v - B.ground = rim δ from add_sub_cancel_left ..]; exact rd,
    fun i _ θ x _ => skew i θ x, ?_, ?_⟩
  · intro i hi θ x hx
    have s : Stitch P B.M a swell v :=
      h.ready.baseStitch.add (rd.mono (chop_swell.trans hp))
    have u := h.toVenue.soundAt s hi θ (fun x _ => skew i θ x) hx
    have t := congrArg Drum.skewLinear (wave i hi θ x hx)
    change Drum.skewLinear ((B.kit (v i θ)).wave x +
      (_ - Drum.skew (B.lin L δ i θ x))) = Drum.skewLinear 0 at t
    rw [map_zero, map_add, map_sub] at t
    simp only [Drum.skewLinear_apply, Drum.skew_skew, Drums.Theory.wave_skew u,
      sub_self, add_zero] at t
    exact t
  · intro i hi θ x hx
    have z : rim (B.ground : Brush I) = B.ground :=
      funext fun _ => funext fun _ => funext h.ready.skew
    have bg : rimPair (sent B.ground i θ x) = sent B.ground i θ x :=
      (h.sent_rim h.ready.baseStitch hi θ hx).symm.trans
        (congrArg (fun g => sent g i θ x) z)
    have w' : sent δ i θ x = B.trace f i θ x - sent B.ground i θ x :=
      wall i hi θ x hx
    have k : sent v i θ x = B.trace f i θ x := by
      rw [show v = B.ground + rim δ from rfl, h.sent_add (v := B.ground) h.ready.baseStitch rd hi θ hx,
        h.sent_rim d hi θ hx, w']
      change _ + rimPair (B.trace f i θ x - sent B.ground i θ x) = _
      rw [map_sub, trace_rim, bg, add_sub_cancel]
    exact ⟨congrArg Prod.fst k, congrArg Prod.snd k⟩

/-! ## Wall data -/

abbrev wallPrism (a : I → Profile.Prism (KV 4)) := fun i => (a i).wall atWall

lemma Tour.wallVenue (h : Tour B P a) : Venue B P (wallPrism a) :=
  ⟨h.ready, h.sound.wall h.mirror.map h.mirror.hood⟩

def Shore.source (B : Shore) : Splash I := fun _ _ => B.s.seed.pot

lemma Shore.Ready.source [Profile.Theory] (b : B.Ready) :
    Stitch P B.M a 0 B.source :=
  .soft b.pot.right

variable [Profile.Theory] [ArcTheory] [FrameTheory]
open Silk

namespace Venue
variable (h : Venue B P a)
include h

lemma word {g : FieldOn I K} (k : Stitch P B.M a p g) (l : List Letter) :
    Stitch P B.M a (p-l.length*ΛG) (fun i θ => Silk.word B.s.seed.drum l (g i θ)) := by
  induction l with
  | nil => simpa [word_nil]
  | cons j l ih =>
    have e : Stitch P B.M a 0 (fun _ _ => j.dir B.s.seed.drum) :=
      .soft (h.ready.velvet (j.velvet h.ready.framed)).right
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub]
    exact (ih.diff_var h.sound e).mono (by rw [add_zero])

lemma stroke (hf : Stitch P B.M a p f) {c : Charges K} (hc : Price p c)
    (s : Stroke) (hs : s.order ≤ 4) :
    Stitch P B.M a (p-4*ΛG) (fun i θ => s.eval B.s.seed.drum c (f i θ)) := by
  have leaf : Stitch P B.M a p (fun i θ x => s.leaf.read c (f i θ x)) :=
    match s.leaf with
    | .softA => hf.fst.fst
    | .softB => hf.fst.snd
    | .hard i j => hf.snd.entry i j
    | .energy => .const hc.1
    | .spin i => .const (hc.2 i)
  have t : (s.letters.length : ℝ) ≤ 4 := by
    exact_mod_cast (Nat.le_add_right _ _).trans hs
  exact (h.word leaf s.letters).mono (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_right t (by rarith)))

lemma initial [Ward] (hf : Stitch P B.M a p f) {c : Charges K} (hc : Price p c) :
    Stitch P B.M a (p-4*ΛG)
      (fun i θ => B.s.seed.drum.initial c (f i θ)) := by
  obtain ⟨s, k, _⟩ := Ward.initial h.ready.framed
  have e j : Stitch P B.M a 0 (fun _ _ => s.coeff j) :=
    .soft (h.ready.velvet (k.cheap j).toVelvet).right
  have t j := ((h.stroke hf hc (s.stroke j) (k.order j)).smul (e j)).mono
    (add_zero _).ge
  have r : Stitch P B.M a (p-4*ΛG)
      (fun i θ x => ∑ j, (s.stroke j).eval B.s.seed.drum c (f i θ) x • s.coeff j x) :=
    .sum fun j _ => t j
  exact r.congr (fun _ hi θ _ hx =>
    (k.expand (h.ready.around hx) _ (hf.holAt h.sound hi θ hx)).symm)

end Venue

variable [SpoolTheory]
namespace Tour
variable (h : Tour B P a)
include h

omit [Profile.Theory] [ArcTheory] [FrameTheory] in
lemma wall_fits {g} (hg : Stitch P B.M (wallPrism a) p g) :
    (B.wallGrade P a).fits p g :=
  hg.retract_wall h.mirror.map (fun _ hx => atWall_self (h.ready.wall hx))

variable [Ward]

lemma wall_base
    (cost : ∀ x, z x = 0 → Price p
      (Cache.traceZ B.y₀ x - (0, B.s.seed.drum.initial B.s.seed.charge B.s.seed.pot x))) :
    (B.wallGrade P a).fits p (B.trace B.source - sent B.ground) := by
  have t : (B.wallGrade P a).fits (0-4*ΛG) (B.trace B.source) :=
    h.wall_fits (.pair .zero (h.wallVenue.initial h.ready.source h.ready.good.ready.charge))
  have k := (B.wallGrade P a).sub t ((B.wallGrade P a).mono
    (h.sent_fits (v := B.ground) h.ready.baseStitch) (by price [swell_pos]))
  exact Stitch.reprice k fun _ _ _ _ hx => (cost _ (h.ready.wall hx)).sub_symm

lemma wall_perturb (hf : Stitch P B.M (wallPrism a) p f) :
    (B.wallGrade P a).fits (p-4*ΛG) (B.trace (B.source + f) - B.trace B.source) := by
  obtain ⟨s, k, _⟩ := Ward.initial h.ready.framed
  apply h.wall_fits
  have t : Stitch P B.M (wallPrism a) (p-4*ΛG)
      (fun i θ x => ((0, B.s.seed.drum.initial 0 (f i θ) x) : EdgePair)) :=
    .pair .zero (h.wallVenue.initial hf .zero)
  refine t.congr (fun i hi θ x hx => Prod.ext (sub_self _).symm ?_)
  have e := k.add (h.ready.around hx) (h.ready.pot.holAt h.ready.cozy hx)
    (hf.holAt h.wallVenue.sound hi θ hx) B.s.seed.charge 0
  rw [add_zero] at e
  exact (sub_eq_iff_eq_add'.mpr e).symm

/-- Solve with a new profile of potentials. -/
lemma respond [Drums.Theory] [ResolveTheory] (hp : chop ≤ p)
    (cost : ∀ x ∈ B.U, Price (p+lossG) (B.baseKit.wave x))
    (wall : ∀ x, z x = 0 → Price (p+lossG)
      (Cache.traceZ B.y₀ x - (0, B.s.seed.drum.initial B.s.seed.charge B.s.seed.pot x)))
    (hf : Stitch P B.M (wallPrism a) (p+2*lossG) f) :
    ∃ v, FoamSolution B P a (B.source + f) p v :=
  h.solve hp cost ((B.wallGrade P a).sub_trans
    ((B.wallGrade P a).mono (h.wall_perturb hf) (by rarith))
    (h.wall_base wall))

end Tour

/-! ## Soft background repair

Cauchy data unchanged. Moreover periodicity can be recovered
by uniqueness.
-/

variable [Drums.Theory] [ResolveTheory] [Ward]

lemma FoamSolution.tiles (b : B.Ready)
    (e : FoamSolution B P (fun _ => .blank) B.source p v)
    (per : Tiles B.s.seed.trueSpace B.y₀)
    {i} (hi : i ∈ P.s) (θ) :
    TilesOn B.s.seed.trueSpace B.U (v i θ) := by
  intro t ht x hx
  have h := b.blank (P := P)
  have zt := z_slide b.good ht
  have m : B.M.pad.Map B.M.pad (· + t) := by
    refine ⟨.add .id (.const _), fun {g} hg =>
      ⟨⟨hg.plot.1.add (.const _), fun u hu => ?_⟩, fun u hu => ?_⟩⟩
    · simpa only [Shore.M, Mesh.cord, Set.mem_ofPred_eq, zt, add_sub_add_right_eq_sub] using hg.plot.2 hu
    · change g u + t ∈ YardAt _
      simpa only [YardAt, Set.mem_ofPred_eq, zt] using (show g u ∈ YardAt _ from hg.maps hu)
  have e' : FoamSolution B P (fun _ => .blank) B.source p
      (fun j ρ x => v j ρ (x+t)) := by
    refine ⟨e.bound, (e.close.pull m).congr (fun j _ ρ x _ =>
      show v _ _ _ - B.y₀ (x+t) = _ by rw [per ht]; rfl),
      fun j hj ρ _ hy => e.skew j hj ρ _ (m.maps hy), ?_, ?_⟩
    · intro j hj ρ x hy
      exact (wave_shift b.good ht (e.sound h hj ρ (m.maps hy)) (A' := fun x => v j ρ (x+t)) (.of_forall (fun _ => rfl))).trans
        (e.wave j hj ρ _ (m.maps hy))
    · intro j hj ρ x hz
      have c := cauchy_shift b.good ht hz (μ := 0) (μ' := 0) (A := v j (double ρ))
        (A' := fun x => v j (double ρ) (x+t)) (.of_forall (fun _ => rfl))
        (.const _) (.const _) (.of_forall (fun _ _ => rfl))
      rw [add_zero] at c
      exact c (e.wall j hj ρ _ ((zt x).trans hz))
  exact e'.unique h e hi θ hx

lemma forge {s : Stage} (g : s.Good) {w} (k : Unfired s w)
    (hk : 10^200 ≤ (s.k : ℝ))
    (cost : ∀ x ∈ cove, Price (1.86 * s.k) (s.seed.drum.wave s.seed.ink w.base x)) :
    ∃ y, Fired s w y := by
  have b := Shore.soft_ready g k hk
  have h := b.blank (P := soloPad)
  have p : chop ≤ 1.85 * s.k := by unfold chop; price [hk]
  have q : 1.85 * s.k + lossG ≤ 1.86 * s.k := by price [hk]
  obtain ⟨v, e⟩ := h.solve p (fun x hx => (cost x hx).mono q)
    (h.wall_base (fun x hx => (k.wall x hx).mono q))
  have hi : 0 ∈ soloPad.s := trivial
  have f := ((e.stitch b).blank_fringe 0).fixLeft hi
  refine ⟨v 0 0,
    ⟨f.mono swell_pos.le, fun _ hx => (f.price hx).high swell_pos,
      fun _ hx => e.sound h hi 0 hx, fun _ hx =>
        (fabric_cheap b.framed (b.around hx) swell_pos (f.price hx)).2.1⟩,
    e.close.price 0 hi 0, e.tiles b ?_ hi 0, e.skew 0 hi 0, e.wave 0 hi 0, ?_,
    fun _ hx => e.ein h (fun _ _ _ _ hz => b.pot.holAt b.cozy (wall_mem hz)) hi 0 hx⟩
  · intro t ht x
    apply congrArg Drum.skew
    exact k.stored.tile.weaken (Ticks.space_true _) ht x
  · intro x hx
    have r := e.wall 0 hi 0 x hx
    rw [map_zero] at r
    exact r

omit [Zoom] in
lemma pool : SurfPool where
  forge_base := forge_base
  forge := forge
  toll := toll
  wave_shift g _ := wave_shift g
  cauchy_shift g _ := cauchy_shift g

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Respond.Surf.pool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf
