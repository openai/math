module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreWorks

/-!
# Lipschitz bookkeeping

For the PRS nonlinear split, in particular its error estimates near one
approximate station. We pair up two inputs to a map (index Bool), measuring
size together with the distance between them. This lets us see smallness
*and* contraction from the same calculation.

`Link` is a pair whose entries cost at most (order of) a fixed tiny radius,
separated by at most a fixed distance scale. `Slip` says both size and
distance are tiny relative to these targets. `Cloud` describes a coefficient
field varying by a link. In particular:

* a bounded bilinearity evaluated on two links slips;
* composing an anchored cloud with a gentle pointwise nonlinearity produces
  an anchored cloud; the error after linearizing at the anchor slips.

In the second part we use these tools to study the gravitational operator
with updated principal symbol. See `Drift.ice` for divergence estimates,
`Health.residual` for estimates of the nonlinear remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll

section

open Ultra Render Cyl Micro Set Filter
open scoped FastInstances Render.ModuleShortcut FDShortcut

/-- Testing scales (moves of size at most `r`, distance tested at `a`). -/
structure Lens (b : Budget) where
  r : Hy ℝ
  a : Hy ℝ
  tiny : r ≺₀[b] 1

variable {b : Budget} {ℓ : Lens b} {R : Hy ℝ → Hy ℝ → Prop}

theorem Lens.gain (ℓ : Lens b) (a : Hy ℝ) : ℓ.r * a ≺₀[b] a := by
  simpa only [one_mul] using GRel.mul_left ℓ.tiny (Budget.Bound.refl a)

section

variable {E : Type*} [AddCommGroup E]

structure PairBound (R : Hy ℝ → Hy ℝ → Prop) (ℓ : Lens b) (p : Hy (Gauge E))
    (x : Hy (Bool → E)) : Prop where
  each (i : Bool) : GBound R p (x i) ℓ.r
  jump : GBound R p (x true - x false) ℓ.a

abbrev Link (ℓ : Lens b) (p : Hy (Gauge E)) (x : Hy (Bool → E)) : Prop :=
  PairBound b.Bound ℓ p x

abbrev Slip (ℓ : Lens b) (p : Hy (Gauge E)) (x : Hy (Bool → E)) : Prop :=
  PairBound b.Little ℓ p x

structure Cloud (ℓ : Lens b) (p : Hy (Gauge E)) (c : Hy E) (x : Hy (Bool → E)) : Prop where
  cost : c ≲g[b, p] 1
  link : Link ℓ p (fun i => x i - c)

variable {p : Hy (Gauge E)} {x y : Hy (Bool → E)}

namespace PairBound

theorem congr (h : PairBound R ℓ p x) (he : ∀ i, Ev (x i = y i)) :
    PairBound R ℓ p y :=
  ⟨fun i => (h.each i).congr (he i), h.jump.congr
    (filter_all _ => congrArg₂ (· - ·) ¡(he true) ¡(he false))⟩

theorem mem (h : PairBound R ℓ p x) (i : Bool) : Ev (p.mem (x i)) :=
  (h.each i).mem

variable [GRel R b]

theorem link (h : PairBound R ℓ p x) : Link ℓ p x :=
  ⟨fun i => (h.each i).bound, h.jump.bound⟩

theorem tiny (h : PairBound R ℓ p x) (i : Bool) :
    x i ≺₀g[b, p] 1 :=
  (h.each i).bound.trans_rel ℓ.tiny

variable [Module ℝ E]

theorem const {c : Hy E} (hp : EvValid p) (h : GBound R p c ℓ.r) :
    PairBound R ℓ p (fun _ => c) :=
  ⟨fun _ => h, by simp only [sub_self]; exact hp.zero⟩

theorem zero (hp : EvValid p) : PairBound R ℓ p (fun _ => 0) :=
  .const hp hp.zero

theorem add (hx : PairBound R ℓ p x) (hy : PairBound R ℓ p y) (hp : EvValid p) :
    PairBound R ℓ p (fun i => x i + y i) :=
  ⟨fun i => hp.add (hx.each i) (hy.each i),
    (hp.add hx.jump hy.jump).congr (.of_forall (sub_add_sub_comm ..))⟩

theorem sub (hx : PairBound R ℓ p x) (hy : PairBound R ℓ p y) (hp : EvValid p) :
    PairBound R ℓ p (fun i => x i - y i) :=
  ⟨fun i => hp.sub (hx.each i) (hy.each i),
    (hp.sub hx.jump hy.jump).congr (.of_forall (sub_sub_sub_comm ..))⟩

theorem neg (hx : PairBound R ℓ p x) (hp : EvValid p) :
    PairBound R ℓ p (fun i => -x i) :=
  (sub (zero hp) hx hp).congr (fun _ => .of_forall (zero_sub ..))

end PairBound

variable {c : Hy E}

theorem Cloud.jump (h : Cloud ℓ p c x) :
    x true - x false ≲g[b, p] ℓ.a :=
  h.link.jump.congr (.of_forall (sub_sub_sub_cancel_right ..))

variable [Module ℝ E]

theorem Cloud.const (hp : EvValid p) (hc : c ≲g[b, p] 1) : Cloud ℓ p c (fun _ => c) :=
  ⟨hc, by simp only [sub_self]; exact .zero hp⟩

variable {F : Type*} [AddCommGroup F] [Module ℝ F]
variable {q : Hy (Gauge F)} {L : Hy (E → F)}

theorem Runs.pair [GRel R b] (h : Runs b p q L) (hx : PairBound R ℓ p x)
    (hp : EvValid p) : PairBound R ℓ q (fun i => L (x i)) :=
  ⟨fun i => h.pass (hx.each i), h.diff hp hx.jump (hx.mem _)⟩

theorem Runs.cloud (h : Runs b p q L) (hx : Cloud ℓ p c x) (hp : EvValid p) :
    Cloud ℓ q (L c) (fun i => L (x i)) :=
  ⟨h.bound hx.cost, ⟨fun i => h.diff hp (hx.link.each i) hx.cost.mem,
    (h.diff hp hx.jump (by
      have h := hp.add (hx.link.tiny false).bound hx.cost
      simp only [sub_add_cancel] at h
      exact h.mem)).congr (.of_forall (sub_sub_sub_cancel_right ..).symm)⟩⟩

end

/-! ## Fields and regularity -/

local notation "X" => V 4

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {p : Hy ℕ} {A : Hy (Set X)} {s t : ℕ}
variable {u : Hy (Bool → X → E)} {v : Hy (Bool → X → F)}
variable {c : Hy (X → E)} {d : Hy (X → F)}

namespace PairBound

theorem lower (h : PairBound R ℓ (h4 s) u) (ht : t ≤ s) : PairBound R ℓ (h4 t) u :=
  ⟨fun i => (h.each i).h4_lower ht, h.jump.h4_lower ht⟩

theorem room_lower (h : PairBound R ℓ (room p A s) u) (ht : t ≤ s) :
    PairBound R ℓ (room p A t) u :=
  ⟨fun i => (h.each i).room_lower ht, h.jump.room_lower ht⟩

theorem h (h : PairBound R ℓ (room p A s) u) : PairBound R ℓ (h4 s) u :=
  ⟨fun i => (h.each i).room_loc, h.jump.room_loc⟩

theorem widen (h : PairBound R ℓ (room p A s) u) {D : Hy (Set X)} (ha : Ev (A ⊆ D)) :
    PairBound R ℓ (room p D s) u :=
  ⟨fun i => (h.each i).room_widen ha, h.jump.room_widen ha⟩

theorem univ (h : PairBound R ℓ (room p A s) u) : PairBound R ℓ (room p univ s) u :=
  h.widen (.of_forall (fun _ => trivial))

theorem echo (h : PairBound R ℓ (room p A s) u) (i) : Ev (Echo p (u i)) :=
  (room_gbound.mp (h.each i)).1

theorem support (h : PairBound R ℓ (room p A s) u) (i) : Ev (Function.support (u i) ⊆ A) :=
  (room_gbound.mp (h.each i)).2.1

theorem in_room (h : PairBound R ℓ (h4 s) u)
    (he : ∀ i, Ev (Echo p (u i))) (ha : ∀ i, Ev (Function.support (u i) ⊆ A)) :
    PairBound R ℓ (room p A s) u :=
  ⟨fun i => room_gbound.mpr ⟨he i, ha i, h.each i⟩, room_gbound.mpr
    ⟨filter_all _ => fun x => congrArg₂ (· - ·) ((¡(he true)) x) ((¡(he false)) x),
     filter_all _ => (Function.support_sub ..).trans (union_subset ¡(ha true) ¡(ha false)),
     h.jump⟩⟩

theorem up {R' : Hy ℝ → Hy ℝ → Prop}
    (h : PairBound R' ℓ (room p A t) u) (g : PairBound R ℓ (h4 s) u) :
    PairBound R ℓ (room p A s) u :=
  g.in_room h.echo h.support

variable [GRel R b]

theorem prod (h : PairBound R ℓ (h4 s) u) (g : PairBound R ℓ (h4 s) v) :
    PairBound R ℓ (h4 s) (fun i x => (u i x, v i x)) :=
  ⟨fun i => (h.each i).loc_prod (g.each i), h.jump.loc_prod g.jump⟩

theorem sum {ι : Type} [Fintype ι] {u : Hy (Bool → X → ι → E)}
    (h : ∀ j, PairBound R ℓ (h4 s) (fun i x => u i x j)) :
    PairBound R ℓ (h4 s) (fun i x => ∑ j, u i x j) :=
  ⟨fun i => .h4_sum fun j => (h j).each i,
    (GBound.h4_sum (f := fun x j => u true x j - u false x j) fun j => (h j).jump).congr
      (.of_forall (funext fun _ => Finset.sum_sub_distrib _ _))⟩

end PairBound

theorem works_clm (L : E →L[ℝ] F) : Works b p A s s (fun u x => L (u x)) where
  runs := {
    linear := .of_forall {
      add := fun _ _ => funext fun _ => map_add L _ _
      smul := fun a _ _ => funext fun _ => map_smul L a _
    }
    bound := fun hu => hu.loc_clm L
  }
  commute := .of_forall fun _ => rfl
  support := .of_forall fun _ hu => support_in.mpr fun x hx => by
    rw [support_in.mp hu x hx, map_zero]

theorem runs_clm (L : E →L[ℝ] F) : Runs b (h4 s) (h4 s) (fun u x => L (u x)) :=
  (works_clm (p := 0) (A := univ) L).runs

theorem Works.pair {L : Hy ((X → E) → X → F)} [GRel R b]
    (h : Works b p A s t L) (hu : PairBound R ℓ (Exact.room p A s) u) :
    PairBound R ℓ (Exact.room p A t) (fun i => L (u i)) :=
  h.room.pair hu room_evValid

theorem PairBound.clm [GRel R b] (h : PairBound R ℓ (h4 s) u) (L : E →L[ℝ] F) :
    PairBound R ℓ (h4 s) (fun i x => L (u i x)) :=
  (runs_clm L).pair h h4_ev

namespace Cloud

theorem h (h : Cloud ℓ (room p A s) c u) : Cloud ℓ (h4 s) c u :=
  ⟨h.cost.room_loc, h.link.h⟩

theorem lower (h : Cloud ℓ (h4 s) c u) (ht : t ≤ s) : Cloud ℓ (h4 t) c u :=
  ⟨h.cost.h4_lower ht, h.link.lower ht⟩

theorem prod (h : Cloud ℓ (h4 s) c u) (g : Cloud ℓ (h4 s) d v) :
    Cloud ℓ (h4 s) (fun x => (c x, d x)) (fun i x => (u i x, v i x)) :=
  ⟨h.cost.loc_prod g.cost, h.link.prod g.link⟩

theorem clm (h : Cloud ℓ (h4 s) c u) (L : E →L[ℝ] F) :
    Cloud ℓ (h4 s) (fun x => L (c x)) (fun i x => L (u i x)) :=
  (runs_clm L).cloud h h4_ev

end Cloud

/-! ## Derivatives -/

variable [FiniteDimensional ℝ E] [DilationAPI]

theorem PairBound.jet [GRel R b] (h : PairBound R ℓ (h4 (s+1)) u) (hs : 4 ≤ s) :
    PairBound R ℓ (h4 s) (fun i => rj1 (u i)) :=
  (runs_rj1 hs).pair h h4_ev

theorem Cloud.jet (h : Cloud ℓ (h4 (s+1)) c u) (hs : 4 ≤ s) :
    Cloud ℓ (h4 s) (rj1 c) (fun i => rj1 (u i)) :=
  (runs_rj1 hs).cloud h h4_ev

theorem PairBound.rpd [GRel R b] (h : PairBound R ℓ (h4 (s+1)) u)
    (hs : 4 ≤ s) (j : Fin 4) :
    PairBound R ℓ (h4 s) (fun i => rpd j (u i)) :=
  ((h.jet hs).clm (.snd ..)).clm (.proj j)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [TorBoxAPI]

theorem PairBound.jet2 [GRel R b] (h : PairBound R ℓ (h4 (s+2)) u) (hs : 4 ≤ s) :
    PairBound R ℓ (h4 s) (fun i => rj2 (u i)) :=
  (runs_rj2 hs).pair h h4_ev

/-! ## Product calculus -/

theorem runs_bilin (hc : c ≲g[b, h4 s] 1) (hs : 4 ≤ s) (M : E →L[ℝ] F →L[ℝ] G) :
    Runs b (h4 s) (h4 s) (fun v x => M (c x) (v x)) where
  linear := .of_forall {
    add := fun _ _ => funext fun _ => map_add _ _ _
    smul := fun a _ _ => funext fun _ => map_smul _ a _
  }
  bound hv := by simpa only [one_mul] using hc.h4_bilin hv hs M

namespace PairBound

theorem bilin [GRel R b] (hv : PairBound R ℓ (h4 s) v)
    (hc : c ≲g[b, h4 s] 1) (hs : 4 ≤ s) (M : E →L[ℝ] F →L[ℝ] G) :
    PairBound R ℓ (h4 s) (fun i x => M (c x) (v i x)) :=
  (runs_bilin hc hs M).pair hv h4_ev

theorem gain (hu : Link ℓ (h4 s) u) (hv : Link ℓ (h4 s) v)
    (hs : 4 ≤ s) (M : E →L[ℝ] F →L[ℝ] G) :
    Slip ℓ (h4 s) (fun i x => M (u i x) (v i x)) where
  each i := ((hu.each i).h4_bilin (hv.each i) hs M).trans_rel (ℓ.gain _)
  jump := by
    have h := ((hu.each true).h4_bilin hv.jump hs M).h4_add
      ((hv.each false).h4_bilin hu.jump hs M.flip)
    refine (h.trans_rel (ℓ.gain _)).congr (.of_forall (funext fun x => ?_))
    simp

end PairBound

namespace Cloud

/-- Switching the coefficient has a slipping cost. -/
theorem swipe (h : Cloud ℓ (h4 s) c u) (hv : Link ℓ (h4 s) v)
    (hs : 4 ≤ s) (M : E →L[ℝ] F →L[ℝ] G) :
    Slip ℓ (h4 s) (fun i x => M (u i x) (v i x) - M (c x) (v i x)) :=
  (h.link.gain hv hs M).congr (fun _ => .of_forall (funext fun _ => by simp))

theorem swipe' (h : Cloud ℓ (h4 s) c u) (hv : Link ℓ (h4 s) v)
    {w : Hy (Bool → X → F)} (hw : Slip ℓ (h4 s) (fun i => v i - w i))
    (hs : 4 ≤ s) (M : E →L[ℝ] F →L[ℝ] G) :
    Slip ℓ (h4 s) (fun i x => M (u i x) (v i x) - M (c x) (w i x)) :=
  ((h.swipe hv hs M).add (hw.bilin h.cost hs M) h4_ev).congr
    (fun _ => .of_forall (funext fun _ => by simp))

theorem times (h : Cloud ℓ (h4 s) c u) (hv : Link ℓ (h4 s) v)
    (hs : 4 ≤ s) (M : E →L[ℝ] F →L[ℝ] G) :
    Link ℓ (h4 s) (fun i x => M (u i x) (v i x)) :=
  ((h.swipe hv hs M).link.add (hv.bilin h.cost hs M) h4_ev).congr
    (fun _ => .of_forall (funext fun _ => sub_add_cancel ..))

theorem times_slip (h : Cloud ℓ (h4 s) c u) (hv : Slip ℓ (h4 s) v)
    (hs : 4 ≤ s) (M : E →L[ℝ] F →L[ℝ] G) :
    Slip ℓ (h4 s) (fun i x => M (u i x) (v i x)) :=
  ((h.swipe hv.link hs M).add (hv.bilin h.cost hs M) h4_ev).congr
    (fun _ => .of_forall (funext fun _ => sub_add_cancel ..))

end Cloud

/-! ## Composition calculus -/

namespace Steep

variable {T : Hy (E → F)}

theorem cloud (h : Steep b s T c) (hu : Link ℓ (h4 s) (fun i => u i - c)) :
    Cloud ℓ (h4 s) (brew T c) (fun i => brew T (u i)) where
  cost := h.bound
  link := {
    each := fun i => h.diff (hu.tiny i) (by simp only [sub_self]; exact .h4_zero) (hu.each i)
    jump := by
      have hj := hu.jump
      simp only [sub_sub_sub_cancel_right] at hj ⊢
      exact h.diff (hu.tiny _) (hu.tiny _) hj
  }

theorem slipped (h : Steep b s T c) (hu : Link ℓ (h4 s) u) :
    Slip ℓ (h4 s) (fun i => brew T (c + u i) - brew T c -
      (fun x => brew (fderiv ℝ T) c x (u i x))) := by
  have near (i : Bool) : c + u i - c ≺₀g[b, h4 s] 1 := by
    simpa only [add_sub_cancel_left] using hu.tiny i
  constructor
  · intro i
    have eh := h.strict (near i) (v := c) (a := ℓ.r)
    simp only [add_sub_cancel_left, sub_self] at eh
    exact eh .h4_zero (hu.each i)
  · have eh := h.strict (near true) (near false) (a := ℓ.a)
    simp only [add_sub_add_left_eq_sub] at eh
    refine (eh hu.jump).congr (.of_forall ?_)
    intro
    rw [sub_sub_sub_comm (_ - _) (_ : X → F), sub_sub_sub_cancel_right]
    simp only [Pi.sub_apply, map_sub]
    rfl

end Steep

end

/-!
# Gravity at moving principal symbol

For the PRS exactness argument. We want to linearize at a station but update
the principal symbol along the iteration. Besides gaining one derivative on
the residual error, we can afford to take a divergence of this updated
linearization. This matters because the two split pieces of the residual
will be treated individually in the overlap.

Here we make precise the cancellation of third derivatives (by freezing the
metric at an arbitrary point, and using Bianchi at constant metrics), and
prove the needed estimates, in the pair language.
-/

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Cyl Micro EAlg WJ Matrix Set Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut FDShortcut

attribute [local irreducible] GBound

local notation "X" => V 4
local notation "G" => Ten ℝ

/-! ## Freezing -/

def blank : G →L[ℝ] Jet2 G :=
  ContinuousLinearMap.comp (.inl ..) (.inl ..)

/-- Principal coefficient, evaluated on arbitrary full jet; kills lower jet. -/
def edge (g : Fabric) : X → Jet2 G →L[ℝ] G :=
  brew (fderiv ℝ (ein 0)) (fun x => blank (g x))

private theorem scale_blank (a : G) (r : ℝ) : scaleJet2 r (blank a) = blank a := by
  change ((a, r • 0), r^2 • 0) = _
  rw [smul_zero, smul_zero]
  rfl

private theorem fderiv_blank (a : G) (ha : (mat a).det ≠ 0) (w : Jet2 G) :
    fderiv ℝ (ein 0) (blank a) w = Gravity.prin a w.2 := by
  obtain ⟨⟨u, v⟩, w⟩ := w
  let L := fderiv ℝ (ein 0) (blank a)
  have h (r : ℝ) (x) : L (scaleJet2 r x) = r^2 • L x := by
    simpa only [scale_blank] using Gravity.ein_fderiv_scale (g := blank a) r ha x
  have hu : L (blank u) = 0 := by simpa [scale_blank] using h 0 (blank u)
  have hv : L ((0, v), 0) = 0 := by
    apply neg_eq_self.mp
    simpa [← map_neg, scaleJet2, scaleJet1] using h (-1) ((0, v), 0)
  change L ((u, v), w) = Gravity.prin a w
  rw [show ((u, v), w) = blank u + ((0, v), 0) + (0, w) from ?_, map_add,
    map_add, hu, hv, zero_add, zero_add]
  · exact fderiv_ein_hess 0 (blank a) ha w
  · simp [blank]

theorem gravPrin_eq {g : Fabric} (hg : Good g) (u : Fabric) :
    gravPrin g u = fun x => edge g x (rj2 u x) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, edge, brew]
  · rw [gravPrin, edge, brew, puncture_eq _ hx, puncture_eq _ hx,
      fderiv_blank (g x) (det_ne_of_good hg hx)]

section

variable [Gravity.API]

private theorem flat (a : G) (ha : Sliced (mat a)) {u : Fabric} (hu : IsCd 3 u)
    (x : X) (L : Jet2 G →L[ℝ] G) (hL : L = fderiv ℝ (ein 0) (blank a)) :
    (∑ i, q i *ᵥ L (rpd i (rj2 u) x)) =
      (2 : ℝ) • ∑ i, dir x i • (q i *ᵥ L (rj2 u x)) := by
  let g : Fabric := puncture fun _ => a
  have hg : Good g := fun y hy => by
    change Sliced (mat (g y))
    rwa [show g y = a from puncture_eq _ hy]
  have h3 : IsCd 3 g := isCd_puncture (fun _ _ => contDiffAt_const)
  have hj {y : X} (hy : y ≠ 0) : rj2 g y = blank a := by
    have hp (i) : rpd i g = 0 := by
      rw [rpd_puncture]
      funext y
      simp [rpd, pd_const]
    rw [rj2_eq (h3.of_le (by decide)), rj1_eq]
    simp [show g y = a from puncture_eq _ hy, hp, rpd_zero, blank]
    exact ⟨rfl, rfl⟩
  have hv : grav g = 0 := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    rw [grav, puncture_eq _ hy, hj hy]
    have h := ein_scale_zero 0 (blank a)
    rw [scale_blank, sq, zero_mul, zero_smul] at h
    exact h
  have hγ : gamma g x = 0 := by
    by_cases hx : x = 0
    · simp [hx, gamma, brew]
    rw [gamma, brew, puncture_eq _ hx, ← rj2_fst, hj hx]
    have h := chr_scale 0 (blank a).1
    rw [← show (scaleJet2 0 (blank a)).1 = scaleJet1 0 (blank a).1 from rfl, scale_blank, zero_smul] at h
    exact h
  have he : gravLin g u = L ∘ rj2 u := by
    funext y
    rw [Function.comp_apply]
    by_cases hy : y = 0
    · simp [hy, rj2_at0 hu.1]
    rw [gravLin, puncture_eq _ hy, hj hy, hL]
  have hd := congrFun (Gravity.API.bianchi_lin hg h3 hu) x
  have hc : IsCd 1 (rj2 u) := rj2_isCd hu le_rfl
  simpa [divert_eq, divertLin_eq, he, hv, hγ, rpd_clm_comp _ L hc,
    sub_eq_zero] using hd

end

theorem rpd_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 4) {x : X}
    {f : X → E →L[ℝ] F} {g : X → E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rpd i (fun y => f y (g y)) x = rpd i f x (g x) + f x (rpd i g x) := by
  simp only [rpd, pd_clm_apply hf hg, smul_add, _root_.smul_apply, map_smul]

section

variable {g k u : Fabric}

theorem edge_cd (hg : Good g) (hc : IsCd 1 g) : IsCd 1 (edge g) :=
  isCd_puncture fun x hx => Gravity.ein_fderiv_cd
    (blank.contDiff.contDiffAt.comp x (hc.2 hx)) (det_ne_of_good hg hx)

variable [Gravity.API]

/-- Third derivative cancellation by frozen Bianchi. -/
theorem ice (hg : Good g) (hc : IsCd 1 g) (hu : IsCd 3 u) (k : Fabric) (x : X) :
    divert k (gravPrin g u) x =
      gamma k x *ᵥ gravPrin g u x +
      ∑ i, q i *ᵥ rpd i (edge g) x (rj2 u x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hj : IsCd 1 (rj2 u) := rj2_isCd hu le_rfl
  have he := ((edge_cd hg hc).2 hx).differentiableAt one_ne_zero
  rw [divert_eq, gravPrin_eq hg]
  simp only [rpd_clm_apply _ he ((hj.2 hx).differentiableAt one_ne_zero),
    mulVec_add, Finset.sum_add_distrib]
  rw [flat (g x) (hg x hx) hu x (edge g x) (by rw [edge, brew, puncture_eq _ hx]),
    ← add_assoc, add_sub_cancel_right]

end

/-! ## Updated linearization -/

def update (k g u : Fabric) : Fabric :=
  gravLin k u + (gravPrin g u - gravPrin k u)

theorem update_linear (k g : Fabric) : Gravity.Linear 2 (update k g) where
  add ha hb := by
    simp only [update, (gravLin_linear _).add ha hb, (gravPrin_linear _).add ha hb]
    rw [add_sub_add_comm, add_add_add_comm]
  smul c u := by
    simp only [update, (gravLin_linear _).smul, (gravPrin_linear _).smul, smul_add, smul_sub]

private theorem ice_update [Gravity.API] {k g u : Fabric}
    (hk : Good k) (hg : Good g) (hc : IsCd 3 k) (hc' : IsCd 1 g) (hu : IsCd 3 u) (x : X) :
    divert g (update k g u) x =
      (divert k (gravLin k u) x + (gamma g x - gamma k x) *ᵥ gravLin k u x) +
      (gamma g x *ᵥ (gravPrin g u x - gravPrin k u x) +
        ∑ i, q i *ᵥ rpd i (edge g - edge k) x (rj2 u x)) := by
  have hk1 : IsCd 1 k := hc.of_le (by decide)
  have hp : IsCd 1 (gravPrin g u) := gravPrin_isCd hg hc' hu
  have hp' : IsCd 1 (gravPrin k u) := gravPrin_isCd hk hk1 hu
  rw [update, (divert_linear g).add (gravLin_isCd hk hc hu) (hp.sub hp'),
    (divert_linear g).sub hp hp', Pi.add_apply]
  congr 1
  · exact (sub_eq_iff_eq_add'.mp (congrFun (divert_sub g k _) x))
  · rw [Pi.sub_apply, ice hg hc' hu, ice hk hk1 hu, add_sub_add_comm]
    simp [rpd_sub _ (edge_cd hg hc') (edge_cd hk hk1), mulVec_sub, Finset.sum_sub_distrib]

variable {b : Budget} {ℓ : Lens b} {s : ℕ} {k : Hy Fabric} {g u : Hy (Bool → Fabric)}

/-- Moving metric pair at regularity `s`, anchored at a healthy metric. -/
structure Drift (ℓ : Lens b) (s : ℕ) (k : Hy Fabric) (g : Hy (Bool → Fabric)) : Prop where
  health : Health b s k
  link : Link ℓ (h4 s) (fun i => g i - k)

namespace Drift

theorem lower (h : Drift ℓ s k g) {t : ℕ} (ht : t ≤ s) : Drift ℓ t k g :=
  ⟨h.health.lower ht, h.link.lower ht⟩

theorem cloud (h : Drift ℓ s k g) : Cloud ℓ (h4 s) k g :=
  ⟨h.health.cost, h.link⟩

theorem at_i (h : Drift ℓ s k g) (hs : 4 ≤ s) (i) : Health b s (g i) :=
  h.health.shift hs (h.link.tiny i)

end Drift

variable [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI]

theorem Drift.christ (h : Drift ℓ (s+1) k g) (hs : 4 ≤ s) :
    Cloud ℓ (h4 s) (gamma k) (fun i => gamma (g i)) :=
  (h.health.christ hs).cloud (h.cloud.jet hs).link

omit [DilationAPI] [TorBoxAPI] in
theorem Health.blank_ein (h : Health b s k) (hs : 4 ≤ s) :
    Steep b s (ein 0) (fun x => blank (k x)) :=
  let hc := h.cost.loc_clm blank
  ⟨hs, hc, fun x hx _ hy => Gravity.UltraAPI.ein_all (hy.bound (hc.h4_eval hs x))
    (((h.sound hx).shift hy.fst.fst).up h.level)⟩

private theorem Health.runs_gravPrin (h : Health b s k) (hs : 4 ≤ s) :
    Runs b (h4 (s+2)) (h4 s) (gravPrin k) where
  linear := .of_forall (of_linear 2 (by omega) (gravPrin_linear _))
  bound hu :=
    let he : edge k ≲g[b, h4 s] 1 := (h.blank_ein hs).grad.bound
    ((hu.h4_rj2 hs).h4_apply he hs).congr (filter_all _ => (gravPrin_eq ¡(h.good) _).symm)

theorem Health.works_gravPrin {p : Hy ℕ} {A : Hy (Set X)}
    (h : Health b s k) (hs : 4 ≤ s)
    (he : Ev (Echo p k)) (ha : Ev (Boundary A)) :
    Works b p A (s+2) s (gravPrin k) where
  runs := h.runs_gravPrin hs
  commute := by
    filter_upwards [he] with _ he u
    rw [scroll, ← gravPrin_dilate (by positivity)]
    exact congrArg (fun w => gravPrin w _) (funext he).symm
  support := filter_all _ => (¡ha).keeps (gravPrin_linear _).zero
    (fun _ _ => gravPrin_at_zero ..)
    (fun _ _ _ => gravPrin_congr .rfl)

namespace Drift

theorem frozen (h : Drift ℓ s k g) (hs : 4 ≤ s) :
    Cloud ℓ (h4 s) (edge k) (fun i => edge (g i)) :=
  (h.health.blank_ein hs).grad.cloud (h.cloud.clm blank).link

theorem swipe (h : Drift ℓ s k g) (hs : 4 ≤ s) (hu : Link ℓ (h4 (s+2)) u) :
    Slip ℓ (h4 s) (fun i => gravPrin (g i) (u i) - gravPrin k (u i)) :=
  ((h.frozen hs).swipe (hu.jet2 hs) hs (.id ..)).congr fun i => by
    filter_upwards [h.health.good, (h.at_i hs i).good] with _ hk hg
    rw [gravPrin_eq hk, gravPrin_eq hg]
    rfl

/-- Changing the metric in divergence costs no stress derivative. -/
theorem div_swipe (h : Drift ℓ (s+1) k g) (hs : 4 ≤ s) (hu : Link ℓ (h4 s) u) :
    Slip ℓ (h4 s) (fun i => divert (g i) (u i) - divert k (u i)) :=
  ((h.christ hs).link.gain hu hs mulVecB).congr fun _ => .of_forall (divert_sub ..).symm

theorem div_slip (h : Drift ℓ (s+1) k g) (hs : 4 ≤ s) (hu : Slip ℓ (h4 (s+1)) u) :
    Slip ℓ (h4 s) (fun i => divert (g i) (u i)) :=
  ((h.div_swipe hs (hu.link.lower (Nat.le_succ _))).add
    ((h.health.runs_divert hs).pair hu h4_ev) h4_ev).congr
    fun _ => .of_forall (sub_add_cancel ..)

end Drift

section

variable [Gravity.API]

private theorem Health.bianchi_slip (h : Health b (s+1) k) (hs : 5 ≤ s)
    (hr : grav k ≺₀g[b, h4 s] ℓ.r) (hu : Link ℓ (h4 (s+1)) u) :
    Slip ℓ (h4 s) (fun i => divert k (gravLin k (u i))) := by
  have hs' : 4 ≤ s := by omega
  have hv : Link ℓ (h4 s) (fun i => dGamma k (u i)) :=
    (hu.jet hs').bilin (h.christ hs').grad.bound hs' (.id ..)
  refine ((hv.gain (.const h4_ev hr.bound) hs' mulVecB).neg h4_ev).congr fun i => ?_
  filter_upwards [h.good, h.cost.mem, hu.mem i] with _ hk hc hu
  rw [eq_neg_of_add_eq_zero_left (Gravity.API.bianchi_lin hk
    (h4_isCd (k := 3) (by omega) hc)
    (h4_isCd (k := 3) (by omega) hu)), divertLin_eq]
  rfl

/-- Divergence of the updated linearization regains a derivative, with
tiny Lipschitz estimate. -/
theorem Drift.ice (h : Drift ℓ (s+2) k g) (hs : 5 ≤ s)
    (hr : grav k ≺₀g[b, h4 s] ℓ.r) (hu : Link ℓ (h4 (s+2)) u) :
    Slip ℓ (h4 s) (fun i => divert (g i) (update k (g i) (u i))) := by
  have hs' : 4 ≤ s := by omega
  have h' : Drift ℓ (s+1) k g := h.lower (Nat.le_succ _)
  have hc := h'.christ hs'
  have h1 := h'.health.bianchi_slip hs hr (hu.lower (Nat.le_succ _))
  have h2 := hc.link.gain ((h.health.runs_gravLin hs').pair hu h4_ev) hs' mulVecB
  have h3 := hc.times_slip ((h.lower (by omega)).swipe hs' hu) hs' mulVecB
  have h4 : Slip ℓ (h4 s) (fun i x =>
      ∑ j, q j *ᵥ rpd j (edge (g i) - edge k) x (rj2 (u i) x)) :=
    .sum fun j => (((h'.frozen (by omega)).link.rpd hs' j).gain (hu.jet2 hs') hs'
      (.id ..)).clm (mulVecB (q j))
  refine ((h1.add h2 h4_ev).add (h3.add h4 h4_ev) h4_ev).congr fun i => ?_
  have hi := h.at_i (by omega) i
  filter_upwards [h.health.good, h.health.cost.mem, hi.good, hi.cost.mem, hu.mem i]
    with _ hk hc hg hg' hu
  exact funext fun x => (ice_update hk hg
    (h4_isCd (k := 3) (by omega) hc) (h4_isCd (k := 1) (by omega) hg')
    (h4_isCd (k := 3) (by omega) hu) x).symm

end

/-! ## Nonlinear residual -/

private theorem drift_residual (h : Health b (s+2) k) (hs : 4 ≤ s)
    (hr : grav k ≺₀g[b, h4 s] ℓ.r)
    (hu : Link ℓ (h4 (s+1)) u) :
    Slip ℓ (h4 s) (fun i => grav (k + u i) - update k (k + u i) (u i)) := by
  have he : Slip ℓ (h4 s) (fun i => puncture fun x =>
      Gravity.error (rj2 k x) (rj1 (u i) x)) := by
    refine ((h.einstein hs).slipped ((hu.jet hs).clm (.inl ..))).congr
      (fun i => .of_forall (funext fun x => ?_))
    by_cases hx : x = 0
    · simp [hx, brew]
    · simp only [brew, Pi.sub_apply, puncture_eq _ hx]
      rfl
  refine (PairBound.add (.const h4_ev hr) he h4_ev).congr fun i => ?_
  filter_upwards [h.good, h.cost.mem, hu.mem i] with _ hk hc hu
  rw [grav_split hk (h4_isCd (k := 2) (by omega) hc)
    (h4_isCd (k := 2) (by omega) hu), update]
  abel

/-- Nonlinear error at a perturbed metric, after charging the updated
linearization on each of two variations. Also allows an additional, more
regular, slipping perturbation (for path solving). Takes the regularity
of the station one order higher. -/
theorem Health.residual (h : Health b (s+2) k) (hs : 4 ≤ s)
    (hr : grav k ≺₀g[b, h4 s] ℓ.r) {w v : Hy (Bool → Fabric)}
    (hw : Slip ℓ (h4 (s+2)) w)
    (hu : Link ℓ (h4 (s+1)) u) (hv : Link ℓ (h4 (s+1)) v)
    (hg : ∀ i, Ev (g i = k + (w i + (u i + v i)))) :
    Slip ℓ (h4 s) (fun i =>
      grav (g i) - (update k (g i) (u i) + update k (g i) (v i))) := by
  have hm := (hw.link.lower (Nat.le_succ _)).add (hu.add hv h4_ev) h4_ev
  have hd : Drift ℓ (s+1) k g :=
    ⟨h.lower (Nat.le_succ _), hm.congr fun i => by
      filter_upwards [hg i] with _ hg
      rw [hg, add_sub_cancel_left]⟩
  have hx : Slip ℓ (h4 s) (fun i => update k (g i) (w i)) :=
    ((h.runs_gravLin hs).pair hw h4_ev).add
      ((hd.lower (Nat.le_succ _)).swipe hs hw.link) h4_ev
  refine ((drift_residual h hs hr hm).add hx h4_ev).congr fun i => ?_
  filter_upwards [hg i, hw.mem i, hu.mem i, hv.mem i] with _ hg hw hu hv
  have cw := h4_isCd (k := 2) (by omega) hw
  have cu := h4_isCd (k := 2) (by omega) hu
  have cv := h4_isCd (k := 2) (by omega) hv
  rw [← hg, (update_linear ..).add cw (cu.add cv), (update_linear ..).add cu cv]
  abel

/-! ## Chamber versions -/

variable {p : Hy ℕ} {A : Hy (Set X)}

omit [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI] in
theorem PairBound.in_room_of_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Hy ℝ → Hy ℝ → Prop} {t : ℕ} {x : Hy (Bool → X → E)}
    (h : PairBound R ℓ (h4 s) x) (hm : ∀ i, Ev ((room p A t).mem (x i))) :
    PairBound R ℓ (room p A s) x :=
  h.in_room (fun i => (hm i).mono (fun g => (room_mem.mp g).1))
    (fun i => (hm i).mono (fun g => (room_mem.mp g).2.1))

namespace Drift

theorem swipe_room (h : Drift ℓ s k g) (hs : 4 ≤ s)
    (ek : Ev (Echo p k)) (eg : ∀ i, Ev (Echo p (g i))) (ha : Ev (Boundary A))
    (hu : Link ℓ (room p A (s+2)) u) :
    Slip ℓ (room p A s) (fun i => gravPrin (g i) (u i) - gravPrin k (u i)) :=
  (h.swipe hs hu.h).in_room_of_mem fun i => (room_evValid.sub
    (((h.at_i hs i).works_gravPrin hs (eg i) ha).room.bound (hu.each i))
    ((h.health.works_gravPrin hs ek ha).room.bound (hu.each i))).mem

theorem update_link (h : Drift ℓ (s+2) k g) (hs : 4 ≤ s)
    (ek : Ev (Echo p k)) (eg : ∀ i, Ev (Echo p (g i))) (ha : Ev (Boundary A))
    (hu : Link ℓ (room p A (s+2)) u) :
    Link ℓ (room p A s) (fun i => update k (g i) (u i)) :=
  ((h.health.works_gravLin hs ek ha).pair hu).add
    ((h.lower (by omega)).swipe_room hs ek eg ha hu).link room_evValid

theorem div_swipe_room (h : Drift ℓ (s+1) k g) (hs : 4 ≤ s)
    (ek : Ev (Echo p k)) (eg : ∀ i, Ev (Echo p (g i))) (ha : Ev (Boundary A))
    (hu : Link ℓ (room p A (s+1)) u) :
    Slip ℓ (room p A s) (fun i => divert (g i) (u i) - divert k (u i)) :=
  (h.div_swipe hs (hu.h.lower (Nat.le_succ _))).in_room_of_mem fun i => (room_evValid.sub
    (((h.at_i (by omega) i).works_divert hs (eg i) ha).room.bound (hu.each i))
    ((h.health.works_divert hs ek ha).room.bound (hu.each i))).mem

end Drift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
