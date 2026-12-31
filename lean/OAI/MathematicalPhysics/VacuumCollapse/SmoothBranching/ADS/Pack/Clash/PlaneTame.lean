module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash.PlaneCentral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Smooth kernels

For differentiating the plane formula we exploit that the stationary
cutoff formula is smooth, including under the integral sign. Bandwidth
is needed only on compact sets.

* `Tame`: smooth on compact sets.
* `Tame.derivative`: differentiating through a pairing.
* `Tame.symbol`: the plane cutoff kernel is tame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash

set_option autoImplicit false
@[expose] public section
noncomputable section

open ZoomCalc Plane Wave
open scoped FastAdd

variable [Zoom]

/-- Smooth with bandwidth on every compact set. -/
def Tame {A R B S : Type} [Reps A R] [Reps B S] [Arcs A] [Arcs B] [KClose A]
    (f : A → B) : Prop :=
  ∀ ⦃s : Set A⦄, CompactZ s → SmoothZ f s

namespace Tame
section
variable {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T]
  [Arcs A] [Arcs B] [Arcs C] [KClose A]

lemma id : Tame (fun x : A => x) := fun _ _ => SmoothZ.id'
lemma const (b : B) : Tame (fun _ : A => b) := fun _ _ => SmoothZ.const _

lemma fst {f : A → B × C} (h : Tame f) : Tame (fun a => (f a).1) :=
  fun _ k => (h k).fst

lemma snd {f : A → B × C} (h : Tame f) : Tame (fun a => (f a).2) :=
  fun _ k => (h k).snd

lemma pair {f : A → B} {g : A → C} (h : Tame f) (k : Tame g) :
    Tame (fun x => (f x, g x)) :=
  fun _ s => (h s).pair (k s)

lemma post [GenericTheory] [KClose B] [KModel A] [KModel B]
    {f : A → B} {g : B → C} (h : Tame f) (k : Tame g) :
    Tame (fun x => g (f x)) :=
  fun _ s => (k (s.image (h s).liftsOn)).comp (h s) s (fun _ hx => ⟨_, hx, rfl⟩)

end

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R]
variable {B S : Type} [Arcs B] [Reps B S]
variable {f : A → B}

lemma hol [GenericTheory] (h : Tame f) (x : A) : HolAt f x := by
  obtain ⟨p, g⟩ := h (.singleton x)
  have k := g.hol x rfl
  rw [kBall_eq_disc] at k
  exact ⟨p, k⟩

section
variable [Zero B]
lemma band {p q : ℝ} (h : PhaseBand p q f) : Tame f :=
  fun _ _ => ⟨q, h.lifts.restrict _, fun x _ => by rw [kBall_eq_disc]; exact h.hol x⟩
end

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma lifts [IntegrationTheory] (h : Tame f) : Lifts f :=
  LiftsOn.of_price fun p =>
    let ⟨_, s, m⟩ := exists_compactZ_of_price (A := A) p
    (h s).liftsOn.mono (fun _ hx => m _ hx.2)

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

lemma dif [KCartDiff] {v : A → A} (h : Tame f) (k : Tame v) :
    Tame (fun x => difZ f x (v x)) :=
  fun _ s => (h s).difZ_self (k s)

variable [GenericTheory] [KCartDiff]

lemma partial₁ {F : K × A → K} (h : Tame F) :
    Tame (fun z : K × A => difZ (fun t => F (t, z.2)) z.1 1) := by
  have e := (id.snd.pair id.fst).post h
  have d : Tame (fun z : A × K => difZ (fun t => F (t, z.1)) z.2 1) :=
    fun _ s => (e s).difZ_snd (.const 1)
  exact (id.snd.pair id.fst).post d

/-- Differentiate through pairing a smooth kernel with a density. -/
lemma derivative [IntegrationTheory] [ArcTheory]
    {F : K × A → K} (h : Tame F) (hf : IntegrableZ f volumeZ) (t : K) :
    HasDifZ (fun s => ∫ᶻ w, F (s, w) • f w) t 1
      (∫ᶻ w, difZ (fun s => F (s, w)) t 1 • f w) := by
  obtain ⟨l, p, supp⟩ := integrableZ_volumeZ.mp hf
  obtain ⟨s, cs, m⟩ := exists_compactZ_of_price (A := A) p
  obtain ⟨ν, c⟩ := MeasureZ.Local.crop (μ := volumeZ) cs (by rw [volumeZ_set]; exact Set.subset_univ _)
  have := c.finite
  have restrict {G : K × A → K} (g : Lifts G) (u) :
      (∫ᶻ w, G (u, w) • f w) = ∫ᶻ w, G (u, w) • f w ∂ν :=
    c.integral ((((LiftsOn.const u).pair .id).post g).smul (l.restrict _))
      (fun w _ n => m _ (supp w (fun e => n (by rw [e, smul_zero]))))
  rw [funext (restrict h.lifts), restrict h.partial₁.lifts t]
  refine hasDifZ_integralZ (g := fun u w => difZ (fun s => F (s, w)) u 1 • f w) .univ
    ((h.lifts.restrict _).smul (LiftsOn.id.snd.post l))
    ((h.partial₁.lifts.restrict _).smul (LiftsOn.id.snd.post l)) ?_
  intro y _ w _
  simpa only [smul_zero, add_zero] using
    ((((id.pair (const w)).post h).hol y).hasDifZ 1).smul (.const (f w))

end Tame

lemma tame_scalar [PlaneTheory] (T : K) :
    Tame (fun x : KC × KC => fCut T x.1.abs x.2.abs / 2) := by
  simp only [div_eq_mul_inv]
  intro s _
  refine SmoothZ.mul ?_ (.const _)
  obtain ⟨p, hp⟩ := exists_price T
  refine ⟨-p, ((LiftsOn.const T).pair
    (LiftsOn.id.fst.norm.pair LiftsOn.id.snd.norm)).post lifts_fCut, ?_⟩
  intro x _
  rw [kBall_eq_disc]
  intro g hg m
  have h (t) (ht : t ∈ delta) : Price (-p) (g t - g 0) := by
    rw [← sub_sub_sub_cancel_right _ _ x]
    exact (High.price (m ht)).sub (High.price (m zero_mem_delta))
  exact arc_fCut hg.fst hg.snd (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)
    (by rwa [neg_neg])

namespace Tame
variable {A R : Type} [Reps A R] [Arcs A] [KClose A]
  {q u : A → K} {Z W : A → Zond}

lemma axes (h : Tame Z) (k : Tame W) :
    Tame (fun x => (twX (Z x) (W x), twY (Z x) (W x))) :=
  fun _ s => ((h s).bilinear (k s) free_twX.toBilin).pair ((h s).bilinear (k s) free_twY.toBilin)

variable [GenericTheory] [KModel A]

lemma symbol [PlaneTheory] (h : Tame Z) (k : Tame W) (T : K) :
    Tame (fun x => symbolCut T (Z x) (W x)) :=
  (h.axes k).post (tame_scalar T)

variable [ElemTheory]

lemma move (h : Tame q) (k : Tame Z) :
    Tame (fun x => twMove (q x) (Z x)) := by
  intro s hs
  have u : SmoothZ (fun x => q x / 2) s := by
    simp only [div_eq_mul_inv]; exact (h hs).mul (.const _)
  have c := u.cos hs
  have b := u.sin hs
  have x := (k hs).fst
  have y := (k hs).snd
  exact (((c.smul x).sub (b.smul y)).pair ((b.smul x).add (c.smul y))).linear
    (kOrth_twWall.linear.mk' _)

lemma loc (h : Tame q) (g : Tame u) (k : Tame Z) :
    Tame (fun x => twLoc (q x) (u x) (Z x)) :=
  h.move (k.fst.pair (fun _ s => (g s).smul (k s).snd))

lemma broad {z : A → Sp} (h : Tame q) (g : Tame z) :
    Tame (fun x => twBroad (q x) (z x)) :=
  h.move (g.pair (.const 0))

end Tame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash
