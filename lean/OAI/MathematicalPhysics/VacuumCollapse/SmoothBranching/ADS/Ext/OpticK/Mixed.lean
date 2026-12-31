module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Inverting near the identity

Common inversion lemmas for mixed coordinates and other arguments.

* `Tiny`: invertible, on the **same** disc, given enough smallness by
  width for the displacement.
* `Captured`: a certificate for more general near-identity maps. Here
  too the formula `nearInv` computes the local inverse. And at zooms
  we can read this from `Render.fixed`. The displacement only needs
  weak bounds (order small, not price small) on suitable balls, though for
  regularity we expect some width too.

Cf. `WeakDisc` for the fixed point results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Ultra Set
open ZoomCalc.Cart (size size_nonneg price_size high_size)

variable {A R : Type} {x y z c : A} {f : A → A} {S : Set A}
variable {w d e : ℝ}
variable [AddCommGroup A]

/-! ## Certificates -/

/-- The iteration whose fixed points solve `f x = y`. -/
@[expose] def nudge (f : A → A) (y x : A) : A := y - (f x - x)

theorem nudge_sub (f : A → A) (y x : A) : nudge f y x - x = y - f x := by
  rw [nudge, sub_sub, sub_add_cancel]

theorem nudge_fixed : nudge f y x = x ↔ f x = y := by
  rw [← sub_eq_zero, nudge_sub, sub_eq_zero, eq_comm]

variable [Zoom] {r : K}
variable [Module K A] [Prices A] [Arcs A] [Cart A]

@[expose] def Gentle (f : A → A) (S : Set A) : Prop :=
  SizeLip (1/2) (fun x => f x - x) S

private theorem half_lt : (1/2 : K) < 1 := by norm_num

theorem gentle_price_half : ExactPrice 0 (1/2 : K) := by
  simpa only [map_div₀, map_one, map_ofNat] using (ExactPrice.real (show (1/2 : ℝ) ≠ 0 by norm_num) :
    ExactPrice 0 (K.real (1/2)))

section
variable [GenericTheory]

theorem Gentle.lip_nudge (h : Gentle f S) (y : A) :
    SizeLip (1/2) (nudge f y) S := by
  intro x hx z hz
  unfold nudge
  rw [sub_sub_sub_cancel_left, ← Cart.size_neg, neg_sub]
  exact h x hx z hz

theorem Gentle.inj (h : Gentle f S) : InjOn f S :=
  fun _ hx _ hz e => ((h.lip_nudge _).shrinks half_lt).uniq hx hz
    (nudge_fixed.mpr e) (nudge_fixed.mpr rfl)

theorem Gentle.price_iff (h : Gentle f S) (hx : x ∈ S) (hy : y ∈ S) :
    Price e (y-x) ↔ Price e (f y - f x) := by
  have hg : Low 0 ((1 : K)-1/2) := by
    rw [show (1 : K)-1/2 = 1/2 by norm_num]
    exact gentle_price_half.low
  rw [(h.lip_nudge 0).price_iff half_lt hg hy hx, nudge_sub, nudge_sub,
      sub_sub_sub_cancel_left]
  exact ⟨Price.sub_symm, Price.sub_symm⟩

theorem Gentle.high_iff (h : Gentle f S) (hx : x ∈ S) (hy : y ∈ S) :
    High e (y-x) ↔ High e (f y - f x) := by
  simp only [High, h.price_iff hx hy]

end

section
variable [Reps A R] [AddCommGroup R] [Module ℝ R]

structure Captured (f : A → A) (y : A) (S : Set A) : Prop where
  here : y ∈ S
  gentle : Gentle f S
  mem : nearInv f y ∈ S
  root : f (nearInv f y) = y
  render {g : Hy (R → R)} {b : Hy R} : ModelsOn (nudge f y) g S →
    Reads y b → Reads (nearInv f y) (Render.fixed g b)

namespace Captured

variable [GenericTheory]

theorem eq (h : Captured f y S) (hx : x ∈ S) (e : f x = y) :
    nearInv f y = x :=
  h.gentle.inj h.mem hx (h.root.trans e.symm)

theorem price_iff (h : Captured f y S) (hx : x ∈ S) :
    Price e (nearInv f y - x) ↔ Price e (y - f x) := by
  rw [h.gentle.price_iff hx h.mem, h.root]

theorem high_iff (h : Captured f y S) (hx : x ∈ S) :
    High e (nearInv f y - x) ↔ High e (y - f x) := by
  rw [h.gentle.high_iff hx h.mem, h.root]

variable [RepsCart A R]

theorem of_ball_inside (hp : 0 ≤ r) (hs : {x | size (x-y) ≤ r} ⊆ S)
    (hg : Gentle f S) (hl : LiftsOn f S)
    (hm : ∀ x, size (x-y) ≤ r → size (f x - x) < r) :
    Captured f y S := by
  have ht : ShrinksZ (nudge f y) S := (hg.lip_nudge y).shrinks half_lt
  let T := {x | size (x-y) ≤ r}
  have hy : y ∈ T := by simpa only [T, mem_ofPred, sub_self, Cart.size_zero] using hp
  have hd : GuardZ (nudge f y '' T) T := by
    apply (GuardZ.ball y r).mono_left
    rintro _ ⟨x, hx, rfl⟩
    show size (nudge f y x - y) < r
    rw [nudge, sub_right_comm, sub_self, zero_sub, Cart.size_neg]
    exact hm x hx
  have hh : LiftsOn (nudge f y) T := ((LiftsOn.const y).sub (hl.sub .id)).mono hs
  obtain ⟨hmT, hfix⟩ := (ht.mono hs).spec_guard ⟨_, hy⟩ hd hh
  have he := nudge_fixed.mp hfix
  have hinv : nearInv f y = fixedZ (nudge f y) T :=
    nearInv_eq he (fun _ h e => hg.inj (hs (h.trans hmT)) (hs hmT) (e.trans he.symm))
  refine ⟨hs hy, hg, ?_, ?_, ?_⟩
  · rw [hinv]
    exact hs hmT
  · rw [hinv]
    exact he
  · intro g b hg' hb
    rw [hinv]
    exact (ht.mono hs).render hd (hg'.mono hs) hy hb

theorem of_ball (hp : 0 ≤ r) (hg : Gentle f {x | size (x-y) ≤ r})
    (hl : LiftsOn f {x | size (x-y) ≤ r})
    (hm : ∀ x, size (x-y) ≤ r → size (f x - x) < r) :
    Captured f y {x | size (x-y) ≤ r} :=
  of_ball_inside hp Subset.rfl hg hl hm

theorem of_disc (hg : Gentle f (disc w y))
    (hl : LiftsOn f (disc w y)) (hm : f y ∈ disc w y) :
    Captured f y (disc w y) := by
  have hm' : nudge f y y ∈ disc w y := by
    rw [mem_disc, nudge_sub]
    exact (mem_disc.mp hm).sub_symm
  have hlo : Low 0 ((1 : K)-1/2) := by
    rw [show (1 : K)-1/2 = 1/2 by norm_num]
    exact gentle_price_half.low
  obtain ⟨r, hr, hs, hm⟩ := (hg.lip_nudge y).ball (by norm_num) half_lt hlo mem_disc_self hm'
  refine of_ball_inside hr.le hs hg hl fun x hx => ?_
  specialize hm x hx
  rwa [nudge, sub_right_comm, sub_self, zero_sub, Cart.size_neg] at hm

end Captured
end

def renderInv [AddCommGroup R] [Module ℝ R] (g : R → R) (b : R) : R :=
  Render.fixed (nudge g b) b

section
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Captured.reads (h : Captured f y S) {g : Hy (R → R)} {b : Hy R}
    (hg : ModelsOn f g S) (hb : Reads y b) :
    Reads (nearInv f y) (renderInv g b) :=
  h.render (fun _ hx _ ha => hb.sub ((hg hx ha).sub ha)) hb

theorem Captured.lifts {B D : Type} [Reps B D] {U : Set B}
    {F : B → A → A} {v : B → A} {V : B → Set A}
    (h : ∀ i ∈ U, Captured (F i) (v i) (V i))
    (hl : LiftsOn (Function.uncurry F) {x | x.1 ∈ U ∧ x.2 ∈ V x.1})
    (hv : LiftsOn v U) :
    LiftsOn (fun i => nearInv (F i) (v i)) U :=
  let ⟨g, hg⟩ := hl
  let ⟨b, hb⟩ := hv
  ⟨fun d => renderInv (fun a => g (d,a)) (b d), fun i hi _ hd =>
    (h i hi).reads (fun _ hx _ ha => hg ⟨hi, hx⟩ (hd.pair ha)) (hb hi hd)⟩
end

/-! ## Analyticity

To invert along an arc, the item to locate is an approximate inverse arc.
The residual should be small at the available width.
-/

section
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [GenericTheory] [ArcTheory]

theorem Captured.arc {F : K → A → A} {v c : K → A} {V : K → Set A}
    (h : ∀ t ∈ delta, Captured (F t) (v t) (V t))
    (hs : ∀ t ∈ delta, disc w (c t) ⊆ V t)
    (hc : Arc c) (hv : Arc v)
    (hm : ∀ t ∈ delta, High w (v t - F t (c t)))
    (hf : ∀ u : K → A, Arc u → (∀ t ∈ delta, u t ∈ disc w (c t)) →
      Arc (fun t => F t (u t))) :
    Arc (fun t => nearInv (F t) (v t)) := by
  have hh (t) (ht : t ∈ delta) :=
    ((h t ht).high_iff (hs t ht mem_disc_self)).mpr (hm t ht)
  refine arc_implicit w w (fun t x => v t - F t x) hc (hh _ zero_mem_delta)
    (fun t ht => sub_eq_zero.mpr (h t ht).root.symm)
    (fun _ hu hu' => hv.sub (hf _ hu hu')) ?_ ?_
  · intro t ht x hx
    exact (((h t ht).high_iff (hs t ht hx)).mp
      ((hh t ht).sub_trans (mem_disc.mp hx).sub_symm)).price
  · intro t ht x hx _ _
    exact ((h t ht).price_iff (hs t ht hx)).mpr

theorem Captured.hol {B : Type} [Arcs B] {U : Set B}
    {F : B → A → A} {v c : B → A} {V : B → Set A}
    (h : ∀ i ∈ U, Captured (F i) (v i) (V i))
    (hs : ∀ i ∈ U, disc w (c i) ⊆ V i)
    (hc : Hol c U) (hv : Hol v U)
    (hm : ∀ i ∈ U, High w (v i - F i (c i)))
    (hf : Hol (Function.uncurry F) {x | x.1 ∈ U ∧ x.2 ∈ disc w (c x.1)}) :
    Hol (fun i => nearInv (F i) (v i)) U :=
  fun _ ha he => Captured.arc (fun _ ht => h _ (he ht))
    (fun _ ht => hs _ (he ht)) (hc ha he) (hv ha he) (fun _ ht => hm _ (he ht))
    (fun _ hu huv => hf (ha.pair hu) fun _ ht => ⟨he ht, huv _ ht⟩)
end

/-! ## Tiny maps -/

/-- Analytic on a disc with small displacement there. -/
structure Tiny (w d : ℝ) (f : A → A) (x : A) : Prop where
  gap : w < d
  hol : Hol f (disc w x)
  small : ∀ y ∈ disc w x, Price d (f y - y)

namespace Tiny

theorem center (h : Tiny w d f x) (hy : y ∈ disc w x) : Tiny w d f y :=
  ⟨h.gap, h.hol.center hy, (disc_eq hy).symm ▸ h.small⟩

omit [Module K A] [Cart A] in
theorem mono (h : Tiny w d f x) (hw : w ≤ e) {a} (hd : a ≤ d) (ha : e < a) :
    Tiny e a f x :=
  ⟨ha, h.hol.mono (disc_anti hw), fun _ hy => (h.small _ (disc_anti hw hy)).mono hd⟩

theorem mapsTo (h : Tiny w d f x) : MapsTo f (disc w x) (disc w x) :=
  fun _ hy => disc_subset hy ((h.small _ hy).high h.gap)

theorem id (h : w < d) : Tiny w d (fun y => y) x :=
  ⟨h, .id, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem comp {g : A → A} (hf : Tiny w d f x) (hg : Tiny w d g x) :
    Tiny w d (f ∘ g) x :=
  ⟨hf.gap, hf.hol.comp hg.hol hg.mapsTo,
    fun _ hy => (hf.small _ (hg.mapsTo hy)).sub_trans (hg.small _ hy)⟩

variable [ArcTheory]

theorem priceLip (h : Tiny w d f x) :
    PriceLip (d-w) (fun y => f y - y) (disc w x) :=
  (h.hol.sub .id).priceLip_disc h.small

variable [GenericTheory]

theorem gentle (h : Tiny w d f x) : Gentle f (disc w x) :=
  h.priceLip.sizeLip (sub_pos.mpr h.gap) (by norm_num) gentle_price_half.low

theorem price_iff (h : Tiny w d f x) (hy : y ∈ disc w x) (hz : z ∈ disc w x) :
    Price e (f y - f z) ↔ Price e (y - z) :=
  (h.gentle.price_iff hz hy).symm

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem captured (h : Tiny w d f x) (hy : y ∈ disc w x) :
    Captured f y (disc w x) := by
  have g := h.center hy
  rw [← disc_eq hy]
  exact Captured.of_disc g.gentle g.hol.lifts_disc (g.mapsTo mem_disc_self)

include R

theorem rightInv (h : Tiny w d f x) (hy : y ∈ disc w x) :
    f (nearInv f y) = y :=
  (h.captured hy).root

theorem leftInv (h : Tiny w d f x) (hy : y ∈ disc w x) :
    nearInv f (f y) = y :=
  (h.captured (h.mapsTo hy)).eq hy rfl

theorem inv (h : Tiny w d f x) : Tiny w d (nearInv f) x := by
  refine ⟨h.gap, ?_, fun _ hy => ((h.captured hy).price_iff hy).mpr (h.small _ hy).sub_symm⟩
  exact Captured.hol (fun _ hy => h.captured hy) (fun _ hy => disc_subset hy) .id .id
    (fun _ hy => ((h.small _ hy).high h.gap).sub_symm)
    (h.hol.comp Hol.id.snd (fun _ hz => disc_subset hz.1 hz.2))

theorem renders (h : Tiny w d f x) {g : Hy (R → R)}
    (hg : ModelsOn f g (disc w x)) :
    ModelsOn (nearInv f) (renderInv g) (disc w x) :=
  fun _ hy _ hb => (h.captured hy).reads hg hb

theorem inv_price_iff (h : Tiny w d f x) (hy : y ∈ disc w x) (hz : z ∈ disc w x) :
    Price e (nearInv f y - z) ↔ Price e (y - f z) :=
  (h.captured hy).price_iff hz

theorem hol_inv {B : Type} [Arcs B] {U : Set B}
    {F : B → A → A} {v : B → A}
    (h : ∀ i ∈ U, Tiny w d (F i) (v i))
    (hv : Hol v U)
    (hf : Hol (Function.uncurry F) {x | x.1 ∈ U ∧ x.2 ∈ disc w (v x.1)}) :
    Hol (fun i => nearInv (F i) (v i)) U :=
  Captured.hol (fun _ hi => (h _ hi).captured mem_disc_self) (fun _ _ => Subset.rfl) hv hv
    (fun _ hi => (((h _ hi).small _ mem_disc_self).high (h _ hi).gap).sub_symm)
    hf

theorem arc_inv {F : K → A → A} {v : K → A}
    (h : ∀ t ∈ delta, Tiny w d (F t) (v t))
    (hv : Arc v)
    (hf : ∀ u : K → A, Arc u → (∀ t ∈ delta, u t ∈ disc w (v t)) →
      Arc (fun t => F t (u t))) :
    Arc (fun t => nearInv (F t) (v t)) :=
  Captured.arc (fun _ ht => (h _ ht).captured mem_disc_self) (fun _ _ => Subset.rfl) hv hv
    (fun _ ht => (((h _ ht).small _ mem_disc_self).high (h _ ht).gap).sub_symm)
    hf

end Tiny

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK
