module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.TensorTheory

/-!
# Using the extension in families
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

open ZoomCalc Place Function Filter

/-!
## Applying tensor operations over parameters

A response may only be available over a `Wallet` (a liftable subset of the
parameter space stable for the plots). Given a comfy field supported over
the wallet, we nevertheless get liftable extended responses over all
parameters, and the extensions also act on comfy fields if the original
responses do. The kernels are scalar, but we allow a whole family
parametrized by an output box.
-/

section Wallet

variable [Zoom] {d : Dim} {k : Kind} {P P' O O' : Type} [Reps O O']

/-- Parameter subset. -/
structure Wallet [Reps P P'] (t : Tracks P) (u : Set P) : Prop where
  lift : Lifts (fun p => p ∈ u)
  plots {p} : t.plot p → ∀ z z', p z ∈ u → p z' ∈ u

section
variable [Reps P P'] (l : Layout d k P) (u : Set P)

section
variable (e : d.Edge k)

structure LiftingW (a : P → O → KernelW d) : Prop where
  lifts (J : Tablet) {p : J → P} {f : d.Part → J → YT → KC} :
    Lifts p → (∀ j, p j ∈ u) → (∀ v, Lifts (uncurry (f v))) →
    (∀ j, Fits l (p j) e (fun v => f v j)) →
    Lifts (fun z : J × O => a (p z.1) z.2 (fun v => f v z.1))

structure ActionW (a : P → O → KernelW d) : Prop extends LiftingW l u e a where
  slot {p f} : p ∈ u → Fits l p e f → ∀ o v,
    Slot (l.Y (d.hit e v)) p (fun g => a p o (update f v g))

structure TidyW (b : Box P O) (a : P → O → KernelW d) : Prop where
  fit {p f} : p ∈ u → Fits l p e f → Fit b p (fun o => a p o f)
  slow {f : d.Part → P → YT → KC} :
    (∀ v, Comfy l.tests (l.Y (d.hit e v)) (f v)) →
    ∀ {p}, l.tests.plot p → (∀ z, p z ∈ u) → ∀ o,
      l.tests.code.ok fun z => a (p z) o (fun v => f v (p z))

end
section
variable (i : d.Leg k)

structure LiftingK (a : P → O → KernelK) : Prop where
  lifts (J : Tablet) {p : J → P} {f : J → YT → KC} {g : J → XT → KC} :
    Lifts p → (∀ j, p j ∈ u) → Lifts (uncurry f) → Lifts (uncurry g) →
    (∀ j, Fit (l.Y i) (p j) (f j)) → (∀ j, Fit l.X (p j) (g j)) →
    Lifts (fun z : J × O => a (p z.1) z.2 (f z.1) (g z.1))

structure ActionK (a : P → O → KernelK) : Prop extends LiftingK l u i a where
  left {p g} : p ∈ u → Fit l.X p g → ∀ o, Slot (l.Y i) p (fun f => a p o f g)
  right {p f} : p ∈ u → Fit (l.Y i) p f → ∀ o, Slot l.X p (a p o f)

structure TidyK (b : Box P O) (a : P → O → KernelK) : Prop where
  fit {p f g} : p ∈ u → Fit (l.Y i) p f → Fit l.X p g → Fit b p (fun o => a p o f g)
  slow {f g} : Comfy l.tests (l.Y i) f → Comfy l.tests l.X g →
    ∀ {p}, l.tests.plot p → (∀ z, p z ∈ u) → ∀ o,
      l.tests.code.ok fun z => a (p z) o (f (p z)) (g (p z))

end
end

variable [Reps P P'] {l : Layout d k P} {u : Set P} {b : Box P O} {fee : ℝ}

/-! ### A representation argument, common to W and K -/

private structure Represents (u : Set P) (r : P → O → KC) (J : Tablet)
    (m : P → J → O → KC) : Prop where
  on_wallet : ∀ p ∈ u, ∀ o, r p o = ∫ᶻ j, m p j o ∂tabZ J
  off_wallet : ∀ p ∉ u, ∀ o, r p o = 0
  lift_wallet : ∀ q : P → P, Lifts q → (∀ p, q p ∈ u) →
    Lifts (fun z : (P × J) × O => m (q z.1.1) z.1.2 z.2)

namespace Represents

variable {t : Tracks P} {r : P → O → KC} {J : Tablet} {m : P → J → O → KC}

open Classical in
private def masked (u : Set P) (m : P → J → O → KC) (p : P) :=
  if p ∈ u then m p else 0

private theorem formula (h : Represents u r J m) (p : P) (o : O) :
    r p o = ∫ᶻ j, masked u m p j o ∂tabZ J := by
  by_cases hp : p ∈ u
  · simpa [masked, hp] using h.on_wallet p hp o
  · simp [masked, hp, h.off_wallet p hp]

private theorem lift_masked (h : Represents u r J m) (hu : Wallet t u) :
    Lifts (fun z : (P × J) × O => masked u m z.1.1 z.1.2 z.2) := by
  classical
  rcases Set.eq_empty_or_nonempty u with rfl | ⟨p₀, hp₀⟩
  · exact (LiftsOn.const 0).congr fun _ _ => by simp [masked]
  let q : P → P := fun p => if p ∈ u then p else p₀
  have lq : Lifts q := hu.lift.if_then_else .id (.const _)
  have hm := h.lift_wallet q lq (by intro p; by_cases hp : p ∈ u <;> simp [q, hp, hp₀])
  have hp : Lifts (fun z : (P × J) × O => z.1.1 ∈ u) := (LiftsOn.id.fst.fst.post hu.lift : _)
  refine (hp.if_then_else hm (.const 0)).congr ?_
  intro z _
  by_cases hx : z.1.1 ∈ u <;> simp [masked, q, hx]

variable [GenericTheory]

private theorem lift (h : Represents u r J m) (hu : Wallet t u) :
    Lifts (uncurry r) := by
  have hm : Lifts (fun z : (P × O) × J => masked u m z.1.1 z.2 z.1.2) :=
    ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd |>.pair LiftsOn.id.fst.snd).post (h.lift_masked hu) : _)
  exact (LiftsOn.tabInt (p := fun z j => masked u m z.1 j z.2) hm).congr fun _ _ =>
    (h.formula _ _).symm

private theorem comfy [IntegrationTheory]
    (h : Represents u r J m) (hu : Wallet t u)
    (discrete : t.toTests = .discrete _) (fluent : Fluent t)
    (fit : ∀ p ∈ u, ∀ j, Fit b p (m p j))
    (slow : ∀ {p}, t.plot p → (∀ z, p z ∈ u) → ∀ j o, t.code.ok fun z => m (p z) j o) :
    Comfy t b r := by
  have rf (p : P) : Fit b p (r p) := by
    rw [funext (h.formula p)]
    apply Fit.tabInt
    · exact ((LiftsOn.pair (.pair (.const p) (.fst .id)) (.snd .id)).post (h.lift_masked hu) : _)
    · intro j
      unfold masked
      split
      · exact fit p ‹_› _
      · exact Fit.zero
  refine ⟨h.lift hu, ?_, ?_, fun {_ _} => (rf _).supp, ?_⟩
  · intro p x hp hx
    rw [discrete] at hp
    rw [show p = fun _ => p 0 from hp]
    exact (rf _).arc hx
  · intro p p' x x' hp hx
    rw [discrete] at hp
    rw [show p = p' from hp]
    exact (rf _).tie hx
  · intro p o hp
    by_cases hit : ∃ z, p z ∈ u
    · obtain ⟨z, hz⟩ := hit
      have inside : ∀ w, p w ∈ u := fun w => hu.plots hp z w hz
      simp only [h.formula]
      apply fluent J (f := fun q j => masked u m q j o) _ hp
      · intro j
        simpa [masked, inside] using slow hp inside j o
      · exact ((LiftsOn.id.pair (.const o)).post (h.lift_masked hu) : _)
    · have outside (z) := h.off_wallet (p z) (by exact fun hz => hit ⟨_, hz⟩)
      simp only [outside]
      exact t.code.const _

end Represents

namespace ActionW

variable {e : d.Edge k} {a : P → O → KernelW d}

theorem sound (h : ActionW l u e a) {p} (hp : p ∈ u) (o : O) :
    SoundW l p e (a p o) where
  slot hf := h.slot hp hf o
  lifts J _ lf hf :=
    ((LiftsOn.id.pair (.const o)).post (h.lifts J (.const p) (fun _ => hp) lf hf) : _)

variable [Theory] [Tabular P] [Nonempty P']
variable {w : P → (d.Part → YT) → KC}

private theorem representation (h : ActionW l u e a) (hl : Setup l fee)
    (hw : Comfy l.tests (l.W e) w) (off : ∀ p ∉ u, w p = 0) :
    ∃ s : Sampler l, Represents u (fun p o => extW l p e (a p o) (w p))
      (Tablet.of (d.Part → s.J))
      (fun p j o => w p (s.nodes e p j) * a p o (s.modes e p j)) := by
  obtain ⟨_, had⟩ := hl.samplers
  have := had.neBot
  obtain ⟨s, hs⟩ := (had.comfyW hw).exists
  refine ⟨s, ?_, ?_, ?_⟩
  · intro p hp o
    exact (h.sound hp o).formula hl (hw.fit p) (hs p)
  · intro p hp o
    rw [off p hp, extW_zero]
  · intro q lq hq
    have hp : Lifts (fun z : P × (d.Part → s.J) => q z.1) := (LiftsOn.id.fst.post lq : _)
    apply LiftsOn.mul
    · have lm := s.lift_nodes e hp LiftsOn.id.snd
      have ho : Lifts (fun z : (P × (d.Part → s.J)) × O => z.1) := LiftsOn.id.fst
      exact (ho.post ((hp.pair lm).post hw.lift) : _)
    · apply h.lifts (Tablet.of (P × (d.Part → s.J)))
        (f := fun v z => s.modes e (q z.1) z.2 v) hp (fun _ => hq _)
      · intro v
        exact (s.lift_modes e v (LiftsOn.id.fst.post hp) LiftsOn.id.fst.snd LiftsOn.id.snd : _)
      · intro j; exact s.fits _ _ _

variable [GenericTheory]

theorem lift (h : ActionW l u e a) (hl : Setup l fee) (hu : Wallet l.tests u)
    (hw : Comfy l.tests (l.W e) w) (off : ∀ p ∉ u, w p = 0) :
    Lifts (fun z : P × O => extW l z.1 e (a z.1 z.2) (w z.1)) :=
  let ⟨_, rep⟩ := h.representation hl hw off
  rep.lift hu

theorem comfy [IntegrationTheory]
    (h : ActionW l u e a) (hl : Setup l fee) (hu : Wallet l.tests u)
    (ht : TidyW l u e b a)
    (hw : Comfy l.tests (l.W e) w) (off : ∀ p ∉ u, w p = 0) :
    Comfy l.tests b (fun p o => extW l p e (a p o) (w p)) := by
  obtain ⟨s, rep⟩ := h.representation hl hw off
  apply rep.comfy hu hl.discrete hl.fluent
  · intro p hp j
    exact (ht.fit hp (s.fits e p j)).cmul _
  · intro p hp inside j o
    exact l.tests.code.mul (s.slowW hl hw j hp) (ht.slow (fun v => s.comfy _ (j v)) hp inside o)

end ActionW

namespace ActionK

variable {i : d.Leg k} {a : P → O → KernelK}

theorem sound (h : ActionK l u i a) {p} (hp : p ∈ u) (o : O) :
    SoundK l p i (a p o) where
  left hg := h.left hp hg o
  right hf := h.right hp hf o
  lifts J _ _ lf lg hf hg :=
    ((LiftsOn.id.pair (.const o)).post (h.lifts J (.const p) (fun _ => hp) lf lg hf hg) : _)

variable [Theory] [Tabular P] [Nonempty P']
variable {g : P → XT × YT → KC}

private theorem representation (h : ActionK l u i a) (hl : Setup l fee)
    (hg : Comfy l.tests (l.M i) g) (off : ∀ p ∉ u, g p = 0) :
    ∃ s : Sampler l, Represents u (fun p o => extK l p i (a p o) (g p)) s.J
      (fun p j o => a p o (s.mode i p j) (fun x => g p (x, s.node i p j))) := by
  obtain ⟨_, had⟩ := hl.samplers
  have := had.neBot
  obtain ⟨s, hs⟩ := (had.comfyK hg).exists
  refine ⟨s, ?_, ?_, ?_⟩
  · intro p hp o
    exact (h.sound hp o).formula hl (hg.fit p) (hs p)
  · intro p hp o
    rw [off p hp, extK_zero]
  · intro q lq hq
    have hp : Lifts (fun z : P × s.J => q z.1) := (LiftsOn.id.fst.post lq : _)
    apply h.lifts (Tablet.of (P × s.J)) (f := fun z => s.mode i (q z.1) z.2)
      (g := fun z x => g (q z.1) (x, s.node i (q z.1) z.2)) hp (fun _ => hq _)
    · exact (s.lift_val i (LiftsOn.id.fst.post hp) LiftsOn.id.fst.snd LiftsOn.id.snd : _)
    · have hn := s.lift_at i hp LiftsOn.id.snd
      exact (((LiftsOn.id.fst.post hp).pair (LiftsOn.id.snd.pair (LiftsOn.id.fst.post hn))).post
        hg.lift : _)
    · intro j; exact s.fit ..
    · intro j; exact (hg.fit _).slice _

variable [GenericTheory]

theorem lift (h : ActionK l u i a) (hl : Setup l fee) (hu : Wallet l.tests u)
    (hg : Comfy l.tests (l.M i) g) (off : ∀ p ∉ u, g p = 0) :
    Lifts (fun z : P × O => extK l z.1 i (a z.1 z.2) (g z.1)) :=
  let ⟨_, rep⟩ := h.representation hl hg off
  rep.lift hu

theorem comfy [IntegrationTheory]
    (h : ActionK l u i a) (hl : Setup l fee) (hu : Wallet l.tests u)
    (ht : TidyK l u i b a)
    (hg : Comfy l.tests (l.M i) g) (off : ∀ p ∉ u, g p = 0) :
    Comfy l.tests b (fun p o => extK l p i (a p o) (g p)) := by
  obtain ⟨s, rep⟩ := h.representation hl hg off
  apply rep.comfy hu hl.discrete hl.fluent
  · intro p hp j
    exact ht.fit hp (s.fit i p j) ((hg.fit _).slice _)
  · intro p hp inside j o
    exact ht.slow (s.comfy i j) (s.slice hl hg j) hp inside o

end ActionK

end Wallet

/-!
## Filling the missing-leg slot

Turn a response with an omitted factor into a response producing a joint
field (with a fresh intercept argument). For example, if the base W
response produces a spacetime field and ignores the value in slot v,
multiply the response by the intercept field at v. The filled response
can once more be used with tensor extension.
-/

section Missing

variable [Zoom] {P P' O O' : Type} [Reps O O']

theorem Fit.prod {X X' : Type} [Reps X X']
    {b : Box P O} {t : Box P X} {p} {f : O → KC} {g : X → KC}
    (hf : Fit b p f) (hg : Fit t p g) :
    Fit (b.prod t) p (fun z => f z.1 * g z.2) where
  lift := (LiftsOn.id.fst.post hf.lift).mul (LiftsOn.id.snd.post hg.lift)
  arc h := (hf.arc h.1).mul (hg.arc h.2)
  tie h := congrArg₂ (· * ·) (hf.tie h.1) (hg.tie h.2)
  supp h := ⟨hf.supp (left_ne_zero_of_mul h), hg.supp (right_ne_zero_of_mul h)⟩

variable [Reps P P'] {d : Dim} {k : Kind}
variable {l : Layout d k P} {u : Set P} {b : Box P O}

section
variable {e : d.Edge k} {a : P → O → KernelW d}

theorem TidyW.fill (h : TidyW l u e b a) (v : d.Part) :
    TidyW l u e (b.prod (l.Y (d.hit e v))) (fun p z f => a p z.1 f * f v z.2) where
  fit hp hf := (h.fit hp hf).prod (hf v)
  slow hf _ hp inside z :=
    l.tests.code.mul (h.slow hf hp inside z.1) ((hf v).slow z.2 hp)

theorem LiftingW.fill [IntegrationTheory] [GenericTheory] (h : LiftingW l u e a)
    (v : d.Part)
    (skip : ∀ {p f g}, p ∈ u → Fits l p e f → Fit (l.Y (d.hit e v)) p g →
      ∀ o, a p o (update f v g) = a p o f)
    (slot : ∀ {p f}, p ∈ u → Fits l p e f → ∀ o, ∀ v' ≠ v,
      Slot (l.Y (d.hit e v')) p (fun g => a p o (update f v' g))) :
    ActionW l u e (fun p (z : O × YT) f => a p z.1 f * f v z.2) where
  slot {p f} hp hf z v' := by
    by_cases hv : v' = v
    · subst v'
      exact ((Slot.eval z.2).cmul (a p z.1 f)).congr fun g hg => by
        rw [update_self, skip hp hf hg]
    · exact ((slot hp hf z.1 v' hv).mul_const (f v z.2)).congr fun _ _ => by
        rw [update_of_ne (Ne.symm hv)]
  lifts J p f lp hp lf hf :=
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).post (h.lifts J lp hp lf hf) : Lifts _).mul
      ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post (lf v) : _)

end

section
variable {i : d.Leg k} {a : P → O → KernelK}

theorem TidyK.fill (h : TidyK l u i b a) :
    TidyK l u i (b.prod (l.Y i)) (fun p z f g => a p z.1 f g * f z.2) where
  fit hp hf hg := (h.fit hp hf hg).prod hf
  slow hf hg _ hp inside z :=
    l.tests.code.mul (h.slow hf hg hp inside z.1) (hf.slow z.2 hp)

theorem LiftingK.fill [IntegrationTheory] [GenericTheory] (h : LiftingK l u i a)
    (skip : ∀ {p f g}, p ∈ u → Fit (l.Y i) p f → Fit l.X p g →
      ∀ o, a p o f g = a p o 0 g)
    (slot : ∀ {p f}, p ∈ u → Fit (l.Y i) p f → ∀ o, Slot l.X p (a p o f)) :
    ActionK l u i (fun p (z : O × YT) f g => a p z.1 f g * f z.2) where
  left {p g} hp hg z :=
    ((Slot.eval z.2).cmul (a p z.1 0 g)).congr fun _ hf => by
      rw [skip hp hf hg]
  right hp hf z := (slot hp hf z.1).mul_const _
  lifts J p f g lp hp lf lg hf hg :=
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).post (h.lifts J lp hp lf lg hf hg) : Lifts _).mul
      ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post lf : _)

end

end Missing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor
