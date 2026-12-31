module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.TensorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness

/-!
# Exact sampling for the tensor extensions

This file supplies the tensor Theory contract (see also `Case` for
definitions of sampler, expansion, slots, actions). It may be read in
any order:

* **Refinement**: why tensor formulas have the same value regardless
  of the choice of grids. If a third sampler samples every *mode* of
  two given samplers, it can be used to re-expand either formula. This
  is the place where we need linearity for table sums in each slot.
* **Transfer**: how a grid on one centered intercept gives samplers
  for joint profiles. Section **Product** has finite product
  manipulation used in both steps.
* **Kit**, **Axes**: the grid problem, reduced by changes of coordinates
  and products to an abstract one-dimensional problem.
* **Scalar**: actual construction and proof in dimension one.

We implement the mode step of F.D6 ("Fourier profiles and the open
argument"). Here, on the zoom field, expansion has neither truncation
nor discretization errors. The Base Fourier results already give us
sharp spectral support from regularity. A saturation argument
(`uniform`, for both spatial and spectral bounds) allows taking actual
box lengths/frequency ranges of the corresponding exact price. We can
do this uniformly in additional parameters, and for any finite set of
profile families: we use filters of grids eventually expanding each
family.

Instead of keeping the (windowed) Fourier basis we change basis by a
discrete Fourier transform to *cardinal* modes. These enjoy the same
estimates. Then taking a coefficient in the omitted argument, as
required for missing-vertex equations, is simply evaluating at the
appropriate node — the window is one there. Closing an argument (a
bilinear response of the mode and corresponding remaining field) is an
instance of the K extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Place Function Filter

/-!
## Product interpolation
-/

section Product

variable [Zoom] [GenericTheory] {I : Type} [Fintype I] [DecidableEq I]
variable {J R : Type} [Reps J R] [Tabular J]

namespace Product

private theorem agree {f g : (I → J) → KC} (hf : Lifts f) (hg : Lifts g)
    (i : I) (x : J)
    (h : ∀ j : I → J, ∫ᶻ k, f (update j i k) ∂tabZ J = ∫ᶻ k, g (update j i k) ∂tabZ J) :
    ∫ᶻ j, f j ∂tabZ _ = ∫ᶻ j, g j ∂tabZ _ := by
  rw [tabInt_pi_split hf i, tabInt_pi_split hg i]
  refine tabInt_congr fun j => ?_
  let y := (Equiv.piSplitAt i (fun _ => J)).symm (x,j)
  have eqn (k) : (Equiv.piSplitAt i (fun _ => J)).symm (k,j) = update y i k := by
    funext l
    by_cases e : l = i
    · simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, y, Equiv.piSplitAt_symm_apply]
  simp_rw [eqn]
  exact h y

variable {X : Type}

/-- If interpolating a given value along each axis separately works, also works
with product weights together. -/
theorem every [Nonempty J] (F : (I → X) → KC)
    (x : I → X) (y : I → J → X) (w : I → J → KC)
    (good : I → X → Prop) (hx : ∀ i, good i (x i)) (hy : ∀ i j, good i (y i j))
    (lf : ∀ s : Finset I, Lifts fun j : I → J => F (fun i => if i ∈ s then y i (j i) else x i))
    (lw : ∀ i, Lifts (w i))
    (h : ∀ z : I → X, (∀ i, good i (z i)) → ∀ i,
      F (update z i (x i)) = ∫ᶻ j, F (update z i (y i j)) * w i j ∂tabZ J) :
    F x = ∫ᶻ j : I → J, F (fun i => y i (j i)) * (∏ i, w i (j i)) ∂tabZ _ := by
  classical
  let j₀ := Classical.arbitrary J
  let W (s : Finset I) (i) (k) : KC :=
    if i ∈ s then w i k else if k = j₀ then 1 else 0
  have lift (s i) : Lifts (W s i) := by
    by_cases hi : i ∈ s
    · simpa [W, hi] using lw i
    simp only [W, hi, ↓reduceIte]
    exact .if_then_else (.eq .id (.const j₀)) (.const _) (.const _)
  let z (s : Finset I) (j : I → J) (i) := if i ∈ s then y i (j i) else x i
  let t (s : Finset I) (j : I → J) := F (z s j) * (∏ i, W s i (j i))
  have lt (s) : Lifts (t s) :=
    (lf s).mul (lifts_prod _ fun i => ((LiftsOn.id.apply i).post (lift s i) : _))
  suffices H : ∀ s, F x = ∫ᶻ j, t s j ∂tabZ _ by
    simpa [t, z, W] using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [tabInt_single (fun _ => j₀)]
    · simp [t,z,W]
    intro j ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    change j i ≠ j₀ at hi
    exact mul_eq_zero_of_right _ <| Finset.prod_eq_zero (Finset.mem_univ i) (by simp [W, hi])
  | insert i s hi ih =>
    refine ih.trans (agree (lt _) (lt _) i j₀ fun j => ?_)
    have goodz : ∀ k, good k (z s j k) := by
      intro k
      simp only [z]
      split
      · exact hy ..
      · exact hx _
    let B := ∏ k ∈ Finset.univ.erase i, W s k (j k)
    have swap (D) (same : ∀ l, l ≠ i → (l ∈ D ↔ l ∈ s)) (k) :
        t D (update j i k) =
          (F (update (z s j) i (if i ∈ D then y i k else x i)) * W D i k) * B := by
      have ez : z D (update j i k) = update (z s j) i (if i ∈ D then y i k else x i) := by
        funext l
        by_cases e : l = i
        · simp [z,e]
        · simp [z,e,same l e]
      dsimp only [t]
      rw [ez, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, ← mul_assoc]
      refine congrArg (_ * ·) <| Finset.prod_congr rfl fun l hl => ?_
      have e := (Finset.mem_erase.mp hl).1
      simp [W, e, same l e]
    simp only [swap s (fun _ _ => Iff.rfl),
      swap (insert i s) (fun l e => by simp [e]), W, hi, Finset.mem_insert_self, ↓reduceIte]
    rw [tabInt_single j₀]
    · rw [ite_eq_left rfl, mul_one, h _ goodz, i_mul_right]
    · intro k hn
      simp [hn]

end Product

end Product

/-!
## Well-definition of the extensions

If two samplers expand the same profile, take a common refinement
(one that expands their modes). Each sampler gives the same value as the
refinement, by multilinearity and Fubini.
-/

section Refinement

variable [Zoom] {d : Dim} {k : Kind} {P P' : Type} [Reps P P']
variable {l : Layout d k P} {fee : ℝ} {p : P}

/-- One-intercept expansion by a sampler. -/
def Single (s : Sampler l) (p : P) (i : d.Leg k) (f : YT → KC) : Prop :=
  ∀ z, f z = ∫ᶻ j, f (s.node i p j) * s.mode i p j z ∂tabZ _

def Refines (r s : Sampler l) (p : P) : Prop :=
  ∀ i j, Single r p i (s.mode i p j)

theorem Slot.expand {i : d.Leg k} {a} (ha : Slot (l.Y i) p a)
    {f} (hf : Lifts f) {s : Sampler l} (hs : Single s p i f) :
    a f = ∫ᶻ j, f (s.node i p j) * a (s.mode i p j) ∂tabZ _ := by
  refine (congrArg a (funext hs)).trans ?_
  refine (ha.tab s.J ?_ ?_).trans (tabInt_congr fun j => ha.mul (s.fit i p j) _)
  · exact ((s.lift_at i (.const p) (.fst .id)).post hf).mul
      (s.lift_val i (.const p) (.fst .id) (.snd .id))
  · exact fun j => (s.fit i p j).cmul _

variable [GenericTheory]

namespace SoundW
variable {e : d.Edge k} {a : KernelW d}

theorem expand (h : SoundW l p e a) {f} (hf : Fits l p e f)
    {s : Sampler l} (hs : ∀ v, Single s p (d.hit e v) (f v)) :
    a f = ∫ᶻ j, a (s.modes e p j) * (∏ v, f v (s.nodes e p j v)) ∂tabZ _ := by
  have := s.nonempty
  refine Product.every a f (fun v => s.mode (d.hit e v) p)
    (fun v j => f v (s.node (d.hit e v) p j)) _ hf (fun v => s.fit _ p) ?_ ?_ ?_
  · intro t
    refine h.lifts (Tablet.of (d.Part → s.J))
      (f := fun v j => if v ∈ t then s.mode (d.hit e v) p (j v) else f v) ?_ ?_
    · intro v
      by_cases hv : v ∈ t
      · simp only [ite_eq_left hv]
        exact s.lift_val _ (.const p) (LiftsOn.id.fst.apply v) (.snd .id)
      · simp only [ite_eq_right hv]
        change Lifts (fun z : (d.Part → s.J) × YT => f v z.2)
        exact LiftsOn.post LiftsOn.id.snd (hf v).lift
    · intro j v
      dsimp only
      split
      · exact s.fit _ p _
      · exact hf v
  · exact fun v => ((s.lift_at _ (.const p) .id).post (hf v).lift : _)
  · intro z hz v
    exact ((h.slot hz v).expand (hf v).lift (hs v)).trans (tabInt_congr fun _ => mul_comm ..)

theorem eval_refines (h : SoundW l p e a) {w} (hw : Fit (l.W e) p w)
    {s r : Sampler l} (hs : SampW s p e w) (hr : Refines r s p) :
    evalW s p e a w = evalW r p e a w := by
  let g (j k) := (w (s.nodes e p j) * ∏ v, s.modes e p j v (r.nodes e p k v)) *
    a (r.modes e p k)
  have lr : Lifts (fun k => a (r.modes e p k)) :=
    h.lifts (Tablet.of (d.Part → r.J)) (f := fun v j => r.modes e p j v)
      (fun v => r.lift_modes e v (.const p) (.fst .id) (.snd .id)) (r.fits e p)
  have lg : Lifts (uncurry g) := LiftsOn.mul
    (((s.lift_nodes e (.const p) (.fst .id)).post hw.lift).mul
      (lifts_prod _ fun v => s.lift_modes e v (.const p) (.fst .id)
        ((r.lift_nodes e (.const p) (.snd .id)).apply v)))
    (LiftsOn.id.snd.post lr : _)
  refine Eq.trans ?_ ((tabInt_swap lg).trans ?_)
  · refine tabInt_congr fun j => ?_
    rw [h.expand (s.fits e p j) (s := r) (fun v => hr _ (j v)), ← i_mul_left]
    refine tabInt_congr fun k => ?_
    dsimp only [g]
    rw [mul_assoc, mul_comm (a _)]
  · exact tabInt_congr fun k => by rw [hs (r.nodes e p k), ← i_mul_right]

end SoundW

theorem SoundK.eval_refines {i : d.Leg k} {a} (h : SoundK l p i a) {g} (hg : Fit (l.M i) p g)
    {s r : Sampler l} (hs : SampK s p i g) (hr : Refines r s p) :
    evalK s p i a g = evalK r p i a g := by
  let t (j k) := s.mode i p j (r.node i p k) *
    a (r.mode i p k) (fun x => g (x, s.node i p j))
  have lt : Lifts (uncurry t) :=
    (s.lift_val i (.const p) (.fst .id) (r.lift_at i (.const p) (.snd .id))).mul
      (h.lifts (Tablet.of (s.J × r.J))
        (r.lift_val i (.const p) (.snd (.fst .id)) (.snd .id))
        (((LiftsOn.id.snd.pair (s.lift_at i (.const p) (.fst (.fst .id)))).post hg.lift) : _)
        (fun _ => r.fit i p _) (fun _ => hg.slice _))
  refine Eq.trans ?_ ((tabInt_swap lt).trans ?_)
  · exact tabInt_congr fun j =>
      (h.left (hg.slice (s.node i p j))).expand (s.fit i p j).lift (hr i j)
  · refine tabInt_congr fun k => ?_
    symm
    let y := r.node i p k
    have slot := h.right (r.fit i p k)
    refine (congrArg _ (funext fun x => hs x y)).trans ?_
    refine (slot.tab s.J ?_ ?_).trans
      (tabInt_congr fun j => slot.mul (hg.slice _) (s.mode i p j y))
    · exact (s.lift_val i (.const p) (.fst .id) (.const y)).mul
        ((LiftsOn.id.snd.pair (s.lift_at i (.const p) (.fst .id))).post hg.lift : _)
    · exact fun j => (hg.slice _).cmul _

/-- Common refinements suffice. -/
theorem Adequate.extension {u : Filter (Sampler l)} (hu : Adequate fee u)
    (hr : ∀ p s, ∀ᶠ r in u, Refines r s p) : Extension l fee where
  samplers := ⟨u,hu⟩
  formulaW {p e a w} ha hw {s} hs := by
    have := hu.neBot
    unfold extW
    split
    · subst w
      simp [evalW]
    have h : ∃ t, SampW (l := l) t p e w := ⟨s,hs⟩
    rw [dite_eq_left h]
    obtain ⟨r,h₁,h₂⟩ := ((hr p h.choose).and (hr p s)).exists
    rw [ha.eval_refines hw h.choose_spec h₁, ha.eval_refines hw hs h₂]
  formulaK {p i a g} ha hg {s} hs := by
    have := hu.neBot
    unfold extK
    split
    · subst g
      exact (tabInt_zero (fun j => (ha.right (s.fit i p j)).zero)).symm
    have h : ∃ t, SampK (l := l) t p i g := ⟨s,hs⟩
    rw [dite_eq_left h]
    obtain ⟨r,h₁,h₂⟩ := ((hr p h.choose).and (hr p s)).exists
    rw [ha.eval_refines hg h.choose_spec h₁, ha.eval_refines hg hs h₂]

end Refinement

/-!
## Sampling kits

A filter of successful sampling grids for a box on profiles, here
at first without parameters in the geometry. Formal product lemma;
so to sample on product boxes it will suffice to have the one-dimensional
kits.
-/

section Kit

open Set

/-- Property of parameter spaces used for uniform bounds. -/
def Projects (A : Type) {R : Type} [Reps A R] : Prop :=
  ∀ {B S : Type} [Reps B S] {P : B × A → Prop}, DetectOn Set.univ P →
    DetectOn Set.univ (fun b => ∃ a : A, P (b,a))

section

variable {A R B S : Type} [Reps A R] [Reps B S]

theorem Projects.compact (h : CompactZ (univ : Set A)) : Projects A := by
  intro B S _ P hp
  exact (DetectOn.exists_compactZ (hp.mono (subset_univ _)) h).congr fun _ _ => by simp

theorem Projects.prod (h : Projects A) (g : Projects B) : Projects (A × B) := by
  intro C T _ P hp
  have h' : DetectOn univ (fun z : (C × A) × B => P (z.1.1,z.1.2,z.2)) :=
    hp.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) (mapsTo_univ ..)
  exact (h (g h')).congr fun _ _ => by simp

theorem Projects.cart [Zoom] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R] : Projects A := by
  intro B S _ P hp
  exact (hp.mono (subset_univ _)).exists_cart

end

variable [Zoom] {A R : Type} [Reps A R]

open Classical in
structure Grid (a : Box Unit A) where
  J : Tablet
  nonempty : Nonempty J
  node : J → A
  mode : J → A → KC
  lift_node : Lifts node
  lift_mode : Lifts (uncurry mode)
  fit (j) : Fit a () (mode j)
  price (j) : Price 0 (mode j)
  cardinal (j k) : mode j (node k) = if j = k then 1 else 0

def Grid.Expands {a : Box Unit A} (s : Grid a) (f : A → KC) : Prop :=
  ∀ x, f x = ∫ᶻ j, f (s.node j) * s.mode j x ∂tabZ _

def Kit (a : Box Unit A) (fee : ℝ) : Prop :=
  ∃ u : Filter (Grid a), u.NeBot ∧
    (∀ᶠ s in u, Price (-fee) (tabCard s.J)) ∧
    ∀ {P P' : Type} [Reps P P'] {f : P → A → KC},
      Projects P → Lifts (uncurry f) → (∀ p, Fit a () (f p)) →
        ∀ᶠ s in u, ∀ p, s.Expands (f p)

variable {B S : Type} [Reps B S] {a : Box Unit A} {b : Box Unit B} {q r : ℝ}

theorem Kit.mono (ha : Kit a q) (h : q ≤ r) : Kit a r :=
  let ⟨_, h₁,h₂,h₃⟩ := ha
  ⟨_, h₁, h₂.mono fun _ hp => hp.mono (neg_le_neg h), h₃⟩

section Product

def Grid.prod (s : Grid a) (t : Grid b) : Grid (a.prod b) where
  J := Tablet.of (s.J × t.J)
  nonempty := ⟨(s.nonempty.some,t.nonempty.some)⟩
  node j := (s.node j.1, t.node j.2)
  mode j x := s.mode j.1 x.1 * t.mode j.2 x.2
  lift_node := .pair (LiftsOn.id.fst.post s.lift_node) (LiftsOn.id.snd.post t.lift_node)
  lift_mode :=
    ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd.fst).post s.lift_mode).mul
      ((LiftsOn.id.fst.snd.pair LiftsOn.id.snd.snd).post t.lift_mode)
  fit j := {
    lift := (LiftsOn.id.fst.post (s.fit j.1).lift).mul (LiftsOn.id.snd.post (t.fit j.2).lift)
    arc h := ((s.fit _).arc h.1).mul ((t.fit _).arc h.2)
    tie h := congrArg₂ (· * ·) ((s.fit _).tie h.1) ((t.fit _).tie h.2)
    supp h := ⟨(s.fit _).supp (left_ne_zero_of_mul h), (t.fit _).supp (right_ne_zero_of_mul h)⟩ }
  price j x := by simpa using (s.price j.1 x.1).mul (t.price j.2 x.2)
  cardinal j k := by
    rw [s.cardinal, t.cardinal]
    by_cases h : j = k
    · simp [h]
    rw [ite_eq_right h]
    by_cases g : j.1 = k.1
    · simp [show j.2 ≠ k.2 from fun e => h (Prod.ext g e)]
    · simp [g]

variable [GenericTheory]

theorem Grid.expands_prod (s : Grid a) (t : Grid b) {f : A × B → KC}
    (hf : Lifts f) (hs : ∀ y, s.Expands fun x => f (x,y))
    (ht : ∀ x, t.Expands fun y => f (x,y)) : (s.prod t).Expands f := by
  rintro ⟨x,y⟩
  have lf : Lifts (fun j : s.J × t.J =>
      f ((s.prod t).node j) * (s.prod t).mode j (x,y)) :=
    ((s.prod t).lift_node.post hf).mul
      ((LiftsOn.id.pair (.const (x,y))).post (s.prod t).lift_mode)
  refine Eq.trans ?_ (tabInt_prod lf).symm
  refine (hs y x).trans (tabInt_congr fun i => ?_)
  rw [ht (s.node i) y, ← i_mul_right]
  refine tabInt_congr fun j => ?_
  rw [mul_assoc, mul_comm (t.mode ..)]
  rfl

theorem Kit.prod (ha : Kit a q) (hb : Kit b r)
    (Aπ : Projects A) (Bπ : Projects B) : Kit (a.prod b) (q+r) := by
  obtain ⟨u, un, uc, ue⟩ := ha
  obtain ⟨v, vn, vc, ve⟩ := hb
  refine ⟨(u ×ˢ v).map (uncurry Grid.prod), inferInstance, ?_, ?_⟩
  · refine eventually_map.mpr <| (uc.prod_mk vc).mono ?_
    rintro ⟨s,t⟩ ⟨h,g⟩
    change Price _ (tabCard (s.J × t.J))
    rw [tabCard_prod, neg_add]
    exact h.mul g
  intro P P' _ f h lf hf
  have U := ue (f := fun (z : P × B) x => f z.1 (x,z.2)) (h.prod Bπ)
    ((LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd)).post lf : _)
    (fun z => {
      lift := ((LiftsOn.id.pair (.const z.2)).post (hf z.1).lift : _)
      arc hx := (hf _).arc ⟨hx,b.tests.const _⟩
      tie hx := (hf _).tie ⟨hx,b.tests.self z.2⟩
      supp hx := ((hf _).supp hx).1 })
  have V := ve (f := fun (z : P × A) y => f z.1 (z.2,y)) (h.prod Aπ)
    ((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)).post lf : _)
    (fun z => {
      lift := ((LiftsOn.pair (.const z.2) .id).post (hf z.1).lift : _)
      arc hy := (hf _).arc ⟨a.tests.const _,hy⟩
      tie hy := (hf _).tie ⟨a.tests.self z.2,hy⟩
      supp hy := ((hf _).supp hy).2 })
  exact eventually_map.mpr <| (U.prod_mk V).mono fun z hz p =>
    z.1.expands_prod z.2 (hf p).lift (fun y => hz.1 (p,y)) (fun x => hz.2 (p,x))

end Product

section Chart

variable {P Q : Type} {a : Box P A} {b : Box Q B}

structure Pull (a : Box P A) (p : P) (b : Box Q B) (q : Q) (e : A → B) : Prop where
  lift : Lifts e
  walk {x} : a.tests.walk x → b.tests.walk (e ∘ x)
  tie {x y} : a.tests.tie x y → b.tests.tie (e x) (e y)
  supp {x} : b.fits q (e x) → a.fits p x

theorem Fit.pull {p : P} {q : Q} {e} (h : Pull a p b q e)
    {f : B → KC} (hf : Fit b q f) : Fit a p (f ∘ e) where
  lift := h.lift.post hf.lift
  arc hx := hf.arc (h.walk hx)
  tie hx := hf.tie (h.tie hx)
  supp hx := h.supp (hf.supp hx)

end Chart

section

variable (e : B ≃ A) (h : Pull b () a () e) (g : Pull a () b () e.symm)

def Grid.pull (e : B ≃ A) (h : Pull b () a () e) (g : Pull a () b () e.symm)
    (s : Grid a) : Grid b where
  J := s.J
  nonempty := s.nonempty
  node j := e.symm (s.node j)
  mode j := s.mode j ∘ e
  lift_node := s.lift_node.post g.lift
  lift_mode := ((LiftsOn.id.fst.pair (LiftsOn.id.snd.post h.lift)).post s.lift_mode : _)
  fit j := (s.fit j).pull h
  price j _ := s.price j _
  cardinal j k := by rw [comp_apply, e.apply_symm_apply, s.cardinal]

include h g

theorem Kit.pull (hk : Kit a q) : Kit b q := by
  obtain ⟨u, n, c, w⟩ := hk
  refine ⟨u.map (Grid.pull e h g), inferInstance, eventually_map.mpr c, ?_⟩
  intro P P' _ f hp lf hf
  have w' := w (f := fun p => f p ∘ e.symm) hp
    ((LiftsOn.id.fst.pair (LiftsOn.id.snd.post g.lift)).post lf : _)
    (fun p => (hf p).pull g)
  refine eventually_map.mpr (w'.mono fun s hs p y => ?_)
  have hy := hs p (e y)
  rw [comp_apply, e.symm_apply_apply] at hy
  exact hy

end

end Kit

/-!
## From a centered kit to sampling the profiles

Use a grid on each intercept after centering (the profile parameters
only influence the center). Uniformity in the kit definition then
handles all the parameters of a joint profile.
-/

section Transfer

variable [Zoom] {d : Dim} {k : Kind} {P P' : Type} [Reps P P']
variable {l : Layout d k P} {fee : ℝ}

def centered (l : Layout d k P) : Box Unit YT :=
  (l.widths.Y 0).prod (.free l.passive)

/-- Coordinates relative to the mark. -/
def localize (c : Y2) : YT ≃ YT where
  toFun y := (y.1 - c, y.2)
  invFun y := (y.1 + c, y.2)
  left_inv _ := Prod.ext (sub_add_cancel ..) rfl
  right_inv _ := Prod.ext (add_sub_cancel_right ..) rfl

theorem pull_localize (i : d.Leg k) (p : P) :
    Pull (l.Y i) p (centered l) () (localize (l.mark i p)) where
  lift := LiftsOn.pair (LiftsOn.id.fst.sub (.const _)) (.snd .id)
  walk {x} hx := by
    refine ⟨fun j => ⟨(hx.1 j).1.sub (.const _), fun t ht => ?_⟩, hx.2⟩
    change High _ (((x t).1 j - l.mark i p j) - ((x 0).1 j - l.mark i p j))
    rw [sub_sub_sub_cancel_right]
    exact (hx.1 j).2 t ht
  tie hx := ⟨congrArg (· - l.mark i p) hx.1, hx.2⟩
  supp {x} hx := by
    refine ⟨fun j => ?_, trivial⟩
    have h := hx.1 j
    change Price _ (x.1 j - l.mark i p j - 0) at h
    rwa [sub_zero] at h

theorem pull_localize_symm (i : d.Leg k) (p : P) :
    Pull (centered l) () (l.Y i) p (localize (l.mark i p)).symm where
  lift := LiftsOn.pair (LiftsOn.id.fst.add (.const _)) (.snd .id)
  walk {x} hx := by
    refine ⟨fun j => ⟨(hx.1 j).1.add (.const _), fun t ht => ?_⟩, hx.2⟩
    change High _ (((x t).1 j + l.mark i p j) - ((x 0).1 j + l.mark i p j))
    rw [add_sub_add_right_eq_sub]
    exact (hx.1 j).2 t ht
  tie hx := ⟨congrArg (· + l.mark i p) hx.1, hx.2⟩
  supp {x} hx := by
    refine ⟨fun j => ?_, trivial⟩
    have h := hx.1 j
    change Price _ (x.1 j + l.mark i p j - l.mark i p j) at h
    rw [add_sub_cancel_right] at h
    change Price _ (_ - 0)
    rwa [sub_zero]

def Grid.toSampler (hl : Setup l fee) (s : Grid (centered l)) : Sampler l where
  J := s.J
  nonempty := s.nonempty
  node i p j := (localize (l.mark i p)).symm (s.node j)
  mode i p j := s.mode j ∘ localize (l.mark i p)
  node_eq _ {_ _} h := by rw [h]
  mode_eq _ {_ _} h := by rw [h]
  cardinal i p j j' := by rw [comp_apply, Equiv.apply_symm_apply, s.cardinal]
  price _ _ j _ := s.price j _
  lift_node i := by
    have hn : Lifts (fun z : P × s.J => s.node z.2) := LiftsOn.id.snd.post s.lift_node
    exact .pair (hn.fst.add (LiftsOn.id.fst.post (hl.mark i))) hn.snd
  lift_mode i :=
    ((LiftsOn.id.snd.fst.pair <|
      (LiftsOn.id.snd.snd.fst.sub (LiftsOn.id.fst.post (hl.mark i))).pair
        LiftsOn.id.snd.snd.snd).post s.lift_mode : _)
  comfy i j := by
    have hf := fun p => (s.fit j).pull (pull_localize (l := l) i p)
    exact {
      lift := ((LiftsOn.pair (.const j) <|
        (LiftsOn.id.snd.fst.sub (LiftsOn.id.fst.post (hl.mark i))).pair
          LiftsOn.id.snd.snd).post s.lift_mode : _)
      arc {p _} hp hx := by
        rw [hl.discrete] at hp
        rw [show p = _ from hp]
        exact (hf _).arc hx
      tie {p p'} _ _ hp hx := by
        rw [hl.discrete] at hp
        rw [show p = p' from hp]
        exact (hf _).tie hx
      supp h := (hf _).supp h
      slow {p} x hp := by
        rcases isEmpty_or_nonempty l.tests.code.D with h | ⟨⟨z⟩⟩
        · convert l.tests.code.const 0 using 1
        convert l.tests.code.const (s.mode j (localize (l.mark i (p z)) x)) using 1
        funext z'
        rw [hl.plots i hp z' z]
        rfl }

/-- The required eventual-expansion property in one slot,
uniform over auxiliary parameters. -/
def Roomy (u : Filter (Sampler l)) : Prop :=
  ∀ {A R : Type} [Reps A R] {p : A → P} {i : d.Leg k} {f : A → YT → KC},
    Projects A → Lifts p → Lifts (uncurry f) →
    (∀ a, Fit (l.Y i) (p a) (f a)) →
    ∀ᶠ s in u, ∀ a, Single s (p a) i (f a)

theorem Kit.room (hl : Setup l fee) (hk : Kit (centered l) fee) :
    ∃ u : Filter (Sampler l),
      u.NeBot ∧ (∀ᶠ s in u, Price (-fee) (tabCard s.J)) ∧ Roomy u := by
  obtain ⟨u,n,c,e⟩ := hk
  refine ⟨u.map (Grid.toSampler hl), inferInstance, eventually_map.mpr c, ?_⟩
  intro A R _ p i f ha lp lf hf
  let g (a) := f a ∘ (localize (l.mark i (p a))).symm
  have lc : Lifts fun z : A × YT => l.mark i (p z.1) :=
    (LiftsOn.id.fst.post lp).post (hl.mark i)
  have ss := e (f := g) ha
    ((LiftsOn.id.fst.pair ((LiftsOn.id.snd.fst.add lc).pair LiftsOn.id.snd.snd)).post lf : _)
    (fun a => (hf a).pull (pull_localize_symm i _))
  refine eventually_map.mpr (ss.mono fun s hs a x => ?_)
  have h := hs a (localize (l.mark i (p a)) x)
  dsimp only [g, comp_apply] at h
  rw [Equiv.symm_apply_apply] at h
  exact h

namespace Roomy
variable {u : Filter (Sampler l)} (hu : Roomy u)
include hu

theorem refine (p : P) (s : Sampler l) : ∀ᶠ r in u, Refines r s p :=
  eventually_all.mpr fun i =>
    hu (f := s.mode i p) (Projects.compact compactZ_tabular) (.const p)
      (s.lift_val i (.const p) (.fst .id) (.snd .id)) (s.fit i p)

variable {A R : Type} [Reps A R] {p : A → P}

theorem open_leg {i : d.Leg k} {g : A → XT × YT → KC}
    (ha : Projects A) (lp : Lifts p) (lg : Lifts (uncurry g))
    (hg : ∀ a, Fit (l.M i) (p a) (g a)) :
    ∀ᶠ s in u, ∀ a, SampK s (p a) i (g a) := by
  let f (z : A × XT) (y : YT) := g z.1 (z.2,y)
  have h := hu (i := i) (f := f) (ha.prod Projects.cart)
    (LiftsOn.id.fst.post lp : _)
    ((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)).post lg : _)
    (fun z => {
      lift := ((LiftsOn.pair (.const z.2) .id).post (hg z.1).lift : _)
      arc hy := (hg _).arc ⟨l.X.tests.const _,hy⟩
      tie hy := (hg _).tie ⟨l.X.tests.self z.2,hy⟩
      supp hy := ((hg _).supp hy).2 })
  exact h.mono fun s hs a x y =>
    (hs (a,x) y).trans (tabInt_congr fun _ => mul_comm ..)

omit hu in
private theorem lift_update {z : A → d.Part → YT} {f : A → YT}
    (hz : Lifts z) (v : d.Part) (hf : Lifts f) :
    Lifts fun a => update (z a) v (f a) := by
  refine LiftsOn.pi fun i => ?_
  by_cases h : i = v
  · subst i
    simp only [update_self]
    exact hf
  · simp only [update_of_ne h]
    exact hz.apply i

omit hu in
private theorem fit_one {p : P} {e : d.Edge k} {w} (hw : Fit (l.W e) p w)
    (z : d.Part → YT) (v : d.Part) :
    Fit (l.Y (d.hit e v)) p (fun x => w (update z v x)) where
  lift := (lift_update (.const z) v .id).post hw.lift
  arc {x} hx := by
    refine hw.arc (x := fun r => update z v (x r)) (fun i => ?_)
    by_cases h : i = v
    · subst i
      simpa
    · simp only [update_of_ne h]
      exact (l.Y _).tests.const _
  tie {x y} hxy := by
    refine hw.tie (x := update z v x) (y := update z v y) (fun i => ?_)
    by_cases h : i = v
    · subst i
      simpa
    · simp only [update_of_ne h]
      exact (l.Y _).tests.self _
  supp h := by simpa using hw.supp h v

theorem edge [GenericTheory] {e : d.Edge k} {w : A → (d.Part → YT) → KC}
    (ha : Projects A) (lp : Lifts p) (lw : Lifts (uncurry w))
    (hw : ∀ a, Fit (l.W e) (p a) (w a)) :
    ∀ᶠ s in u, ∀ a, SampW s (p a) e (w a) := by
  let f v (z : A × (d.Part → YT)) x := w z.1 (update z.2 v x)
  have h : ∀ᶠ s in u, ∀ v z, Single s (p z.1) (d.hit e v) (f v z) := by
    refine eventually_all.mpr fun v => ?_
    exact hu (ha.prod Projects.cart) (LiftsOn.id.fst.post lp : _)
      ((LiftsOn.id.fst.fst.pair (lift_update (.snd (.fst .id)) v (.snd .id))).post lw : _)
      (fun z => fit_one (hw z.1) z.2 v)
  refine h.mono fun s hs a x => ?_
  have := s.nonempty
  refine Product.every (w a) x (fun v => s.node (d.hit e v) (p a))
    (fun v j => s.mode (d.hit e v) (p a) j (x v))
    (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)
    ?_ (fun v => s.lift_val _ (.const _) .id (.const _)) (fun z _ v => hs v (a,z) (x v))
  intro t
  refine LiftsOn.post (LiftsOn.pi (fun v => ?_)) (hw a).lift
  by_cases hv : v ∈ t
  · simpa only [ite_eq_left hv] using s.lift_at _ (.const (p a)) (LiftsOn.id.apply v)
  · simp only [ite_eq_right hv]
    exact .const _

end Roomy

theorem Kit.extension [GenericTheory] (hl : Setup l fee)
    (hk : Kit (centered l) fee) : Extension l fee := by
  obtain ⟨u,n,c,w⟩ := hk.room hl
  have h : Projects P := Projects.compact hl.compact
  exact Adequate.extension (u := u) {
    neBot := n
    card := c
    comfyW hw := w.edge h .id hw.lift hw.fit
    comfyK hg := w.open_leg h .id hg.lift hg.fit
    fitW {p e f} hf :=
      (w.edge (w := fun _ => f) h (.const p) (LiftsOn.id.snd.post hf.lift : _) (fun _ => hf)).mono
        (fun _ hs => hs p)
    fitK {p i g} hg :=
      (w.open_leg (g := fun _ => g) h (.const p)
        (LiftsOn.id.snd.post hg.lift : _) (fun _ => hg)).mono (fun _ hs => hs p)
  } w.refine

end Transfer

/-!
## Reducing the centered box to four scalar coordinates

For passive arguments we invert the period lattice, tracking the
exact cost of regularity after this change.
-/

section Axes

variable [Zoom]
open scoped Matrix

def Short (p q : ℝ) : Box Unit K :=
  ⟨.discK q, fun _ x => Price p x⟩

def Circle (q : ℝ) : Box Unit K :=
  .free {
    walk := (Tests.discK q).walk
    const := (Tests.discK q).const
    tie x y := IntK (x-y)
    self _ := by simp }

structure ScalarKits : Prop where
  short {p q} : p ≤ q → Kit (Short p q) (q-p)
  circle {q} : 0 ≤ q → Kit (Circle q) q

private def two : Y2 ≃ K × K where
  toFun y := (y 0, y 1)
  invFun x := ![x.1,x.2]
  left_inv _ := funext (by intro i; fin_cases i <;> rfl)
  right_inv _ := rfl

private theorem lifts_two : Lifts two :=
  .pair (LiftsOn.id.apply _) (LiftsOn.id.apply _)

private theorem lifts_two' : Lifts two.symm := by
  refine LiftsOn.pi fun i => ?_
  fin_cases i
  · exact .fst .id
  · exact .snd .id

theorem ScalarKits.delay [GenericTheory] (h : ScalarKits) (w : Widths)
    (hx : w.spot ≤ w.x) (hb : w.pulse ≤ w.b) :
    Kit (w.Y 0) ((w.x - w.spot) + (w.b - w.pulse)) := by
  have hk := (h.short hx).prod (h.short hb) Projects.cart Projects.cart
  refine hk.pull two ?_ ?_
  · exact {
      lift := lifts_two
      walk hx := ⟨hx 0,hx 1⟩
      tie {x y} e := ⟨congrFun e 0,congrFun e 1⟩
      supp hx i := by
        rw [show (0 : Unit → Y2) () i = 0 from rfl, sub_zero]
        fin_cases i
        · exact hx.1
        · exact hx.2 }
  · exact {
      lift := lifts_two'
      walk hx i := by
        fin_cases i
        · exact hx.1
        · exact hx.2
      tie {x y} e := congrArg two.symm (Prod.ext e.1 e.2)
      supp hx := ⟨by simpa only [Pi.zero_apply, sub_zero] using! hx 0,
        by simpa only [Pi.zero_apply, sub_zero] using! hx 1⟩ }

section Screw

private abbrev walks (q : ℝ) := (Tests.discK q).walk

private theorem walks_mul {q r p : ℝ} {x : K → K} {a : K}
    (hx : walks q x) (ha : Price r a) (eqn : q+r = p) :
    walks p (fun t => x t * a) := by
  refine ⟨hx.1.mul (.const a), fun t ht => ?_⟩
  rw [← sub_mul, ← eqn]
  exact (hx.2 t ht).mul_price ha

private theorem walks_add {q : ℝ} {x y : K → K} (hx : walks q x) (hy : walks q y) :
    walks q (fun t => x t + y t) := by
  refine ⟨hx.1.add hy.1, fun t ht => ?_⟩
  rw [add_sub_add_comm]
  exact (hx.2 t ht).add (hy.2 t ht)

/-- Triangular coordinates for a pair of circle variables. -/
private def axes {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (μ : K) : TV ≃ K × K where
  toFun x := (x 0 * a, (x 1 + x 0 * μ) * b)
  invFun y :=
    let t := y.1 * a⁻¹
    two.symm (t, y.2 * b⁻¹ + t * -μ)
  left_inv x := by
    change two.symm (_, _) = _
    rw [mul_inv_cancel_right₀ ha, mul_inv_cancel_right₀ hb, mul_neg, add_neg_cancel_right]
    exact two.symm_apply_apply x
  right_inv y := by
    change (y.1*a⁻¹*a, (y.2*b⁻¹ + (y.1*a⁻¹)* -μ + (y.1*a⁻¹)*μ)*b) = y
    simp [ha,hb]

private theorem axisKit [GenericTheory] (h : ScalarKits)
    {s : Tests TV} {q r : ℝ} {a b μ : K}
    (ha : ExactPrice r a) (hb : ExactPrice 0 b) (hm : Price 0 μ)
    (hq : 0 ≤ q) (hqr : 0 ≤ q+r)
    (walk : s.walk = (Tests.boxK fun _ => q).walk)
    (tie :
      let e := axes ha.ne_zero hb.ne_zero μ
      ∀ x y, s.tie x y ↔ IntK ((e x).1 - (e y).1) ∧ IntK ((e x).2 - (e y).2)) :
    Kit (.free s) ((q+r)+q) := by
  have hk := (h.circle hqr).prod (h.circle hq) Projects.cart Projects.cart
  let e := axes ha.ne_zero hb.ne_zero μ
  refine hk.pull e ?_ ?_
  · exact {
      lift :=
        let h' (i) : Lifts fun x : TV => x i := LiftsOn.id.apply i
        .pair ((h' 0).mul (.const a))
          (((h' 1).add ((h' 0).mul (.const μ))).mul (.const b))
      walk {x} hx := by
        change s.walk x at hx
        rw [walk] at hx
        exact ⟨walks_mul (hx 0) ha.price rfl,
          walks_mul (walks_add (hx 1) (walks_mul (hx 0) hm (add_zero q))) hb.price (add_zero q)⟩
      tie hx := (tie _ _).mp hx
      supp _ := trivial }
  · exact {
      lift :=
        let t : Lifts fun y : K × K => y.1 * a⁻¹ := LiftsOn.id.fst.mul (.const _)
        (t.pair ((LiftsOn.id.snd.mul (.const b⁻¹)).add (t.mul (.const (-μ))))).post lifts_two'
      walk {y} hy := by
        change s.walk (e.symm ∘ y)
        rw [walk]
        have wt : walks q (fun z => (y z).1 * a⁻¹) :=
          walks_mul hy.1 ha.inv.price (by ring)
        intro i
        fin_cases i
        · exact wt
        · exact walks_add (walks_mul hy.2 hb.inv.price (by ring))
            (walks_mul wt hm.neg (add_zero q))
      tie {x y} hy := by
        apply (tie _ _).mpr
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact hy
      supp _ := ⟨trivial,trivial⟩ }

end Screw

private theorem exactTau : ExactPrice 0 (2 * K.pi) := by
  have h : ExactPrice 0 (2 : K) := by
    simpa [map_ofNat] using ExactPrice.real (show (2 : ℝ) ≠ 0 from two_ne_zero)
  simpa using h.mul ExactPrice.pi_const

theorem ScalarKits.extension [GenericTheory] (h : ScalarKits)
    {d : Dim} {k : Kind} {P R : Type} [Reps P R]
    {l : Layout d k P} {fee} (hl : Setup l fee) : Extension l fee := by
  obtain ⟨f,μ,q,r,hq,_,hm,hf,lf,w,tie,feeH⟩ := hl.mesh
  obtain ⟨r',e⟩ := exists_exact lf.ne_zero
  have er := e.low_iff.mp lf
  have hqr : 0 ≤ q + r' := by linarith [e.price_iff.mp hf]
  have hk : Kit (.free l.passive) ((q+r')+q) := by
    let b := (2 * K.pi)⁻¹
    have hb : ExactPrice 0 b := by simpa only [neg_zero] using exactTau.inv
    have ha : ExactPrice r' (f * b) := by simpa using e.mul hb
    apply axisKit h ha hb hm hq hqr w
    intro _ x y
    change _ ↔ IntK (x 0 * (f*b) - y 0 * (f*b)) ∧
      IntK ((x 1 + x 0 * μ)*b - (y 1 + y 0 * μ)*b)
    rw [tie,
      show x 0 * (f*b) - y 0 * (f*b) = f * (x 0 - y 0) / (2*K.pi) by dsimp [b]; ring,
      show (x 1 + x 0 * μ)*b - (y 1 + y 0 * μ)*b =
        ((x 1 - y 1) + μ * (x 0 - y 0)) / (2*K.pi) by dsimp [b]; ring]
    exact ⟨fun g => ⟨g.fast,g.slow⟩, fun g => ⟨g.1,g.2⟩⟩
  have both := (h.delay _ hl.spot hl.pulse).prod hk Projects.cart Projects.cart
  exact Kit.extension hl (both.mono (by linarith only [er,feeH]))

end Axes

/-!
## The one-dimensional sampling kits
-/

section Scalar

open Set

variable [Zoom]

/-! ### Uniform bounds -/

abbrev Radii (p : ℝ) := {b : K // mon p ≤ b ∧ Price p b}

instance (p) : Nonempty (Radii p) := ⟨⟨_, le_rfl, Price.mon _⟩⟩

theorem Radii.pos {p} (b : Radii p) : 0 < b.val :=
  (mon_pos p).trans_le b.property.1

theorem Radii.exact {p} (b : Radii p) : ExactPrice p b.val :=
  ⟨b.property.2, (ExactPrice.mon _).low.of_abs_le (by
    rw [abs_of_pos (mon_pos _), abs_of_pos b.pos]; exact b.property.1)⟩

theorem uniform [IntegrationTheory] {A R : Type} [Reps A R] (π : Projects A)
    {p} {g : A → KC} {x : A → K} (hg : Lifts g) (hx : Lifts x)
    (h : ∀ a, g a ≠ 0 → Price p (x a)) :
    ∃ b : Radii p, ∀ a, g a ≠ 0 → |x a| ≤ b.val := by
  let good (b : K) := ∀ a, g a ≠ 0 → |x a| ≤ b
  have limit (q : ℝ) (hq : q < p) : good (mon q) :=
    fun a ha => (price_mon_all_iff.mp (h a ha) _ hq).le
  have lift : DetectOn univ (fun b => ¬good b) := by
    simp only [good, not_forall, not_le]
    refine π (P := fun z : K × A => ∃ _ : g z.2 ≠ 0, z.1 < |x z.2|) ?_
    simp only [exists_prop]
    exact (DetectOn.ne (LiftsOn.id.snd.post hg) (.const 0)).and
      (.lt (.fst .id) (LiftsOn.id.snd.post hx).abs)

  obtain ⟨q,hq⟩ := exists_rat_lt p
  have compact : CompactZ (Icc (mon p) (mon q)) := by
    simpa [boxZ_set_k, uIcc_of_le (mon_strictAnti hq).le] using
      (boxZ (mon p) (mon q)).compact_set
  let I := {r : ℚ // (r : ℝ) < p}
  let i : I := ⟨q,hq⟩
  have : Nonempty I := ⟨i⟩
  obtain ⟨b, hb, lim⟩ := compact.countable_inter
    (P := fun (j : I) b => good b ∧ Price j.val b) (fun j => by
      rw [show (fun b => ¬(good b ∧ Price j.val b)) = fun b => ¬good b ∨ ¬Price j.val b
        from funext fun _ => propext (by tauto)]
      exact (lift.mono (subset_univ _)).or (.not_price .id _))
    (fun F =>
      let ⟨m,h⟩ := (insert i F).exists_le
      have le (j : I) hj : (j.val : ℝ) ≤ m.val := Rat.cast_le.mpr (h j hj)
      ⟨mon m.val, ⟨(mon_strictAnti m.property).le,
        mon_strictAnti.antitone (le i (Finset.mem_insert_self ..))⟩, fun j hj =>
          ⟨limit _ m.property, (Price.mon _).mono (le _ (Finset.mem_insert_of_mem hj))⟩⟩)
  refine ⟨⟨b, hb.1, Price.close fun r hr => ?_⟩, (lim i).1⟩
  obtain ⟨t,lt,gt⟩ := exists_rat_btwn hr
  exact (lim ⟨t,gt⟩).2.mono lt.le

/-! ### Odd discrete Fourier transform -/

open J Classical
open scoped ZoomCalc.Tablet

namespace Radii

variable {q : ℝ} (r : Radii (-q))

def n : Zed := Zed.floor r.val + 1
theorem n_gt : r.val < r.n.val := K.lt_floor_add_one _
theorem n_pos : 0 < r.n.val := r.pos.trans r.n_gt
def M : K := r.n.val + r.n.val + 1
abbrev J := r.n.set

theorem n_lt : r.n.val < r.M := by
  unfold M; linarith [r.n_pos]

theorem Mpos : 0 < r.M := r.n_pos.trans r.n_lt

theorem paid (hq : 0 ≤ q) : ExactPrice (-q) r.M := by
  have cheap : Price (-q) (1:K) := Price.one.mono (neg_nonpos.mpr hq)
  have pn : Price (-q) r.n.val := (r.exact.price.add cheap).of_le
    r.n_pos.le (by exact add_le_add_left (K.floor_le _) _)
  refine ⟨(pn.add pn).add cheap, r.exact.low.of_abs_le ?_⟩
  rw [abs_of_pos r.pos, abs_of_pos r.Mpos]
  exact (r.n_gt.trans r.n_lt).le

theorem card : tabCard r.J = r.M :=
  (Zed.card_set _).trans (max_eq_left r.Mpos.le)

def freq (j : r.J) := j.val.val

theorem lifts_freq : Lifts r.freq := Zed.lifts_val_iff.mpr LiftsOn.id.val

theorem bound (j) : |r.freq j| ≤ r.n.val := by
  rw [freq, ← Zed.val_abs]
  exact j.prop

def pt (j) := r.freq j / r.M

theorem lifts_pt : Lifts r.pt :=
  r.lifts_freq.div (.const _) (fun _ _ => r.Mpos.ne')

theorem inside (j) : |r.pt j| < 1/2 := by
  rw [pt, abs_div, abs_of_pos r.Mpos, div_lt_iff₀ r.Mpos]
  unfold M
  linarith [r.bound j]

def scale := KC.ofK r.M⁻¹

def mode (j) (x : K) :=
  ∫ᶻ k, r.scale * KC.wave (r.freq k * (x - r.pt j)) ∂tabZ _

theorem int_small {x : K} (h : IntK x) (lt : |x| < 1) : x = 0 := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · linarith [h.add_one_le .zero hx, (abs_lt.mp lt).1]
  · exact hx
  · linarith [IntK.zero.add_one_le h hx, (abs_lt.mp lt).2]

theorem no_alias {i j} (h : i ≠ j) : KC.wave (r.pt i - r.pt j) ≠ 1 := by
  rw [Ne, KC.wave_eq_one_iff]
  intro hint
  apply h
  have e := int_small hint ((abs_sub _ _).trans_lt (by linarith [r.inside i, r.inside j]))
  rw [pt, pt, ← sub_div, div_eq_zero_iff] at e
  exact Subtype.ext (Zed.val_injective (sub_eq_zero.mp (e.resolve_right r.Mpos.ne')))

variable [GenericTheory] [IntegrationTheory]

theorem cardinal (i j) : r.mode j (r.pt i) = if i = j then 1 else 0 := by
  unfold mode
  split
  next e =>
    simp only [e, sub_self, mul_zero, KC.wave_zero, mul_one]
    rw [tabInt_const, card, KC.smul_def, scale, ← KC.ofK_mul,
      mul_inv_cancel₀ r.Mpos.ne', KC.ofK_one]
  next h =>
    rw [i_mul_left]
    apply mul_eq_zero_of_right
    let d := r.pt i - r.pt j
    let f (x : K) := KC.wave (x*d)
    have lf : Lifts f := (LiftsOn.id.mul (.const d)).wave
    have same : f (r.n.val + 1) = f (-r.n.val) := by
      rw [show r.n.val + 1 = -r.n.val + r.M by unfold M; ring]
      rw [show f _ = KC.wave ((-r.n.val + r.M)*d) from rfl, add_mul, KC.wave_add]
      have : r.M*d = r.freq i - r.freq j := by
        rw [show d = r.pt i - r.pt j from rfl, pt, pt, ← sub_div, mul_div_cancel₀ _ r.Mpos.ne']
      rw [this, freq, freq, (i.val.int.sub j.val.int).wave_eq_one, mul_one]
    have telescope := gridBoxZ_telescope r.n.int.neg (r.n.int.add .one)
      (by linarith [r.n_pos]) (lf.mono (subset_univ _))
    rw [same, sub_self, add_sub_cancel_right] at telescope
    refine (mul_eq_zero.mp ?_).resolve_left
      (show KC.wave d - 1 ≠ 0 from sub_ne_zero.mpr (r.no_alias h))
    change (_ - 1) * (∫ᶻ k, f k.val.val ∂tabZ r.J) = 0
    rw [tabInt_zed_set _ (lf.mono (subset_univ _)), ← i_mul_left, ← telescope]
    refine integralZ_congr fun x _ => ?_
    simp only [f, add_mul, one_mul, KC.wave_add]
    ring

/-- Reproduce a single wave. Exchange sums, then reverse the DFT pairing. -/
theorem reproduce (a) (x : K) :
    (∫ᶻ j, KC.wave (r.freq a * r.pt j) * r.mode j x ∂tabZ _) = KC.wave (r.freq a * x) := by
  let g j k := KC.wave (r.freq a * r.pt j) *
    (r.scale * KC.wave (r.freq k * (x - r.pt j)))
  have lg : Lifts (uncurry g) :=
    let l := LiftsOn.id.fst.post r.lifts_pt (B := r.J)
    ((LiftsOn.const _).mul l).wave.mul ((LiftsOn.const _).mul
      ((LiftsOn.id.snd.post r.lifts_freq).mul ((LiftsOn.const _).sub l)).wave)
  refine (tabInt_congr (fun _ => (i_mul_left ..).symm)).trans ((tabInt_swap lg).trans ?_)
  have inner (k) : integralZ (tabZ _) (fun j => g j k) =
      KC.wave (r.freq k * x) * r.mode k (r.pt a) := by
    rw [mode, ← i_mul_left]
    refine tabInt_congr fun j => ?_
    unfold g
    rw [mul_left_comm, ← KC.wave_add]
    conv => rhs; rw [mul_left_comm, ← KC.wave_add]
    congr 2
    unfold pt; ring
  simp only [inner, cardinal]
  rw [tabInt_single a]
  · simp
  · intro k hk
    rw [ite_eq_right (Ne.symm hk), mul_zero]

omit [IntegrationTheory] in
theorem lifts_mode : Lifts (uncurry r.mode) :=
  LiftsOn.tabInt ((LiftsOn.const _).mul ((LiftsOn.id.snd.post r.lifts_freq).mul
    (LiftsOn.id.fst.snd.sub (LiftsOn.id.fst.fst.post r.lifts_pt))).wave)

def grid [ElemTheory] (hq : 0 ≤ q) : Grid (Circle q) where
  J := Tablet.of r.J
  nonempty := ⟨⟨0, Zed.mem_set.mpr (abs_zero.trans_le r.n_pos.le)⟩⟩
  node := r.pt
  mode := r.mode
  lift_node := r.lifts_pt
  lift_mode := r.lifts_mode
  fit j := {
    lift := (LiftsOn.pair (.const j) .id).post r.lifts_mode
    supp _ := trivial
    tie {x y} h := tabInt_congr fun k => congrArg (r.scale * ·) (KC.wave_eq_wave_iff.mpr (by
      rw [← mul_sub, sub_sub_sub_cancel_right]
      exact k.val.int.mul h))
    arc {x} hx := arc_integralZ_finite (fun k _ =>
      (Arc.const _).mul (((Arc.const _).mul (hx.1.sub (.const _))).wave fun t ht => by
        rw [← mul_sub, sub_sub_sub_cancel_right]
        have hp := (r.paid hq).price.of_abs_le
          ((r.bound k).trans (r.n_lt.le.trans (le_abs_self _)))
        simpa using hp.mul (hx.2 t ht).price))
      (fun _ _ => (LiftsOn.const _).mul (r.lifts_freq.mul (.const _)).wave)
  }
  price j x := by
    have p : Price q r.scale := by simpa only [scale,neg_neg] using (r.paid hq).inv.price.ofK
    rw [show 0 = -q + (q + 0) by ring]
    exact price_tabInt (r.card.symm ▸ (r.paid hq).price)
      ((LiftsOn.const _).mul (r.lifts_freq.mul (.const _)).wave)
      (fun _ => p.mul (.wave _))
  cardinal j i := (r.cardinal i j).trans (by split_ifs <;> grind)

theorem interpolation [FourierTheory] {f : K → KC} (lf : Lifts f) (per : PeriodicZ f)
    (band : ∀ k, CartInt k → fourierCoeffZ f k ≠ 0 → |k| ≤ r.val) (x : K) :
    f x = ∫ᶻ j, f (r.pt j) * r.mode j x ∂tabZ _ := by
  let c := fourierCoeffZ f
  have lc := lifts_fourierCoeffZ lf
  have gs : GridSupportZ c := ⟨_, fun k hk hn =>
    r.exact.price.of_abs_le ((band k hk hn).trans (le_abs_self _))⟩
  have synth (x) : f x = ∫ᶻ k, KC.wave (r.freq k * x) * c (r.freq k) ∂tabZ _ := by
    have lift : Lifts fun k => KC.wave (k * x) * c k :=
      (LiftsOn.id.mul (.const x)).wave.mul lc
    refine (congrFun (synthZ_fourierCoeffZ lf per gs) x).symm.trans ?_
    simp only [synthZ_apply, smul_eq_mul, waveZ, pairZ_k]
    refine Eq.trans ?_ (tabInt_zed_set _ (lift.mono (subset_univ _))).symm
    exact gridZ_eq_gridBoxZ (lift.mono (subset_univ _)) fun k hk hn =>
      mem_gridBoxZ_set_k.mpr ⟨cartInt_k.mp hk, abs_le.mp
        ((band k hk (right_ne_zero_of_mul hn)).trans r.n_gt.le)⟩
  let g (k j) := KC.wave (r.freq k * r.pt j) * r.mode j x * c (r.freq k)
  have lg : Lifts (uncurry g) :=
    (((LiftsOn.id.fst.post r.lifts_freq).mul (LiftsOn.id.snd.post r.lifts_pt)).wave.mul
      ((LiftsOn.id.snd.pair (.const x)).post r.lifts_mode)).mul
        ((LiftsOn.id.fst.post r.lifts_freq).post lc)
  rw [synth]
  refine Eq.trans ?_ ((tabInt_swap lg).trans ?_)
  · refine tabInt_congr fun k => ?_
    rw [← r.reproduce k x, ← i_mul_right]
  · refine tabInt_congr fun j => ?_
    rw [synth (r.pt j), ← i_mul_right]
    exact tabInt_congr fun _ => mul_right_comm ..

end Radii

variable {p q : ℝ}

theorem walk_of_disc {x : K} {y : K → K} (hy : Arc y) (h : MapsTo y delta (disc q x)) :
    (Tests.discK q).walk y :=
  ⟨hy, fun _ ht => (mem_disc.mp (h ht)).sub_trans
    (mem_disc.mp (h zero_mem_delta)).sub_symm⟩

section
variable [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory]

/-! ### Periodic kit -/

theorem circleKit (hq : 0 ≤ q) : Kit (Circle q) q := by
  refine ⟨atTop.map (fun r => Radii.grid r hq), inferInstance, ?_, ?_⟩
  · exact eventually_map.mpr (Eventually.of_forall fun r =>
      show Price _ (tabCard r.J) from r.card.symm ▸ (r.paid hq).price)
  intro P R _ f π lf hf
  have per (a) : PeriodicZ (f a) :=
    fun x y hy => (hf a).tie (show IntK _ by rw [add_sub_cancel_left]; exact cartInt_k.mp hy)
  have spectral (a) := (hol_iff_fourierCoeffZ (hf a).lift (per a) (q := q)).mp
    (fun _ _ hy h => (hf a).arc (walk_of_disc hy h))
  let N := Zed.floor (mon (-q-1))
  let x (z : P × N.set) := z.2.val.val
  have lx : Lifts x := Zed.lifts_val_iff.mpr LiftsOn.id.snd.val
  have lc : Lifts fun z => fourierCoeffZ (f z.1) (x z) :=
    liftsOn_fourierCoeffZ ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post lf) lx
  obtain ⟨r, bound⟩ := uniform (π.prod (Projects.compact compactZ_tabular)) lc lx
    (fun z => spectral z.1 _ (cartInt_k.mpr z.2.val.int))
  refine eventually_map.mpr (eventually_atTop.2 ⟨r, fun r' hr a =>
    r'.interpolation (hf a).lift (per a) fun k hk hn => ?_⟩)
  let i : Zed := ⟨k, cartInt_k.mp hk⟩
  have mem : i ∈ N.set := by
    apply Zed.mem_set.mpr
    unfold N
    rw [Zed.le_floor, Zed.val_abs]
    exact (price_mon_all_iff.mp (spectral a k hk hn) _ (by linarith)).le
  exact (bound (a,⟨i,mem⟩) hn).trans hr

end

/-! ### Compact kit

Normalize to support [-1/4,1/4], then the periodic construction
and a final taper.
-/

def taper (x : K) :=
  KC.ofK ((3 + x * 4).smoothTransition * (3 + x * (-4)).smoothTransition)

theorem lifts_taper : Lifts taper :=
  (.ofK (.mul (.smoothTransition (.add (.const _) (.mul .id (.const _))))
    (.smoothTransition (.add (.const _) (.mul .id (.const _))))))

theorem price_taper (x : K) : Price 0 (taper x) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).ofK.mono (by norm_num)

theorem arc_taper [ElemTheory] (hq : 0 ≤ q)
    {x} (hx : (Tests.discK q).walk x) : Arc (fun t => taper (x t)) :=
  have aux (a : K) (ha : Price 0 a) : Arc (fun t => (3 + x t * a).smoothTransition) :=
    .smoothTransition (.add (.const _) (.mul hx.1 (.const a))) fun t ht => by
      rw [add_sub_add_left_eq_sub, ← sub_mul]
      simpa using ((hx.2 t ht).price.mono hq).mul ha
  .ofK (.mul (aux _ (.ofNat _)) (aux _ (.neg (.ofNat _))))

open ZoomCalc.K.smoothTransition

theorem taper_inside {x : K} (h : |x| ≤ 1/2) : taper x = 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rw [taper, one_of_one_le (by linarith : 1 ≤ 3 + x * 4),
    one_of_one_le (by linarith : 1 ≤ 3 + x * (-4)), one_mul, KC.ofK_one]

theorem taper_outside {x : K} (h : 3/4 ≤ |x|) : taper x = 0 := by
  rcases le_abs.mp h with h|h
  · rw [taper, zero_of_nonpos (by linarith : 3 + x * (-4) ≤ 0), mul_zero, KC.ofK_zero]
  · rw [taper, zero_of_nonpos (by linarith : 3 + x * 4 ≤ 0), zero_mul, KC.ofK_zero]

theorem walk_mul {x} (hx : (Tests.discK q).walk x) {c : K} (hc : Price p c)
    {r : ℝ} (h : q + p = r) : (Tests.discK r).walk (fun t => x t * c) := by
  subst r
  exact ⟨hx.1.mul (.const _), fun t ht => (sub_mul (x t) (x 0) c) ▸ (hx.2 t ht).mul_price hc⟩

theorem period_near [IntegrationTheory] {g : K → KC}
    (h : ∀ x, g x ≠ 0 → |x| ≤ 1/4)
    {x} (hx : |x| < 3/4) : periodizeZ g x = g x := by
  rw [periodizeZ_apply]
  refine (gridZ_eq_single (f := fun y => g (x + y)) .zero ?_).trans (by rw [add_zero])
  intro y hy hn
  by_contra e
  apply hn
  apply Radii.int_small (cartInt_k.mp hy)
  have he := abs_sub (x + y) x
  rw [add_sub_cancel_left] at he
  linarith [h _ e]

variable [GenericTheory] [IntegrationTheory] [ElemTheory]
variable (b : Radii p) (r : Radii (-(q-p))) (h : 0 ≤ q-p)

/-- Period window of size `b` with odd DFT, tapered. -/
def tapered (h : 0 ≤ q-p) : Grid (Short p q) where
  J := Tablet.of r.J
  nonempty := (r.grid h).nonempty
  node j := r.pt j * b.val
  mode j x := r.mode j (x*b.val⁻¹) * taper (x*b.val⁻¹)
  lift_node := r.lifts_pt.mul (.const _)
  lift_mode :=
    let ly : Lifts fun z : r.J × K => z.2 * b.val⁻¹ := LiftsOn.id.snd.mul (.const _)
    ((LiftsOn.id.fst.pair ly).post r.lifts_mode).mul (ly.post lifts_taper)
  fit j := {
    lift :=
      let ly : Lifts fun x : K => x*b.val⁻¹ := LiftsOn.id.mul (.const _)
      (ly.post ((r.grid h).fit j).lift).mul (ly.post lifts_taper)
    arc hx :=
      have hy := walk_mul hx b.exact.inv.price (sub_eq_add_neg q p).symm
      (((r.grid h).fit j).arc hy).mul (arc_taper h hy)
    tie e := by cases e; rfl
    supp {x} hx := by
      have lt := lt_of_not_ge fun ge => right_ne_zero_of_mul hx (taper_outside ge)
      change Price p x
      apply b.exact.price.of_abs_le
      rw [← div_eq_mul_inv, abs_div, abs_of_pos b.pos] at lt
      rw [abs_of_pos b.pos]
      exact (div_le_one b.pos).mp (by linarith)
  }
  price j x := (((r.grid h).price j _).mul (price_taper _)).mono (by norm_num)
  cardinal j i := by
    rw [mul_inv_cancel_right₀ b.pos.ne', taper_inside (r.inside i).le, mul_one]
    exact (r.grid h).cardinal j i

variable [FourierTheory]

theorem expands {f : K → KC} (lf : Lifts f)
    (hs : ∀ x, f (x*b.val) ≠ 0 → |x| ≤ 1/4)
    (band : ∀ k, fourierZ (fun x => f (x*b.val)) ((2 * K.pi) • k) ≠ 0 → |k| ≤ r.val) :
    (tapered b r h).Expands f := by
  let g x := f (x*b.val)
  have lg : Lifts g := (LiftsOn.id.mul (.const _)).post lf
  have bg : BoundSupportZ g :=
    ⟨0, fun x hx => Price.one.of_abs_le ((hs x hx).trans (by norm_num))⟩
  have sp : ∀ k, CartInt k → fourierCoeffZ (periodizeZ g) k ≠ 0 → |k| ≤ r.val := by
    intro k hk hn
    apply band k
    intro e
    apply hn
    change fourierZ g _ = _ at e
    rw [fourierCoeffZ_periodizeZ lg bg hk, e, smul_zero]
  have interp := r.interpolation (lifts_periodizeZ lg bg) (periodicZ_periodizeZ lg bg) sp
  have localize (y) : periodizeZ g y * taper y = g y := by
    by_cases hy : |y| < 3/4
    · rw [period_near (g := g) hs hy]
      by_cases hz : g y = 0
      · rw [hz, zero_mul]
      · rw [taper_inside ((hs y hz).trans (by norm_num)), mul_one]
    · rw [taper_outside (not_lt.mp hy), mul_zero]
      exact (not_not.mp (fun hz => hy ((hs y hz).trans_lt (by norm_num)))).symm
  intro x
  have gx : g (x*b.val⁻¹) = f x := congrArg f (inv_mul_cancel_right₀ b.pos.ne' _)
  rw [← gx, ← localize, interp, ← i_mul_right]
  refine tabInt_congr fun j => ?_
  rw [period_near hs ((r.inside j).trans (by norm_num)), mul_assoc]
  rfl

theorem shortKit (le : p ≤ q) : Kit (Short p q) (q-p) := by
  have h := sub_nonneg.mpr le
  refine ⟨atTop.bind (fun b => atTop.map fun r => tapered b r h), ?_, ?_, ?_⟩
  · rw [neBot_iff, Ne, ← eventually_false_iff_eq_bot]
    intro bad
    obtain ⟨_,bad'⟩ := (eventually_bind.mp bad).exists
    exact bad'.exists.choose_spec
  · exact eventually_bind.mpr (.of_forall fun _ =>
      eventually_map.mpr (.of_forall fun r =>
        show Price _ (tabCard r.J) from r.card.symm ▸ (r.paid h).price))
  intro P R _ f π lf hf
  have cheap (a x) (hx : f a x ≠ 0) : Price p (x*4) :=
    ((show Price p x from (hf a).supp hx).mul (.ofNat _)).mono (add_zero p).ge
  have proj : Projects (P × K) := π.prod (Projects.cart (A := K))
  obtain ⟨b₀, support⟩ := uniform proj lf (LiftsOn.id.snd.mul (.const 4))
    (fun z => cheap z.1 z.2)
  refine eventually_bind.mpr (eventually_atTop.2 ⟨b₀, fun b hb => eventually_map.mpr ?_⟩)
  let g a x := f a (x*b.val)
  have hs a x (hx : g a x ≠ 0) : |x| ≤ 1/4 := by
    have bound : |x*b.val*4| ≤ b.val := (support (a,x*b.val) hx).trans hb
    rw [abs_mul, abs_mul, abs_of_pos b.pos, abs_of_pos (by norm_num : (0:K) < 4)] at bound
    apply le_of_mul_le_mul_right _ b.pos
    linarith
  have supp a x (hx : g a x ≠ 0) : Price 0 x :=
    Price.one.of_abs_le ((hs _ _ hx).trans (by norm_num))
  have lg : Lifts (uncurry g) :=
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.mul (.const _))).post lf
  let t : K := 2 * K.pi
  have tp : ExactPrice 0 t := exactTau
  have lc : Lifts fun z : P × K => fourierZ (g z.1) (t*z.2) :=
    liftsOn_fourierZ ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post lg)
      ⟨0, fun _ _ => supp _⟩ ((LiftsOn.const _).mul LiftsOn.id.snd)
  have band (a k) (hn : fourierZ (g a) (t*k) ≠ 0) : Price (-(q-p)) k := by
    have hol (x) : Hol (g a) (disc (q-p) x) :=
      fun _ hy hy' => (hf a).arc (walk_mul (walk_of_disc hy hy')
        b.exact.price (sub_add_cancel q p))
    have lift : Lifts (g a) := (LiftsOn.pair (.const a) .id).post lg
    have htk := (hol_iff_fourierZ lift ⟨0,supp _⟩).mp hol _ hn
    simpa [tp.ne_zero] using tp.inv.price.mul htk
  obtain ⟨r₀, bound⟩ := uniform proj lc LiftsOn.id.snd (fun z => band z.1 z.2)
  exact eventually_atTop.mpr ⟨r₀, fun _ hr a =>
    expands b _ h (hf a).lift (hs a) fun k hn => (bound (a,k) hn).trans hr⟩

theorem scalarKits : ScalarKits :=
  ⟨shortKit, circleKit⟩

end Scalar

public theorem provide [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory] :
    Theory where
  extension h := scalarKits.extension h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Tensor.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor
