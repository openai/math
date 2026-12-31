module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor.Case
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# The sampling/extension API
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Tensor

open ZoomCalc Place Function Filter

/-!
## Tensor extension theorems

Core specification: sufficiently fine samplers work; the actions do not
depend on the sampler.
-/

section Theory

section
variable [Zoom] {d : Dim} {k : Kind} {P P' : Type} [Reps P P']

structure Adequate {l : Layout d k P} (fee : ℝ) (u : Filter (Sampler l)) : Prop where
  neBot : u.NeBot
  card : ∀ᶠ s in u, Price (-fee) (tabCard s.J)
  fitW {p e w} : Fit (l.W e) p w → ∀ᶠ s in u, SampW s p e w
  fitK {p i g} : Fit (l.M i) p g → ∀ᶠ s in u, SampK s p i g
  comfyW {e w} : Comfy l.tests (l.W e) w → ∀ᶠ s in u, ∀ p, SampW s p e (w p)
  comfyK {i g} : Comfy l.tests (l.M i) g → ∀ᶠ s in u, ∀ p, SampK s p i (g p)

structure Extension (l : Layout d k P) (fee : ℝ) : Prop where
  samplers : ∃ u : Filter (Sampler l), Adequate fee u
  formulaW {p e a w} : SoundW l p e a → Fit (l.W e) p w →
    ∀ {s : Sampler l}, SampW s p e w → extW l p e a w = evalW s p e a w
  formulaK {p i a g} : SoundK l p i a → Fit (l.M i) p g →
    ∀ {s : Sampler l}, SampK s p i g → extK l p i a g = evalK s p i a g

end

class Theory : Prop where
  extension :
    ∀ [Zoom] {d : Dim} {k : Kind} {P P' : Type} [Reps P P']
      {l : Layout d k P} {fee}, Setup l fee → Extension l fee

variable [Zoom] {d : Dim} {k : Kind} {P P' : Type} [Reps P P']
variable [Theory] {l : Layout d k P} {fee : ℝ}

theorem Setup.samplers (h : Setup l fee) : ∃ u : Filter (Sampler l), Adequate fee u :=
  (Theory.extension h).samplers

theorem SoundW.formula {p e a} (h : SoundW l p e a) (hl : Setup l fee)
    {w} (hw : Fit (l.W e) p w) {s : Sampler l} (hs : SampW s p e w) :
    extW l p e a w = evalW s p e a w :=
  (Theory.extension hl).formulaW h hw hs

theorem SoundK.formula {p i a} (h : SoundK l p i a) (hl : Setup l fee)
    {g} (hg : Fit (l.M i) p g) {s : Sampler l} (hs : SampK s p i g) :
    extK l p i a g = evalK s p i a g :=
  (Theory.extension hl).formulaK h hg hs

end Theory

/-!
## Tensor input helpers

Closure of profile conditions, some working lemmas on samplers and sums.
-/

section Input

variable [Zoom] {P : Type}

section
variable {A A' : Type} [Reps A A'] {b : Box P A} {p : P} {f g : A → KC}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Comfy.fit {P' : Type} [Reps P P']
    {s : Tracks P} {f : P → A → KC} (h : Comfy s b f) (p : P) : Fit b p (f p) where
  lift := (LiftsOn.post (.pair (.const p) .id) h.lift : _)
  arc hx := h.arc (s.const _) hx
  tie hx := h.tie (s.self _) hx
  supp := h.supp

namespace Fit

theorem zero : Fit b p (0 : A → KC) where
  lift := .const _
  arc _ := .const _
  tie _ := rfl
  supp h := (h rfl).elim

theorem add (hf : Fit b p f) (hg : Fit b p g) : Fit b p (f + g) where
  lift := hf.lift.add hg.lift
  arc hx := (hf.arc hx).add (hg.arc hx)
  tie hx := congrArg₂ (· + ·) (hf.tie hx) (hg.tie hx)
  supp {x} h := by
    by_cases he : f x ≠ 0
    · exact hf.supp he
    · exact hg.supp (by simpa only [Pi.add_apply, not_ne_iff.mp he, zero_add] using h)

theorem cmul (hf : Fit b p f) (c : KC) : Fit b p (c • f) where
  lift := LiftsOn.mul (.const c) hf.lift
  arc hx := Arc.mul (.const c) (hf.arc hx)
  tie hx := congrArg (c * ·) (hf.tie hx)
  supp h := hf.supp (right_ne_zero_of_mul h)

theorem tabInt [IntegrationTheory] [GenericTheory]
    {J R : Type} [Reps J R] [Tabular J] {f : J → A → KC}
    (lift : Lifts (uncurry f)) (hf : ∀ j, Fit b p (f j)) :
    Fit b p (fun x => ∫ᶻ j, f j x ∂tabZ J) where
  lift := LiftsOn.tabInt ((LiftsOn.pair (.snd .id) (.fst .id)).post lift : _)
  arc {x} hx := arc_integralZ_finite (fun j _ => (hf j).arc hx)
    fun r _ => ((LiftsOn.pair .id (.const (x r))).post lift : _)
  tie hx := tabInt_congr fun j => (hf j).tie hx
  supp h := by
    by_contra hn
    exact h (tabInt_zero fun j => not_ne_iff.mp fun hj => hn ((hf j).supp hj))

end Fit

theorem i_mul_left {J : Type} (μ : MeasureZ J) (c : KC) (f : J → KC) :
    ∫ᶻ j, c * f j ∂μ = c * ∫ᶻ j, f j ∂μ :=
  (map_integralZ μ f (LinearMap.mulLeft K c)).symm

theorem i_mul_right {J : Type} (μ : MeasureZ J) (f : J → KC) (c : KC) :
    ∫ᶻ j, f j * c ∂μ = (∫ᶻ j, f j ∂μ) * c :=
  (map_integralZ μ f (LinearMap.mulRight K c)).symm

namespace Slot

variable {a : (A → KC) → KC}

theorem zero (h : Slot b p a) : a 0 = 0 := by
  simpa using h.mul .zero 0

theorem add [GenericTheory] (h : Slot b p a) (hf : Fit b p f) (hg : Fit b p g) :
    a (f + g) = a f + a g := by
  let q : Bool → A → KC := fun i x => if i then f x else g x
  have l : Lifts (uncurry q) :=
    LiftsOn.if_then_else (LiftsOn.id.fst.eq (.const true))
      (LiftsOn.id.snd.post hf.lift) (LiftsOn.id.snd.post hg.lift)
  have eqn := h.tab (Tablet.of Bool) (f := q) l fun
    | true => hf
    | false => hg
  change a (fun x => ∫ᶻ i, q i x ∂tabZ Bool) = ∫ᶻ i, a (q i) ∂tabZ Bool at eqn
  simp only [tabInt_bool] at eqn
  exact eqn

theorem cmul (h : Slot b p a) (c : KC) : Slot b p (fun f => c * a f) where
  mul hf x := by rw [h.mul hf, mul_left_comm]
  tab J _ l hf := by rw [h.tab J l hf, i_mul_left]

theorem mul_const (h : Slot b p a) (c : KC) : Slot b p (fun f => a f * c) where
  mul hf x := by rw [h.mul hf, mul_assoc]
  tab J _ l hf := by rw [h.tab J l hf, i_mul_right]

theorem eval (x : A) : Slot b p (fun f => f x) where
  mul _ _ := rfl
  tab _ _ _ _ := rfl

theorem congr [IntegrationTheory] [GenericTheory]
    {a' : (A → KC) → KC} (h : Slot b p a)
    (he : ∀ f, Fit b p f → a f = a' f) : Slot b p a' where
  mul hf x := by rw [← he _ hf, ← he _ (hf.cmul x), h.mul hf]
  tab J f l hf :=
    (he _ (.tabInt l hf)).symm.trans <| (h.tab J l hf).trans <|
      tabInt_congr fun j => he _ (hf j)

end Slot

end

variable {d : Dim} {k : Kind} {l : Layout d k P}

theorem Fits.update {p : P} {e : d.Edge k} {f}
    (hf : Fits l p e f) {v} {g} (hg : Fit (l.Y (d.hit e v)) p g) :
    Fits l p e (update f v g) := by
  intro w
  by_cases h : w = v
  · rwa [h, update_self]
  · rw [update_of_ne h]
    exact hf w

theorem Fit.slice {p : P} {i : d.Leg k} {g : XT × YT → KC}
    (hg : Fit (l.M i) p g) (y : YT) : Fit l.X p (fun x => g (x,y)) where
  lift := (LiftsOn.post (.pair .id (.const y)) hg.lift : _)
  arc hx := hg.arc ⟨hx, (l.Y i).tests.const y⟩
  tie hx := hg.tie ⟨hx, (l.Y i).tests.self y⟩
  supp h := (hg.supp h).1

variable {P' : Type} [Reps P P'] (s : Sampler l)

namespace Sampler

theorem fit (i : d.Leg k) (p : P) (j : s.J) : Fit (l.Y i) p (s.mode i p j) :=
  (s.comfy i j).fit p

theorem fits (e : d.Edge k) (p : P) (j : d.Part → s.J) :
    Fits l p e (s.modes e p j) :=
  fun _ => s.fit _ p _

theorem price_modes (e : d.Edge k) (p : P) (j : d.Part → s.J) :
    Price 0 (s.modes e p j) := fun _ => s.price _ p _

section
variable {A A' : Type} [Reps A A'] {p : A → P} {y : A → YT}

theorem lift_at (i : d.Leg k) {j : A → s.J}
    (hp : Lifts p) (hj : Lifts j) : Lifts fun z => s.node i (p z) (j z) :=
  ((hp.pair hj).post (s.lift_node i) : _)

theorem lift_val (i : d.Leg k) {j : A → s.J}
    (hp : Lifts p) (hj : Lifts j) (hy : Lifts y) :
    Lifts fun z => s.mode i (p z) (j z) (y z) :=
  ((hp.pair (hj.pair hy)).post (s.lift_mode i) : _)

variable (e : d.Edge k) {j : A → d.Part → s.J}

theorem lift_nodes (hp : Lifts p) (hj : Lifts j) :
    Lifts fun z => s.nodes e (p z) (j z) :=
  LiftsOn.pi fun v => s.lift_at _ hp (hj.apply v)

theorem lift_modes (v) (hp : Lifts p) (hj : Lifts j) (hy : Lifts y) :
    Lifts fun z => s.modes e (p z) (j z) v (y z) :=
  s.lift_val _ hp (hj.apply v) hy

end

section
variable {fee : ℝ}

theorem slowW (hl : Setup l fee)
    {e} {w} (hw : Comfy l.tests (l.W e) w)
    (j : d.Part → s.J) {p} (hp : l.tests.plot p) :
    l.tests.code.ok fun z => w (p z) (s.nodes e (p z) j) := by
  rcases isEmpty_or_nonempty l.tests.code.D with h | ⟨⟨z⟩⟩
  · convert l.tests.code.const 0 using 1
  convert hw.slow (s.nodes e (p z) j) hp using 1
  refine funext fun z' => congrArg _ (funext fun v => ?_)
  exact congrFun (s.node_eq _ (hl.plots _ hp z' z)) (j v)

theorem slice (hl : Setup l fee)
    {i} {g} (hg : Comfy l.tests (l.M i) g)
    (j : s.J) : Comfy l.tests l.X (fun p x => g p (x, s.node i p j)) where
  lift :=
    ((LiftsOn.id.fst.pair (LiftsOn.id.snd.pair
      (s.lift_at i LiftsOn.id.fst (.const j)))).post hg.lift : _)
  arc {p x} hp hx := by
    apply hg.arc hp
    refine ⟨hx, ?_⟩
    rw [hl.discrete] at hp
    change p = _ at hp
    rw [hp]
    exact (l.Y i).tests.const _
  tie {p p'} _ _ hp hx := hg.tie hp ⟨hx, by
    rw [hl.discrete] at hp
    rw [show p = p' from hp]
    exact (l.Y i).tests.self _⟩
  supp h := (hg.supp h).1
  slow {p} x hp := by
    rcases isEmpty_or_nonempty l.tests.code.D with h | ⟨⟨z⟩⟩
    · convert l.tests.code.const 0 using 1
    convert hg.slow (x, s.node i (p z) j) hp using 1
    funext z'
    rw [s.node_eq i (hl.plots i hp z' z)]

end
end Sampler

section Nodes

open Classical in
theorem evalW_node (p : P) (e : d.Edge k) (v : d.Part)
    (a : KernelW d) (w : (d.Part → YT) → KC) (j' : s.J) :
    evalW s p e (fun f => a f * f v (s.node (d.hit e v) p j')) w =
      ∫ᶻ j : d.Part → s.J,
        (if j v = j' then w (s.nodes e p j) * a (s.modes e p j) else 0) ∂tabZ _ := by
  refine tabInt_congr fun j => ?_
  simp only [Sampler.modes, s.cardinal]
  split <;> simp

theorem evalK_node [GenericTheory] (p : P) (i : d.Leg k)
    (a : KernelK) (g : XT × YT → KC) (j' : s.J) :
    evalK s p i (fun f u => a f u * f (s.node i p j')) g =
      a (s.mode i p j') (fun x => g (x, s.node i p j')) := by
  unfold evalK
  rw [tabInt_single j']
  · simp [s.cardinal]
  · intro j h
    simp [s.cardinal, h]

end Nodes

variable {s} {p : P}

theorem SoundW.lift_eval {e : d.Edge k} {a} {w}
    (h : SoundW l p e a) (s : Sampler l) (hw : Fit (l.W e) p w) :
    Lifts fun j => w (s.nodes e p j) * a (s.modes e p j) :=
  ((s.lift_nodes e (.const p) .id).post hw.lift).mul
    (h.lifts (Tablet.of (d.Part → s.J)) (f := fun v j => s.modes e p j v)
      (fun v => s.lift_modes e v (.const p) (.fst .id) (.snd .id))
      (s.fits e p))

theorem SoundK.lift_eval {i : d.Leg k} {a} {g}
    (h : SoundK l p i a) (s : Sampler l) (hg : Fit (l.M i) p g) :
    Lifts fun j => a (s.mode i p j) (fun x => g (x, s.node i p j)) :=
  h.lifts s.J
    (s.lift_val i (.const p) (.fst .id) (.snd .id))
    ((LiftsOn.id.snd.pair (s.lift_at i (.const p) (.fst .id))).post hg.lift : _)
    (s.fit i p)
    (fun _ => hg.slice _)

section
variable {A R : Type} [Reps A R]

theorem lifts_prod {ι : Type} (t : Finset ι) {f : ι → A → KC}
    (h : ∀ i, Lifts (f i)) : Lifts fun z => ∏ i ∈ t, f i z := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (LiftsOn.const 1 : Lifts (fun _ : A => (1 : KC)))
  | insert i t hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end

end Input

/-!
## Charging sampler sums

Additivity of the extensions. Outputs still satisfy price bounds or
comparison estimates known on separated inputs, up to the counting fee.
-/

section Fees

variable [Zoom] {d : Dim} {k : Kind} {P P' : Type} [Reps P P']
variable {l : Layout d k P} {fee q gain : ℝ} {p : P}

theorem Sampler.card_parts (s : Sampler l) (hc : Price (-fee) (tabCard s.J)) :
    Price (-(fee * d.order)) (tabCard (d.Part → s.J)) := by
  rw [tabCard_pi, Finset.prod_const, Finset.card_univ, ZMod.card]
  rw [mul_comm fee, ← mul_neg]
  exact hc.pow _

namespace SoundW

variable [Theory] {e : d.Edge k} {a : KernelW d} {w : (d.Part → YT) → KC}

theorem ext_add (h : SoundW l p e a) (hl : Setup l fee)
    {w'} (hw : Fit (l.W e) p w) (hw' : Fit (l.W e) p w') :
    extW l p e a (w + w') = extW l p e a w + extW l p e a w' := by
  obtain ⟨u, hu⟩ := hl.samplers
  have := hu.neBot
  obtain ⟨s, hw₁, hw₂, hw₃⟩ :=
    ((hu.fitW (hw.add hw')).and ((hu.fitW hw).and (hu.fitW hw'))).exists
  rw [h.formula hl (hw.add hw') hw₁, h.formula hl hw hw₂, h.formula hl hw' hw₃]
  simp only [evalW, Pi.add_apply, add_mul, integralZ_add]

variable [GenericTheory]

theorem compare_eval (h : SoundW l p e a) (hl : Setup l fee)
    (hw : Fit (l.W e) p w) (pw : Price q w)
    {s : Sampler l} (hc : Price (-fee) (tabCard s.J)) (hs : SampW s p e w)
    (b : KernelW d)
    (lift : Lifts fun j => w (s.nodes e p j) * b (s.modes e p j))
    (cmp : ∀ f, Fits l p e f → Price 0 f → Price gain (a f - b f)) :
    Price (q + gain - fee * d.order) (extW l p e a w - evalW s p e b w) := by
  rw [h.formula hl hw hs, evalW, evalW, ← integralZ_sub,
    sub_eq_add_neg (q+gain), add_comm (q+gain)]
  refine price_tabInt (s.card_parts hc) ((h.lift_eval s hw).sub lift) fun j => ?_
  rw [← mul_sub]
  exact (pw.apply _).mul (cmp _ (s.fits _ _ _) (s.price_modes _ _ _))

theorem price_diff (h : SoundW l p e a) (hl : Setup l fee)
    {b} (h' : SoundW l p e b)
    (hw : Fit (l.W e) p w) (pw : Price q w)
    (cmp : ∀ f, Fits l p e f → Price 0 f → Price gain (a f - b f)) :
    Price (q + gain - fee * d.order) (extW l p e a w - extW l p e b w) := by
  obtain ⟨u, hu⟩ := hl.samplers
  have := hu.neBot
  obtain ⟨s, hc, hs⟩ := (hu.card.and (hu.fitW hw)).exists
  rw [h'.formula hl hw hs]
  exact h.compare_eval hl hw pw hc hs b (h'.lift_eval s hw) cmp

theorem approx_point (h : SoundW l p e a) (hl : Setup l fee)
    (hw : Fit (l.W e) p w) (pw : Price q w) (z : d.Part → YT) (c : KC)
    (cmp : ∀ f, Fits l p e f → Price 0 f → Price gain (a f - c * ∏ v, f v (z v))) :
    Price (q + gain - fee * d.order) (extW l p e a w - c * w z) := by
  obtain ⟨u, hu⟩ := hl.samplers
  have := hu.neBot
  obtain ⟨s, hc, hs⟩ := (hu.card.and (hu.fitW hw)).exists
  let b : KernelW d := fun f => c * ∏ v, f v (z v)
  have val : c * w z = evalW s p e b w := by
    rw [hs z, ← i_mul_left]
    exact tabInt_congr fun _ => mul_left_comm ..
  rw [val]
  refine h.compare_eval hl hw pw hc hs b ?_ cmp
  exact ((s.lift_nodes e (.const p) .id).post hw.lift).mul <|
    LiftsOn.mul (.const c) <| lifts_prod _ fun v =>
      s.lift_modes e v (.const p) .id (.const (z v))

theorem price (h : SoundW l p e a) (hl : Setup l fee)
    (hw : Fit (l.W e) p w) (pw : Price q w)
    (cmp : ∀ f, Fits l p e f → Price 0 f → Price gain (a f)) :
    Price (q + gain - fee * d.order) (extW l p e a w) := by
  simpa using h.approx_point (gain := gain) hl hw pw 0 0 (by simpa)

end SoundW

namespace SoundK

variable [Theory] [GenericTheory] {i : d.Leg k} {a : KernelK} {g : XT × YT → KC}

theorem ext_add (h : SoundK l p i a) (hl : Setup l fee)
    {g'} (hg : Fit (l.M i) p g) (hg' : Fit (l.M i) p g') :
    extK l p i a (g + g') = extK l p i a g + extK l p i a g' := by
  obtain ⟨u, hu⟩ := hl.samplers
  have := hu.neBot
  obtain ⟨s, hg₁, hg₂, hg₃⟩ :=
    ((hu.fitK (hg.add hg')).and ((hu.fitK hg).and (hu.fitK hg'))).exists
  rw [h.formula hl (hg.add hg') hg₁, h.formula hl hg hg₂, h.formula hl hg' hg₃]
  unfold evalK
  rw [← integralZ_add]
  exact tabInt_congr fun j => (h.right (s.fit i p j)).add (hg.slice _) (hg'.slice _)

theorem compare_eval (h : SoundK l p i a) (hl : Setup l fee)
    (hg : Fit (l.M i) p g) (pg : Price q g)
    {s : Sampler l} (hc : Price (-fee) (tabCard s.J)) (hs : SampK s p i g)
    (b : KernelK)
    (lift : Lifts fun j => b (s.mode i p j) (fun x => g (x, s.node i p j)))
    (cmp : ∀ f u, Fit (l.Y i) p f → Fit l.X p u →
      Price 0 f → Price q u → Price (q + gain) (a f u - b f u)) :
    Price (q + gain - fee) (extK l p i a g - evalK s p i b g) := by
  rw [h.formula hl hg hs, evalK, evalK, ← integralZ_sub,
    sub_eq_add_neg (q+gain), add_comm (q+gain)]
  exact price_tabInt hc ((h.lift_eval s hg).sub lift) fun j =>
    cmp _ _ (s.fit _ _ _) (hg.slice _) (s.price _ _ _) (fun _ => pg.apply _)

theorem price_diff (h : SoundK l p i a) (hl : Setup l fee)
    {b} (h' : SoundK l p i b)
    (hg : Fit (l.M i) p g) (pg : Price q g)
    (cmp : ∀ f u, Fit (l.Y i) p f → Fit l.X p u →
      Price 0 f → Price q u → Price (q + gain) (a f u - b f u)) :
    Price (q + gain - fee) (extK l p i a g - extK l p i b g) := by
  obtain ⟨u, hu⟩ := hl.samplers
  have := hu.neBot
  obtain ⟨s, hc, hs⟩ := (hu.card.and (hu.fitK hg)).exists
  rw [h'.formula hl hg hs]
  exact h.compare_eval hl hg pg hc hs b (h'.lift_eval s hg) cmp

theorem price (h : SoundK l p i a) (hl : Setup l fee)
    (hg : Fit (l.M i) p g) (pg : Price q g)
    (cmp : ∀ f u, Fit (l.Y i) p f → Fit l.X p u →
      Price 0 f → Price q u → Price (q + gain) (a f u)) :
    Price (q + gain - fee) (extK l p i a g) := by
  obtain ⟨u, hu⟩ := hl.samplers
  have := hu.neBot
  obtain ⟨s, hc, hs⟩ := (hu.card.and (hu.fitK hg)).exists
  simpa [evalK] using h.compare_eval (gain := gain) hl hg pg hc hs (fun _ _ => 0)
    (.const _) (by simpa)

end SoundK

end Fees

end Tensor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic
