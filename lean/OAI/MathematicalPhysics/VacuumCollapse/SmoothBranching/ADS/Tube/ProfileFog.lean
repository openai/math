module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileRod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Tac

/-!
# Profiles with a smooth part

See ADS, `atube`, “Phases, profiles and changes of coordinates”.

`Fog p j v c` is a sum of rod profiles of depth j and exponent v
on the two sheets, plus a smooth term of exponent c; p is the rate
exponent for slow differentiation (like q).

We give:

* Linear and bilinear calculus.
* Tactic `fog`, a variant of `toll`, useful especially for estimates
  with a fixed gap v-c between profile and smooth parts.
* Variation to the core center along a short segment (see e.g.
  `Rod.delta_across`, gaining 0.4 by sheet separation).
* Grouping slots as `FogVector`, `FogSource`.
* Saturation tools: lemmas for `plateau`; summation; closure as slack
  in the bounds goes to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

open scoped Toll.Tactic FilterAll RealArith

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

open Filter

variable [Setup] [Pick]
variable {p p' v c v' c' a : ℝ} {j j' : ℕ} {s : Bool}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : HF E} {u : HF F}

/-! ## Linear rules -/

lemma Fog.casesSum (h : Fog p j v c f) :
    ∃ g h k : HF E, Rod p false j v g ∧ Rod p true j v h ∧ Spot slab p c k ∧
      @f = (fun [UIdx] => g+h+k) := by
  obtain ⟨g, h, hg, hh, hk⟩ := h
  exact ⟨_, _, _, hg, hh, hk, funext fun _ => (add_sub_cancel ..).symm⟩

lemma Fog.mk {k : HF E} (hf : Rod p false j v f) (hg : Rod p true j v g)
    (hk : Spot slab p c k) : Fog p j v c (f+g+k) :=
  ⟨_, _, hf, hg, hk.congr (.of_forall (add_sub_cancel_left ..).symm)⟩

lemma Fog.fine (hf : Fog p j v c f) : Ev (Fine f) := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  exact filter_all _ => ((¡h.fine).add ¡h'.fine).add ¡h''.fine

lemma Fog.congr (hf : Fog p j v c f) (e : Ev (f = g)) : Fog p j v c g :=
  let ⟨_, _, h, h', h''⟩ := hf
  ⟨_, _, h, h', h''.congr (e.mono fun he => congrArg (· - _) he)⟩

lemma Spot.fog (hf : Spot slab p c f) : Fog p j v c f := by
  simpa only [zero_add] using Fog.mk (v := v) (j := j) .zero .zero hf

lemma Rod.fog (hf : Rod p s j v f) : Fog p j v c f := by
  cases s
  · simpa only [add_zero] using Fog.mk (c := c) hf .zero .zero
  · simpa only [zero_add, add_zero] using Fog.mk (c := c) .zero hf .zero

namespace Fog

lemma zero : Fog p j v c (E := E) 0 := Spot.zero.fog

variable [Ready]

lemma mono (hf : Fog p j v c f) (hv : v' ≤ v) (hc : c' ≤ c) : Fog p j v' c' f :=
  let ⟨_, _, h, h', h''⟩ := hf
  ⟨_, _, h.mono hv, h'.mono hv, h''.mono hc⟩

lemma slow (hf : Fog p j v c f) (hp : p ≤ p') : Fog p' j v c f :=
  let ⟨_, _, h, h', h''⟩ := hf
  ⟨_, _, h.slow hp, h'.slow hp, h''.rate hp⟩

lemma raiseDepth (hf : Fog p j v c f) (hp : 0 ≤ p) (hj : j ≤ j') : Fog p j' v c f :=
  let ⟨_, _, h, h', h''⟩ := hf
  ⟨_, _, h.raiseDepth hp hj, h'.raiseDepth hp hj, h''⟩

lemma deeper (hf : Fog p j v c f) : Fog p (j+1) (v+p) c f :=
  let ⟨_, _, h, h', h''⟩ := hf
  ⟨_, _, h.deeper, h'.deeper, h''⟩

lemma shallower (hf : Fog p (j+1) v c f) (hp : p ≤ 1) : Fog p j (v-1) c f :=
  let ⟨_, _, h, h', h''⟩ := hf
  ⟨_, _, h.shallower hp, h'.shallower hp, h''⟩

lemma add (hf : Fog p j v c f) (hg : Fog p j v c g) : Fog p j v c (f+g) := by
  obtain ⟨_, _, h, h', h''⟩ := hf
  obtain ⟨_, _, k, k', k''⟩ := hg
  exact ⟨_, _, h.add k, h'.add k', (h''.add k'').congr (.of_forall (by intro; beta_reduce; abel))⟩

lemma neg (hf : Fog p j v c f) : Fog p j v c (-f) := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  simp only [neg_add]
  exact mk h.neg h'.neg h''.neg

lemma sub (hf : Fog p j v c f) (hg : Fog p j v c g) : Fog p j v c (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma map [FiniteDimensional ℝ E] {L : E → F} (hl : IsLinearMap ℝ L)
    (hf : Fog p j v c f) : Fog p j v c (fun x => L (f x)) := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  simp only [Pi.add_apply, hl.map_add]
  exact mk (h.map hl) (h'.map hl) (h''.map hl)

lemma pi {ι : Type} [Fintype ι] {f : Hy (ι → Fld E)}
    (hf : ∀ i, Fog p j v c (f i)) :
    Fog p j v c (fun x i => f i x) := by
  choose g h hg hh hk using hf
  exact ⟨_, _, Rod.pi (f := fun i => g i) hg, Rod.pi (f := fun i => h i) hh,
    Spot.pi (f := fun i => f i - (g i + h i)) hk⟩

protected lemma pd (hf : Fog p j v c f) (hp : q₀ ≤ p) (i : Fin 4) :
    Fog p (j+1) v (c-p) (pd i f) := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  refine (mk (h.pd hp i) (h'.pd hp i) (h''.pd i)).congr ?_
  filter_upwards [h.fine, h'.fine, h''.fine] with _ t t' t''
  funext x
  rw [pd_add ((t.add t').diff x) (t''.diff x), pd_add (t.diff x) (t'.diff x)]
  rfl

protected lemma parts (hf : Fog p j v c f) (hp : q₀ ≤ p) :
    Fog p (j+1) v (c-p) (parts f) :=
  pi (hf.pd hp)

lemma spot (hf : Fog p j v c f) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (hv : a ≤ v-j) (hc : a ≤ c) :
    Spot slab 1 a f := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  exact (((h.spot hp hp').add (h'.spot hp hp')).mono hv).add ((h''.mono hc).rate hp')

lemma core_tilt (hf : Fog p j v c f) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (hv : a ≤ v-j) (hc : a ≤ c) (s : Bool) {z : Hy (V 4)} (hz : RayCore z) :
    TiltAt loss (w^a) (cost p z) (f ∘ chart s) z := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  exact (((h.core_tilt hp hp' s hz).add (h'.core_tilt hp hp' s hz)).mono
    (wp_bound hv)).add (((h''.mono hc).tilt_chart hp s hz.1).mono_rate slow_cost)

lemma spot_outer (hf : Fog p j v c f) (hp : q₀ ≤ p) (hp' : p ≤ p')
    {S : Zone} (hout : ∀ t : Bool, Ev (S ⊆ slab \ tube t (w^p')))
    (hv : a ≤ v-p'*j) (hc : a ≤ c) :
    Spot S p' a f := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  have left := (h.spot_outer hp hp').shrink (hout _)
  have right := (h'.spot_outer hp hp').shrink (hout _)
  exact ((left.add right).mono hv).add (((h''.mono hc).rate hp').shrink
    ((hout true).mono fun e _ hx => (e hx).1))

end Fog

/-! ## Products -/

variable [Ready]

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : E → F → G}

lemma Rod.bi_cross (hl : IsBilinearMap ℝ L)
    (hf : Rod p s j v f) {t : Bool} (hu : Rod p t j' v' u) (hp : q₀ ≤ p) :
    Fog p (j+j') (v+v') c (fun x => L (f x) (u x)) := by
  obtain ⟨_, _, h, h', e⟩ := hf.split hl hu hp
  exact (h.fog.add h'.fog).congr (.of_forall (funext fun x => (e x).symm))

lemma Fog.bi_spot (hl : IsBilinearMap ℝ L)
    (hf : Fog p j v c f) (hu : Spot slab p v' u) (hp : q₀ ≤ p) :
    Fog p j (v+v') (c+v') (fun x => L (f x) (u x)) := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  simp only [Pi.add_apply, hl.add_left]
  exact Fog.mk (h.bi_spot hl hu hp) (h'.bi_spot hl hu hp) (h''.bi hl hu)

lemma Rod.bi_fog (hl : IsBilinearMap ℝ L)
    (hf : Rod p s j v f) (hu : Fog p j' v' c' u)
    (hp : q₀ ≤ p) (hv : a ≤ v+v') (hc : a ≤ v+c') :
    Fog p (j+j') a c (fun x => L (f x) (u x)) := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hu.casesSum
  simp only [Pi.add_apply, hl.add_right]
  exact (((hf.bi_cross hl h hp).add (hf.bi_cross hl h' hp)).mono hv le_rfl).add
    (((hf.bi_spot hl h'' hp).mono hc).raiseDepth (q₀_pos.le.trans hp)
      (Nat.le_add_right ..)).fog

lemma Fog.bi (hl : IsBilinearMap ℝ L)
    (hf : Fog p j v c f) (hu : Fog p j' v' c' u)
    (hp : q₀ ≤ p) (h₁ : a ≤ v+v') (h₂ : a ≤ v+c') (h₃ : a ≤ c+v') :
    Fog p (j+j') a (c+c') (fun x => L (f x) (u x)) := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  simp only [Pi.add_apply, hl.add_left]
  have last := (hu.bi_spot (reverse_bi hl) h'' hp).raiseDepth
    (q₀_pos.le.trans hp) (Nat.le_add_left j' j)
  rw [add_comm v' c, add_comm c' c] at last
  exact ((h.bi_fog hl hu hp h₁ h₂).add (h'.bi_fog hl hu hp h₁ h₂)).add
    (last.mono h₃ le_rfl)

lemma Speck.bi_fog (hl : IsBilinearMap ℝ L)
    (hf : Speck p s v f) (hu : Fog p j v' c' u)
    (hp : q₀ ≤ p) (hp' : p ≤ 1) (hv : a ≤ v'-j) (hc : a ≤ c') :
    Speck p s (v+a) (fun x => L (f x) (u x)) :=
  hf.bi_core hl hp hp' (hu.spot hp hp' hv hc)
    fun _ => hu.core_tilt hp hp' hv hc s

end

/-! ## Toll tactics

For use directly with `toll` we provide a rearranged syntax
`Vapor p j d c`, profile exponent c+d, smooth exponent c.
Often there is a small fixed gap d≥0, as the profile vs. smooth
parts have somewhat different costs. Under products we can add
depths, add smooth exponents, and **preserve** this same gap!
-/

def Vapor (p : ℝ) (j : ℕ) (d c : ℝ) (f : HF E) : Prop := Fog p j (c+d) c f

open Toll

variable {d : ℝ}

def vapors (p : ℝ) (j : ℕ) (d : ℝ) : Basket Site where
  test c f := Fog p j (c+d) c (fun x => f (inferInstance, x))
  mono h hf := hf.mono (add_le_add_left h _) h
  zero _ := Fog.zero
  add hf hg := hf.add hg
  map h hf := hf.map h

@[toll_rule]
lemma vaporSyntax [FiniteDimensional ℝ E] :
    SyntaxFor (Vapor (E := E) p j d) (vapors p j d) (fiber E) (fun f pt => @f pt.1 pt.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma vaporOfSleek (hp : p ≤ p') : Weaker (sleek slab p) (vapors p' j d) :=
  fun hf => (Spot.rate hf hp).fog

@[toll_rule]
lemma vaporRate (hp : p ≤ p') : Weaker (vapors p j d) (vapors p' j d) :=
  fun hf => Fog.slow hf hp

@[toll_rule]
lemma vaporOfRod (hp : p ≤ p') : Weaker (rods p s j) (vapors p' j d) (some (-d)) := by
  intro E f c hf
  change Fog p' j (c + -d + d) _ _
  rw [neg_add_cancel_right]
  exact (Rod.slow hf hp).fog

-- Weakening across a step of depth

@[toll_rule]
lemma vaporStep (hp : 0 ≤ p) : Weaker (vapors p j d) (vapors p (j+1) d) :=
  fun hf => Fog.raiseDepth hf hp (Nat.le_add_right ..)

@[toll_rule]
lemma vaporStepRod : Weaker (rods p s j) (vapors p (j+1) d) (some (p-d)) := by
  intro E f c hf
  change Fog p _ (c+(p-d)+d) _ _
  rw [add_assoc, sub_add_cancel]
  exact (Rod.deeper hf).fog

@[toll_rule]
lemma vaporOfSpeck [DepthFee j] (hp : 0 ≤ p) :
    Weaker (specks p s) (vapors p j d) (DepthFee.fee j fun a => some (a-d)) := by
  rw [DepthFee.spec]
  intro E f c hf
  change Fog p _ (c+(↑j-d)+d) _ _
  rw [add_assoc, sub_add_cancel]
  exact (Speck.rod hf hp j).fog

@[toll_rule]
lemma vaporTimes (hp : q₀ ≤ p) (hd : 0 ≤ d) :
    Times (vapors p j d) (vapors p j' d) (vapors p (j+j') d) := by
  intro _ _ _ _ _ _ a b h hf hg
  change Fog p _ (a+b+d) (a+b) _
  exact Fog.bi h hf hg hp (by rarith [hd]) (by rarith) (by rarith)

@[toll_rule]
lemma vaporSleekTimes (hp : q₀ ≤ p) (hp' : p' ≤ p) :
    Times (vapors p j d) (sleek slab p') (vapors p j d) := by
  intro _ _ _ _ _ _ a b h hf hg
  change Fog p _ (a+b+d) _ _
  rw [add_right_comm]
  exact Fog.bi_spot h hf (Spot.rate hg hp') hp

@[toll_rule]
lemma vaporRodTimes (hp : q₀ ≤ p) (hd : 0 ≤ d) :
    Times (rods p s j) (vapors p j' d) (vapors p (j+j') d) (some (-d)) := by
  intro _ _ _ _ _ _ a b h hf hg
  change Fog p _ (a+b + -d + d) _ _
  rw [neg_add_cancel_right]
  exact Rod.bi_fog h hf hg hp (by rarith [hd]) le_rfl

@[toll_rule 100]
lemma vaporSpeckTimes [DepthFee j] (hp : q₀ ≤ p) (hp' : p ≤ 1) (hd : 0 ≤ d) :
    Times (specks p s) (vapors p j d) (specks p s) (DepthFee.fee j fun z => some (-z)) := by
  rw [DepthFee.spec]
  intro _ _ _ _ _ _ a b h hf hg
  change Speck p s (a+b + -↑j) _
  rw [add_assoc]
  exact Speck.bi_fog h hf hg hp hp' (by rarith [hd]) (by rarith [Nat.cast_nonneg (α := ℝ) j])

@[toll_rule]
lemma vaporSpeckDepth [DepthFee j] (hp : q₀ ≤ p) (hp' : p ≤ 1) (hd : d ≤ 1) :
    Times (specks p s) (vapors p (j+1) d) (specks p s) (DepthFee.fee j fun z =>
      some (d-(z+1))) := by
  rw [DepthFee.spec]
  intro _ _ _ _ _ _ a b h hf hg
  change Speck p s (a+b + (d-(↑j+1))) _
  rw [add_assoc]
  exact Speck.bi_fog h hf hg hp hp'
    (by rw [Nat.cast_add, Nat.cast_one]; rarith)
    (by rarith [hd, Nat.cast_nonneg (α := ℝ) j])

lemma Fog.vaporSmooth (d : ℝ) (h : Fog p j v c f) (hd : c+d ≤ v) :
    Vapor p j d c f := h.mono hd le_rfl

lemma Fog.vaporProf (d : ℝ) (h : Fog p j v c f) (hd : v-d ≤ c) :
    Vapor p j d (v-d) f := h.mono (by rarith) hd

omit [Ready] in
lemma ofVapor (h : Vapor p j (v-c) c f) : Fog p j v c f := by
  simpa only [Vapor, add_sub_cancel] using h

end
end

public meta section

namespace Toll.Tactic

open Lean Meta Elab Toll.Tactic Lean.Elab.Tactic Lean.Meta.Tactic Lean.Tactic

/-- If the hint is of the form `Fog p j v c f`, express it as a
corresponding Vapor estimate with gap d (price limited by either
`c` or `v-d`). -/
def vaporize (d : Expr) (numbers : Array Expr) (h : Expr) : MetaM Expr := do
  let t ← instantiateMVars (← inferType h)
  if !t.headBeta.consumeMData.isAppOf ``Fog then return h
  let go (n : Name) := do
    let f ← mkAppM n #[d, h]
    let p ← arithmetic (← inferType f).bindingDomain! numbers
    instantiateMVars (mkApp f p)
  if let some e ← observing? (go ``Fog.vaporSmooth) then return e
  try go ``Fog.vaporProf
  catch e => throwError "Cannot choose Fog price for {t} with gap {d}:{indentD e.toMessageData}"

/-- Variant of `toll` accepting the syntax `Fog p j v c f` as well.
If this is the goal, it fixes a common gap d=v-c, else uses d=0 or
a specified `(gap := ...)`. All Fog hints are converted to Vapor with
this gap, with price the best fitting (we must compare by arithmetic).
Then proceeds as `toll`; include arithmetic hints, e.g.,
`0 ≤ q₀ ∧ q₀ ≤ p ∧ p ≤ 1`.

Typically useful when all Fog estimates use the same gap d≥0.
Depths follow product rules; has some casts for increasing depth by one,
but not decreasing (use `Fog.shallower` manually). Can combine with
specks, rods and spots by products, or cast from those (not back: use
`Fog.spot` etc.). No direct product rule for rods across sheets (use
`Rod.bi_cross` manually).
-/
scoped syntax &"fog" (" (" &"gap" " := " term ")")? " [" term,* "]" : tactic

elab_rules : tactic
| `(tactic| fog $[(gap := $d)]? [$hs,*]) =>
  closeMainGoalUsing `fog fun goal _ => do
    let hints ← hs.getElems.mapM fun h => elabTerm h none
    let hints ← hints.mapM instantiateMVars
    let numbers ← hints.filterM fun h => do
      return isArithmetic (← instantiateMVars (← inferType h))
    let goal ← instantiateMVars goal
    if goal.hasMVar || hints.any Expr.hasMVar then
      throwError "Resolve metavariables before calling fog"
    let go (t d : Expr) := do
      prove t (← hints.mapM (fun h => vaporize d numbers h))
    if goal.headBeta.consumeMData.isAppOf ``Fog then
      if d.isSome then throwError "Gap set by Fog goal"
      let m ← mkFreshExprSyntheticOpaqueMVar goal
      let [g] ← m.mvarId!.apply (mkConst ``ofVapor) | throwError "Failed applying ofVapor"
      let t ← instantiateMVars (← g.getType)
      let_expr Vapor _ _ _ _ _ _ _ gap _ _ := t | throwError "Expected Vapor goal"
      g.assign (← go t gap)
      instantiateMVars m
    else
      let d ← elabTermEnsuringType (d.getD (← `(term| 0))) (mkConst ``Real)
      go goal (← instantiateMVars d)

end Toll.Tactic

end

@[expose] public section
noncomputable section

open scoped Ultra.Plateau.Tac

open Ultra CEFE Filter
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

section
open scoped DecArith Ultra.Grow

/-! ## Core variations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma transverse_middle (z : V 4) : transverse (middleRay z) = 0 :=
  rfl

lemma middle_distance (z : V 4) : ‖z - middleRay z‖ = ‖transverse z‖ := by
  have : z - middleRay z = tx 0 (tx 0 (transverse z)) := by
    funext i; fin_cases i
    · exact sub_self _
    · exact sub_self _
    · exact sub_zero _
    · exact sub_zero _
  simp [this, norm_tx]

lemma middle_segment {y z : V 4} (hy : y ∈ segment ℝ (middleRay z) z) :
    y 0 = z 0 ∧ ‖transverse y‖ ≤ ‖transverse z‖ := by
  obtain ⟨a, c, ha, hc, e, rfl⟩ := hy
  refine ⟨?_, ?_⟩
  · change a * z 0 + c * z 0 = z 0
    rw [← add_mul, e, one_mul]
  · change ‖transverseL (a • middleRay z + c • z)‖ ≤ _
    rw [map_add, map_smul, map_smul]
    change ‖a • transverse (middleRay z) + c • transverse z‖ ≤ _
    rw [transverse_middle, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rarith [ha, e])

variable [Setup]
variable {x y z : Hy (V 4)} {p a c v : ℝ} {f : HF E}

lemma RayCore.midsegment (hz : RayCore z) (hy : Ev (y ∈ segment ℝ (middleRay z) z)) :
    RayCore y := by
  constructor
  · filter_upwards [hy, hz.1] with _ hy hz
    exact ⟨show y 0 ∈ Set.Icc firstTime topTime by rw [(middle_segment hy).1]; exact hz.1,
      (middle_segment hy).2.trans_lt hz.2⟩
  · exact .trans (.of_le (.of_forall (norm_nonneg _)) (hy.mono fun hi =>
      (middle_segment hi).2)) hz.2

lemma RayCore.middle (hz : RayCore z) : RayCore (middleRay z) :=
  hz.midsegment (.of_forall (left_mem_segment ..))

lemma RayCore.distance (hz : RayCore z) : Size 1 (z-middleRay z) := by
  simpa only [Size, middle_distance] using hz.2

/-- Isotropic tilt estimate all along a segment ⇒ difference estimate. -/
lemma tilt_mvt (hp : 0 ≤ p) (hxy : Size a (y-x))
    (hf : ∀ z : Hy (V 4), Ev (z ∈ segment ℝ x y) →
      TiltAt loss (w^v) (fun _ => w ^ (-p)) f z) :
    Size (v-p+a) (f y - f x) := by
  refine size_iff_test.mpr fun d hd => ?_
  let r := (v-p+a-d)/2
  have he : Ev (∀ z ∈ segment ℝ x y,
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ w ^ (v-p-r)) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have hl : 1 ≲[loss] w ^ (-p) := by simpa using wp_bound (neg_nonpos.mpr hp)
    have h : Size (v-p) (fderiv ℝ f z) := by
      simp only [Size, sub_eq_add_neg, wp_add]
      simpa using ((hf z hz).jet (fun _ => .rfl) hl 1 |>.fderiv (k := 0)).val
    exact (((hf z hz).cd 1).mono fun hi => hi.differentiableAt (by simp)).and
      (h.test (by unfold r; rarith [hd]))
  filter_upwards [he, hxy.test (show a-r < a by unfold r; rarith [hd])] with _ he hxy
  rw [show d = v-p-r+(a-r) by unfold r; rarith, wp_add]
  exact ((convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (he z hz).1) (fun z hz => (he z hz).2) (left_mem_segment ..)
    (right_mem_segment ..)).trans (mul_le_mul_of_nonneg_left hxy (wppos _).le)

variable [Pick] [Ready] {s t : Bool}

lemma Spot.delta (hf : Spot slab p v f) (hp : q₀ ≤ p) (s : Bool) (hz : RayCore z) :
    Size (v-p+1) (f (chart s z) - f (chart s (middleRay z))) :=
  tilt_mvt (f := f ∘ chart s) (q₀_pos.le.trans hp) hz.distance
    fun _ hy => hf.tilt_chart hp s (hz.midsegment hy).1

lemma Fog.delta {j : ℕ} (hf : Fog p j v c f) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (hv : a ≤ v-j) (hc : a ≤ c-p+1)
    (s : Bool) (hz : RayCore z) :
    Size a (f (chart s z) - f (chart s (middleRay z))) := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  have t := ((h.spot hp hp').add (h'.spot hp hp')).delta (hp.trans hp') s hz
  simp only [sub_add_cancel] at t
  simp only [Pi.add_apply]
  conv => arg 2; ext; rw [add_sub_add_comm]
  exact (t.mono hv).add ((h''.delta hp s hz).mono hc)

/-! ### Across sheets in the separated era -/

lemma RayPt.separated_far (h : RayPt s x z) (h' : RayPt t x y) (hst : s ≠ t)
    (ht : Ev (separated ≤ z 0)) (hc : Size 1 (transverse z)) :
    w ^ (0.6:ℝ) ≲[loss] ‖transverse y‖ := by
  have d : Ev (w ^ (0.6:ℝ) ≤ ‖transverse z‖ + ‖transverse y‖) :=
    filter_all _ => (¡loaded).separate s t z (¡h.slabZ).1 ¡ht (¡h.slabZ).2 y
      (¡h'.slabZ).2 (¡(h.overlap h')).2.2 hst
  have c : ‖transverse z‖ ≺[loss] w ^ (0.6:ℝ) :=
    gain_iff_strict.mp ⟨_, by darith, hc⟩
  ugrow [wpEv, c, d]

lemma RayPt.separated_rate (h : RayPt s x z) (h' : RayPt t x y) (hst : s ≠ t)
    (hp : p ≤ 0.6)
    (ht : Ev (separated ≤ z 0)) (hc : Size 1 (transverse z)) :
    rate p y ≲[loss] w ^ (-0.6:ℝ) := by
  refine .max (wp_bound (neg_le_neg hp)) ?_
  ugrow [h.separated_far h' hst ht hc, wpEv]

lemma Rod.tilt_across {j : ℕ} (hf : Rod p t j v f) (hp : q₀ ≤ p) (hp' : p ≤ 0.6)
    (hst : s ≠ t) (hz : RayCore z) (ht : Ev (separated ≤ z 0)) :
    TiltAt loss (w^(v-0.6*j)) (fun _ => w ^ (-0.6:ℝ)) (f ∘ chart s) z := by
  have h := RayPt.of_chart s hz.1
  exact tilt_comp_chart s hz.1 (wp_bound (neg_le_neg (hp.trans hp')))
    (hf.tilt_iso hp hp' h.slabX fun _ h' => h.separated_rate h' hst hp' ht hz.2)

lemma Rod.delta_across (hf : Rod p t 0 v f) (hp : q₀ ≤ p) (hp' : p ≤ 0.6)
    (hst : s ≠ t) (hz : RayCore z) (ht : Ev (separated ≤ z 0)) :
    Size (v+0.4) (f (chart s z) - f (chart s (middleRay z))) := by
  rw [show v+0.4 = v-0.6+1 by darith]
  refine tilt_mvt (f := f ∘ chart s) (by darith) hz.distance fun y hy => ?_
  have ht' : Ev (separated ≤ y 0) :=
    filter_all _ => (middle_segment ¡hy).1.symm ▸ ¡ht
  simpa using hf.tilt_across hp hp' hst (hz.midsegment hy) ht'

/-! ## Grouping the depth bounds -/

variable {v' c' : ℝ}

lemma Fog.scale [FiniteDimensional ℝ E] {j : ℕ} {b : Hy ℝ}
    (hf : Fog p j v c f) (hp : q₀ ≤ p) (hb : Size a b) :
    Fog p j (v+a) (c+a) (b • f) :=
  hf.bi_spot (L := fun x : E => fun y : ℝ => y • x)
    (reverse_bi (L := fun b : ℝ => fun x : E => b • x) biSMul) (Spot.const hb) hp

lemma Fog.pair [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {j : ℕ} {g : HF F} (hf : Fog p j v c f) (hg : Fog p j v c g) :
    Fog p j v c (fun x => (f x, g x)) := by
  fog [hf, hg]

namespace FogVector

variable {u y : HF Split}

lemma all (h : FogVector p v c u) (hp : 0 ≤ p) : Fog p 1 v c u :=
  (h.iFog.raiseDepth hp (by decide)).pair
    ((h.uFog.raiseDepth hp (by decide)).pair (h.bFog.pair h.aFog))

lemma mono (h : FogVector p v c u) (hv : v' ≤ v) (hc : c' ≤ c) : FogVector p v' c' u :=
  ⟨h.iFog.mono hv hc, h.uFog.mono hv hc,
   h.bFog.mono hv hc, h.aFog.mono hv hc⟩

omit [Ready] in
lemma zero : FogVector p v c 0 := ⟨.zero, .zero, .zero, .zero⟩

lemma add (h : FogVector p v c u) (g : FogVector p v c y) :
    FogVector p v c (u+y) :=
  ⟨h.iFog.add g.iFog, h.uFog.add g.uFog,
   h.bFog.add g.bFog, h.aFog.add g.aFog⟩

lemma neg (h : FogVector p v c u) : FogVector p v c (-u) :=
  ⟨h.iFog.neg, h.uFog.neg, h.bFog.neg, h.aFog.neg⟩

lemma scale (h : FogVector p v c u) (hp : q₀ ≤ p) {b : Hy ℝ} (hb : Size a b) :
    FogVector p (v+a) (c+a) (b • u) :=
  ⟨h.iFog.scale hp hb, h.uFog.scale hp hb,
   h.bFog.scale hp hb, h.aFog.scale hp hb⟩

end FogVector

namespace FogSource

variable {u y : HF Res}

lemma all (h : FogSource p v c u) (hp : 0 ≤ p) : Fog p 2 v c u :=
  (h.eFog.raiseDepth hp (by decide)).pair
    ((h.fFog.raiseDepth hp (by decide)).pair (h.gFog.pair h.hFog))

lemma mono (h : FogSource p v c u) (hv : v' ≤ v) (hc : c' ≤ c) : FogSource p v' c' u :=
  ⟨h.eFog.mono hv hc, h.fFog.mono hv hc,
   h.gFog.mono hv hc, h.hFog.mono hv hc⟩

omit [Ready] in
lemma zero : FogSource p v c 0 := ⟨.zero, .zero, .zero, .zero⟩

lemma add (h : FogSource p v c u) (g : FogSource p v c y) :
    FogSource p v c (u+y) :=
  ⟨h.eFog.add g.eFog, h.fFog.add g.fFog,
   h.gFog.add g.gFog, h.hFog.add g.hFog⟩

lemma neg (h : FogSource p v c u) : FogSource p v c (-u) :=
  ⟨h.eFog.neg, h.fFog.neg, h.gFog.neg, h.hFog.neg⟩

lemma scale (h : FogSource p v c u) (hp : q₀ ≤ p) {b : Hy ℝ} (hb : Size a b) :
    FogSource p (v+a) (c+a) (b • u) :=
  ⟨h.eFog.scale hp hb, h.fFog.scale hp hb,
   h.gFog.scale hp hb, h.hFog.scale hp hb⟩

end FogSource

end

/-! ## Saturation

Here are `plateau` rules to certify that various profile bounds
are countable intersections of internal predicates. Thus while,
for example, a Fog decomposition asks for separate bounds involving
`loss` at *all* derivative orders, we can diagonalize in such
decompositions as well.
-/

variable [Setup]

lemma loss_iff_rat {x y : Hy ℝ} : x ≲[loss] y ↔
    ∀ r : ℚ, (0:ℝ) < r → Ev (|x| ≤ w⁻¹ ^ (r:ℝ) * |y|) := by
  rw [loss, inv_huge.bound_subpow_iff]
  constructor
  · exact fun h r hr => h _ (.const _) (.of_forall hr)
  · intro h ε he hp
    obtain ⟨e, he⟩ := std_zero_iff.mp he
    have he0 : 0 < e := ev_const.mp (filter_all _ => ¡he ▸ ¡hp)
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn he0
    filter_upwards [he, h r hr] with _ he h
    rw [he, wp_inv]
    rw [wp_inv] at h
    exact h.trans (mul_le_mul_of_nonneg_right (wple (neg_le_neg hr'.le)) (abs_nonneg _))

variable {D : Type*} {p v c : ℝ}

lemma plateau_loss (x y : Hy (D → ℝ)) :
    Plateau (fun d : Hy D => x d ≲[loss] y d) := by
  simp only [loss_iff_rat]
  plateau

variable {E : Type} [NormedAddCommGroup E]

lemma plateau_size (x : Hy (D → E)) : Plateau (fun d : Hy D => Size v (x d)) := by
  plateau [plateau_loss]

lemma tiny_nat {x : Hy E} : Tiny x ↔ ∀ n : ℕ, Size (n : ℝ) x :=
  ⟨fun h _ => h _, fun h a =>
    let ⟨_, hn⟩ := exists_nat_ge a
    (h _).mono hn⟩

lemma plateau_tiny (x : Hy (D → E)) : Plateau (fun d : Hy D => Tiny (x d)) := by
  simp only [tiny_nat]
  plateau [plateau_size]

variable [NormedSpace ℝ E] {s : Bool} {j : ℕ}

lemma plateau_spot (S : Hy (D → Set (V 4))) (f : Hy (D → Fld E)) :
    Plateau (fun d : Hy D => Spot (S d) p v (f d)) := by
  plateau [plateau_size]

lemma plateau_rod (k : Hy (D → Par)) (f : Hy (D → Fld E)) :
    Plateau (fun d : Hy D => letI := Pick.mk (k d); Rod p s j v (f d)) := by
  plateau [plateau_loss]

lemma plateau_speck (k : Hy (D → Par)) (f : Hy (D → Fld E)) :
    Plateau (fun d : Hy D => letI := Pick.mk (k d); Speck p s v (f d)) := by
  plateau [plateau_rod, plateau_size, plateau_tiny]

lemma plateau_fog (k : Hy (D → Par)) (f : Hy (D → Fld E)) :
    Plateau (fun d : Hy D => letI := Pick.mk (k d); Fog p j v c (f d)) := by
  plateau [plateau_rod, plateau_spot]

lemma plateau_fogVector (k : Hy (D → Par)) (f : Hy (D → Fld Split)) :
    Plateau (fun d : Hy D => letI := Pick.mk (k d); FogVector p v c (f d)) := by
  plateau [plateau_fog]

lemma plateau_fogSource (k : Hy (D → Par)) (f : Hy (D → Fld Res)) :
    Plateau (fun d : Hy D => letI := Pick.mk (k d); FogSource p v c (f d)) := by
  plateau [plateau_fog]

/-! ### Simultaneous decompositions -/

variable [Pick]

lemma fog_select (f : Hy (D → Fld E)) :
    ∃ g h : Hy (D → Fld E), ∀ d : Hy D, Fog p j v c (f d) →
      Rod p false j v (g d) ∧ Rod p true j v (h d) ∧
      Spot slab p c (f d - (g d + h d)) := by
  obtain ⟨u, hu⟩ := Plateau.select
    (p := fun (d : Hy D) (x : Hy (Fld E × Fld E)) =>
      Rod p false j v x.1 ∧ Rod p true j v x.2 ∧ Spot slab p c (f d - (x.1 + x.2)))
    (by plateau [plateau_rod, plateau_spot])
  exact ⟨fun d => (u d).1, fun d => (u d).2, fun d ⟨g, h, hgh⟩ => hu d ⟨(g, h), hgh⟩⟩

lemma Fog.hsum [Ready] {ι : Type} {t : Hy (Finset ι)} {f : Hy (ι → Fld E)}
    (ht : Size 0 (Nat.cast (R := ℝ) t.card))
    (hf : ∀ i : Hy ι, Ev (i ∈ t) → Fog p j v c (f i)) :
    Fog p j v c (∑ i ∈ t, f i) := by
  obtain ⟨g, h, hgh⟩ := fog_select (p := p) (j := j) (v := v) (c := c) f
  refine ⟨∑ i ∈ t, g i, ∑ i ∈ t, h i,
    Rod.hsum ht fun i hi => (hgh i (hf i hi)).1,
    Rod.hsum ht fun i hi => (hgh i (hf i hi)).2.1, ?_⟩
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Spot.hsum ht fun i hi => (hgh i (hf i hi)).2.2

/-! ## Limit closure

Decreasing p to q (or also asking for bounds with vanishing slack),
we get exact estimates with that rate. For Fog we must diagonalize
decompositions.
-/

section
omit [Pick]

lemma Spot.close {S : Zone} {f : HF E}
    (h : ∀ d > 0, Spot S (p+d) (v-d) f) : Spot S p v f := by
  refine ⟨(h 1 zero_lt_one).fine, fun l x hx => size_of_lt fun a ha => ?_⟩
  let d := (v - p*l.length - a)/(1+l.length)
  have hl : (0:ℝ) < 1 + (l.length:ℝ) := by positivity
  have hd : 0 < d := div_pos (sub_pos.mpr ha) hl
  have he : d * (1 + l.length) = v-p*l.length-a := div_mul_cancel₀ _ hl.ne'
  exact ((h d hd).est l x hx).mono (by rarith [he])

variable {z : Hy (V 4)} {d : ℝ}

lemma rate_shift (hd : 0 ≤ d) :
    rate (p+d) z ≲[loss] rate p z * w ^ (-d) :=
  .max (by simp only [neg_add, wp_add]; exact .mul slow_rate .rfl)
    (by
      have e := wp_bound (neg_nonpos.mpr hd)
      simp only [Real.rpow_zero] at e
      simpa only [mul_one] using! inv_girth_rate (z := z) (p := p) |>.mul e)

lemma cost_shift (hd : 0 ≤ d) (i : Fin 4) :
    cost (p+d) z i ≲[loss] cost p z i * w ^ (-d) := by
  by_cases hi : i < 2
  · simp only [cost, ite_eq_left hi, neg_add, wp_add]
    exact .rfl
  · simpa only [cost, ite_eq_right hi] using rate_shift hd

lemma cost_shift_list (hd : 0 ≤ d) (l : Word) :
    (l.map (cost (p+d) z)).prod ≲[loss]
      (l.map (cost p z)).prod * (w ^ (-d)) ^ l.length := by
  induction l with
  | nil => simp; exact .rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact ((cost_shift hd i).mul ih).trans (.of_ev_eq (.of_forall (mul_mul_mul_comm ..)))

end

variable {f : HF E}

lemma Rod.close (h : ∀ d > 0, Rod (p+d) s j (v-d) f) :
    Rod p s j v f := by
  refine ⟨(h _ zero_lt_one).fine, (h _ zero_lt_one).supp, fun l z hz =>
    loss_limit fun a ha => ?_⟩
  let d := -a/(1+j+l.length)
  have hl : (0:ℝ) < 1+j+l.length := by positivity
  have hd : 0 < d := div_pos (neg_pos.mpr ha) hl
  have he : d * (1+j+l.length) = -a := div_mul_cancel₀ _ hl.ne'
  have ha' : a = -d + -d*j + -d*l.length := by rarith [he]
  refine ((h d hd).est l z hz).trans (((Budget.Bound.rfl.mul
    ((rate_shift hd.le).pow j)).mul (cost_shift_list hd.le l)).trans (.of_ev_eq ?_))
  rw [ha']
  refine .of_forall ?_
  intro _
  simp only [sub_eq_add_neg, wp_add, wp_j, mul_pow]
  rarith

lemma Speck.close (h : ∀ d > 0, Speck (p+d) s (v-d) f) :
    Speck p s v f :=
  ⟨Rod.close fun d hd => (h d hd).toRod, (h _ zero_lt_one).rapid⟩

omit [Setup] [Pick] in
private lemma diag_small {P : ℝ → Hy D → Prop} (hp : ∀ d, Plateau (P d))
    (hm : ∀ {d e}, d ≤ e → ∀ x : Hy D, P d x → P e x)
    (he : ∀ d > 0, ∃ x : Hy D, P d x) :
    ∃ x : Hy D, ∀ d > 0, P d x := by
  let u (n : ℕ) := 1 / ((n:ℝ)+1)
  have h (n : ℕ) : ∃ x : Hy D, ∀ m ≤ n, P (u m) x := by
    obtain ⟨x, hx⟩ := he (u n) (by unfold u; positivity)
    exact ⟨x, fun m hmn => hm (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hmn) _)) x hx⟩
  obtain ⟨x, hx⟩ := Plateau.diag (fun n => hp (u n)) h
  refine ⟨x, fun d hd => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  exact hm hn.le x (hx n)

lemma Fog.close [Ready] (h : ∀ d > 0, Fog (p+d) j (v-d) (c-d) f) :
    Fog p j v c f := by
  let P (d : ℝ) (x : Hy (Fld E × Fld E)) :=
    Rod (p+d) false j (v-d) x.1 ∧ Rod (p+d) true j (v-d) x.2 ∧
    Spot slab (p+d) (c-d) (f - (x.1+x.2))
  have hp (d) : Plateau (P d) := by
    unfold P
    plateau [plateau_rod, plateau_spot]
  have hm {d e} (he : d ≤ e) (x : Hy (Fld E × Fld E)) : P d x → P e x := by
    rintro ⟨h₁, h₂, h₃⟩
    have hl : p+d ≤ p+e := by rarith [he]
    exact ⟨(h₁.slow hl).mono (by rarith [he]), (h₂.slow hl).mono (by rarith [he]),
      (h₃.rate hl).mono (by rarith [he])⟩
  obtain ⟨x, hx⟩ := diag_small hp hm (fun d hd =>
    let ⟨f, g, h⟩ := h d hd
    ⟨(f, g), h⟩)
  exact ⟨x.1, x.2,
    Rod.close fun d hd => (hx d hd).1,
    Rod.close fun d hd => (hx d hd).2.1,
    Spot.close fun d hd => (hx d hd).2.2⟩

open Topology

lemma Fog.close_rate [Ready] (h : ∃ᶠ e in 𝓝[>] p, Fog e j v c f) :
    Fog p j v c f := by
  refine Fog.close fun d hd => ?_
  obtain ⟨e, he, hl⟩ := (h.and_eventually
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_add_of_pos_right p hd)))).exists
  exact (he.slow (le_of_lt hl)).mono (by rarith [hd]) (by rarith [hd])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
