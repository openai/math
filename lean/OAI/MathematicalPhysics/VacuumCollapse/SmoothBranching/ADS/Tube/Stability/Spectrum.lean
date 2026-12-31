module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Ring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabBasics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus

/-!
# Linear receivers

Small piece of infrastructure for our integral algebra. We use linear
extensions so as not to prove integrability just to do algebraic
manipulations. A `Receiver` is such a linear functional working with
values in any finite-dimensional real vector space, with naturality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

open scoped Toll.Ring Toll.Tactic FilterAll RealArith

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
open scoped FastInstances FastInstances.Normed Fleet

@[expose] public section
noncomputable section

structure Receiver (ι : Type) where
  zone : Set ι
  read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (ι → E) → E
  lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsLinearMap ℝ (read (E := E))
  transport {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {L : E → F} :
    IsLinearMap ℝ L → ∀ f, L (read f) = read (fun i => L (f i))
  across {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f g : ι → E} : zone.EqOn f g → read f = read g

variable {ι : Type}

namespace Receiver

instance : CoeFun (Receiver ι) (fun _ =>
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      (ι → E) → E) := ⟨read⟩

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable (r : Receiver ι)

attribute [toll_rule] Receiver.lin

lemma zero : r (E := E) 0 = 0 := r.lin.map_zero

lemma add (f g : ι → E) : r (f+g) = r f + r g :=
  r.lin.map_add f g

lemma neg (f : ι → E) : r (-f) = -r f :=
  map_neg (r.lin.mk' _) _

lemma sub (f g : ι → E) : r (f-g) = r f - r g :=
  map_sub (r.lin.mk' _) _ _

lemma smul (a : ℝ) (f : ι → E) : r (a • f) = a • r f :=
  r.lin.map_smul a f

lemma sum {κ : Type} (s : Finset κ) (f : κ → ι → E) :
    r (∑ k ∈ s, f k) = ∑ k ∈ s, r (f k) :=
  map_sum (r.lin.mk' _) _ _

lemma apply {κ : Type} [Fintype κ] (f : ι → κ → E) (k : κ) :
    r f k = r (fun i => f i k) :=
  r.transport (L := fun x => x k) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ f

def total (s : Finset ι) : Receiver ι where
  zone := s
  read f := ∑ i ∈ s, f i
  lin := ⟨fun _ _ => Finset.sum_add_distrib, fun _ _ => by simp only [Pi.smul_apply, Finset.smul_sum]⟩
  transport h _ := map_sum (h.mk' _) _ _
  across h := Finset.sum_congr rfl fun _ hi => h hi

/-- Multiply input by scalar function. -/
def test (a : ι → ℝ) : Receiver ι where
  zone := r.zone
  read f := r (fun i => a i • f i)
  lin := by
    intro _ _ _ _
    constructor
    · intro x y
      rw [← r.add]
      exact congrArg r.read (funext fun _ => smul_add ..)
    · intro c x
      rw [← r.smul]
      exact congrArg r.read (funext fun _ => smul_comm ..)
  transport h f := by
    rw [r.transport h]
    exact congrArg r.read (funext fun _ => h.map_smul ..)
  across h := r.across (fun _ hi => by rw [h hi])

/-- Scale output. -/
def gain (a : ℝ) : Receiver ι where
  zone := r.zone
  read f := a • r f
  lin := ⟨fun _ _ => by rw [r.add, smul_add], fun c _ => by rw [r.smul, smul_comm a c]⟩
  transport h f := by rw [h.map_smul, r.transport h]
  across h := congrArg (a • ·) (r.across h)

end Receiver

/-! ## Tactic -/

namespace Gather
open Toll
variable (r : Receiver ι) (E F G : Fiber)

lemma atom (f : ι → E) : r f = r f := rfl

lemma zero : (0:E) = r (fun _ => 0) := r.zero.symm

lemma add (x y : E) (f g : ι → E) (hx : x = r f) (hy : y = r g) :
    x + y = r (fun i => f i + g i) := by rw [hx, hy, ← r.add]; rfl

lemma sub (x y : E) (f g : ι → E) (hx : x = r f) (hy : y = r g) :
    x - y = r (fun i => f i - g i) := by rw [hx, hy, ← r.sub]; rfl

lemma neg (x : E) (f : ι → E) (hx : x = r f) :
    -x = r (fun i => -f i) := by rw [hx, ← r.neg]; rfl

lemma map (L : E → F) (h : IsLinearMap ℝ L)
    (x : E) (f : ι → E) (hx : x = r f) :
    L x = r (fun i => L (f i)) := by rw [hx, r.transport h]

lemma left (B : E → F → G) (h : IsBilinearMap ℝ B)
    (x : E) (y : F) (f : ι → E) (hx : x = r f) :
    B x y = r (fun i => B (f i) y) :=
  map r E G (fun v => B v y)
    ⟨fun _ _ => h.add_left .., fun _ _ => h.smul_left ..⟩ x f hx

lemma right (B : E → F → G) (h : IsBilinearMap ℝ B)
    (x : E) (y : F) (g : ι → F) (hy : y = r g) :
    B x y = r (fun i => B x (g i)) :=
  map r F G (B x)
    ⟨fun _ _ => h.add_right .., fun _ _ => h.smul_right ..⟩ y g hy

lemma app (κ : Type) [Fintype κ] (x : κ → E) (j : κ) (f : ι → κ → E) (hx : x = r f) :
    x j = r (fun i => f i j) := by rw [hx, r.apply]

lemma done (x y : E) (f g : ι → E) (hx : x = r f) (hy : y = r g)
    (h : ∀ i ∈ r.zone, f i = g i) : x = y := by rw [hx, hy]; exact r.across h

end Gather
end
end

namespace Gather

public meta section
open Lean Meta
open Toll.Tactic

structure Frame where
  m : Method
  ι : Expr
  r : Expr

structure Routed where
  fiber : Expr
  f : Expr
  pf : Expr
  deriving Inhabited

def Frame.call (c : Frame) (n : Name) (args : Array Expr) : Expr :=
  Toll.Tactic.call n (#[c.ι, c.r] ++ args)

def Frame.lam (c : Frame) (body : Expr) : Expr :=
  Expr.lam `i c.ι body .default

def Routed.here (x : Routed) : Expr := (mkApp x.f (.bvar 0)).headBeta

def recv? (e : Expr) : Option (Expr × Expr) :=
  match_expr e with
  | Receiver.read i r _ _ _ _ _ => some (i, r)
  | Finset.sum i _ _ s _ =>
    if e.getAppFn.constLevels! == [.zero, .zero] then
      some (i, call ``Receiver.total #[i, s])
    else none
  | _ => none

def first? (e : Expr) : Option (Expr × Expr) := do
  recv? (← e.find? fun x => match recv? x with
    | some (i,r) => !(i.hasLooseBVars || r.hasLooseBVars)
    | none => false)

def fiber (e : Expr) : MetaM Expr := do
  mkAppOptM ``Toll.fiber #[← inferType e, none, none, none]

partial def route (c : Frame) (e : Expr) : MetaM Routed := withIncRecDepth do
  let e := e.headBeta.consumeMData
  let t ← fiber e
  if let some (i,r) := recv? e then
    unless (← isDefEq i c.ι) && (← isDefEq r c.r) do
      throwError "Receiver mismatch, got {r}, expected {c.r}"
    return ⟨t, e.appArg!, c.call ``atom #[t, e.appArg!]⟩
  let hd := e.getAppFn.constName?.getD .anonymous
  let ar := liftArity? hd == some e.getAppNumArgs
  if ar && (hd == ``Zero.zero ||
      (hd == ``OfNat.ofNat && e.appFn!.appArg!.rawNatLit? == some 0)) then
    return ⟨t, c.lam e, c.call ``zero #[t]⟩
  let .app op y := e | throwError "Not routed: {e}"

  if ar && hd == ``Neg.neg then
    let q ← route c y
    return ⟨t, c.lam (mkApp op q.here), c.call ``neg #[t, y, q.f, q.pf]⟩
  if let .app b x := op then
    let plus := hd == ``HAdd.hAdd || hd == ``Add.add
    if ar && (plus || hd == ``HSub.hSub || hd == ``Sub.sub) then
      let p ← route c x
      let q ← route c y
      return ⟨t, c.lam (mkApp2 b p.here q.here), c.call
        (if plus then ``add else ``sub) #[t, x, y, p.f, q.f, p.pf, q.pf]⟩
    if let some h ← resolve c.m ``IsBilinearMap #[b] then
      if (first? x).isSome then
        let p ← route c x
        return ⟨t, c.lam (mkApp2 b p.here y), c.call ``left
          #[p.fiber, ← fiber y, t, b, h.pf, x, y, p.f, p.pf]⟩
      else
        let q ← route c y
        return ⟨t, c.lam (mkApp2 b x q.here), c.call ``right
          #[← fiber x, q.fiber, t, b, h.pf, x, y, q.f, q.pf]⟩
  if let some h ← resolve c.m ``IsLinearMap #[op] then
    let q ← route c y
    return ⟨t, c.lam (mkApp op q.here),
      c.call ``map #[q.fiber, t, op, h.pf, y, q.f, q.pf]⟩

  if (first? op).isSome then
    let κ ← inferType y
    let fin ← synthInstance (← mkAppM ``Fintype #[κ])
    let p ← route c op
    return ⟨t, c.lam (mkApp p.here y),
      c.call ``app #[t, κ, fin, op, y, p.f, p.pf]⟩
  throwError "Not routed: {e}"

def gather (g : MVarId) (hs : Array Expr) : MetaM MVarId :=
  g.withContext <| withImplicit do
    let goal ← instantiateMVars (← g.getType)
    if goal.hasMVar || hs.any Expr.hasMVar then
      throwError "Resolve metavariables before gathering"
    let some (_,x,y) := goal.consumeMData.headBeta.consumeMData.eq? | throwError "Expected equality"
    let x ← Core.betaReduce x
    let y ← Core.betaReduce y
    let some (ι,r) := first? x <|> first? y | throwError "No receiver found"
    let m : Method := {localRules := ← hs.mapM fun h => do
      let t ← instantiateMVars (← inferType h)
      if t.hasMVar then throwError "Unresolved metavariables in type of hint"
      if (keys? t.getForallBody).isNone then throwError "Expected rule"
      return (h,t) }
    let c : Frame := ⟨m, ι, r⟩
    let p ← route c x
    let q ← route c y
    let k := c.call ``done #[p.fiber, x, y, p.f, q.f, p.pf, q.pf]
    let ty := (← inferType k).bindingDomain!
    let pf ← mkFreshExprSyntheticOpaqueMVar (← Core.betaReduce ty) (← g.getTag)
    g.assign (mkApp k pf)
    return pf.mvarId!

open Elab Tactic

/-- Reduce an identity for a `Receiver` (or a finite sum) to a
pointwise identity. For instance, `B a (r f) - r u = L (r g)` reduces
to `∀ i ∈ r.zone, B a (f i) - u i = L (g i)`. Operations/hints as
for `toll` (linear and bilinear). `∑ i ∈ s, ...` in Type supported as
the receiver too; then the new goal has condition i ∈ s (definitionally).

* Designed for a single syntactic receiver and no other sums, in
  expressions built only from additive operations and (bi)linear
  operations (for bilinear operations, one of the arguments can be
  arbitrary, but should not mention any receivers or sums).
* In a finite-dimensional function space, slot evaluation outside
  operations can work too.
* Assumes the usual homogeneous operations and Pi instances.
* Hints as in `tollring`.
-/
scoped syntax &"gather_into" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| gather_into $[[$hs,*]]?) => withMainContext do
  let hints ← (hs.map (·.getElems) |>.getD #[]).mapM (fun h => elabTerm h none)
  let hints ← hints.mapM instantiateMVars
  liftMetaTactic fun g => return [← gather g hints]

end
end Gather

section
open scoped Stability.Gather

variable {ι : Type} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example (r : Receiver ι) (f : ι → Fin 4 → E) (c : ℝ) :
    (c • r f) 0 = r (fun i => c • f i 0) := by
  gather_into
  intros
  rfl

example (r : Receiver ι) (f : ι → Fin 4 → E) :
    r f 0 - r (fun i => f i 0) = 0 := by
  gather_into
  intro i _
  exact sub_self _

example (s : Finset ι) (a : E) (c : ℝ) (f : ι → E)
    (B : E → E → ℝ) (h : IsBilinearMap ℝ B) :
    c * B (∑ i ∈ s, f i) a = ∑ i ∈ s, B (c • f i) a := by
  gather_into [h]
  intro i _
  tollring [h]

end

end

/-!
# Sampling up to power losses

A convenient mechanism in the localization argument below.

For example, suppose we have fields of bounded L² norm (size 0),
and want to see the pairing has a power gain. We split into
positions in phase space (say Fourier frequencies on a torus). It
suffices to see the power gain at a single **generic sample**:
a position equipped with a normalization. At such a sample we can
simply use pointwise estimates on all the coefficients that we need:
coefficients of fields of L² size v themselves have size v after
normalization.

The word generic refers to a filter. Its defining condition, for
each internal measure on positions of size 0 total cost, is that the
cost at the given position (times the normalization squared) has
size 0.

Main results:
* `samples_two`: generic bounds from L².
* `samples_total`: power gain from generic power gain.
* `samples_favor`: a one-sided bound from a generic one.
* `samples_balance`: generic one-sided bound + power gain on
  total gives generic power gain.

One can iterate this procedure: e.g., generic spatial box first, and
then generic frequency.
-/

@[expose] public section
noncomputable section

open Ultra Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed Fleet

variable [Setup]

/-! ## Favorable sign -/

section
variable {v : ℝ} {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : Hy ℝ}

/-- Useful even in presence of `toll` as it doesn't require the
finite-dimensionality instance. -/
lemma gain_congr (h : Gain Size v x) (e : Ev (x = y)) : Gain Size v y :=
  let ⟨c,hc,hx⟩ := h
  ⟨c,hc,hx.congr e⟩

lemma size_shorter (ha : Size v a) (h : Ev (‖x‖ ≤ a)) : Size v x :=
  ha.smaller (.of_le (.of_forall (norm_nonneg _)) h)

lemma size_less {d : Hy ℝ} (ha : Size v a) (h : Ev (0 ≤ d)) (h' : Ev (d ≤ a)) :
    Size v d :=
  Size.real.mpr (.trans (.of_le h h') (Size.real.mp ha))

lemma gain_shorter (ha : Gain Size v a) (h : Ev (‖x‖ ≤ a)) : Gain Size v x :=
  let ⟨c,hc,ha⟩ := ha
  ⟨c,hc,size_shorter ha h⟩

lemma gain_norm (h : Gain Size v x) : Gain Size v ‖x‖ :=
  let ⟨c,hc,hx⟩ := h
  ⟨c,hc,hx.norm⟩

end

/-- Nonnegative up to a power gain. -/
def Favor (a : Hy ℝ) : Prop :=
  ∃ d : Hy ℝ, Gain Size 0 d ∧ Ev (d ≤ a)

namespace Favor

variable {x y a : Hy ℝ}

lemma mono (hx : Favor x) (h : Ev (x ≤ y)) : Favor y :=
  let ⟨d,hd,he⟩ := hx
  ⟨d,hd,filter_all _ => (¡he).trans ¡h⟩

lemma congr (hx : Favor x) (h : Ev (x = y)) : Favor y :=
  hx.mono (h.mono fun e => e.le)

lemma of_gain (hx : Gain Size 0 x) : Favor x := ⟨_,hx,.of_forall le_rfl⟩

lemma zero : Favor 0 := of_gain ⟨1,zero_lt_one,Size.zero⟩

lemma of_nonneg (h : Ev (0 ≤ x)) : Favor x := zero.mono h

lemma add (hx : Favor x) (hy : Favor y) : Favor (x+y) := by
  obtain ⟨d,hd,he⟩ := hx
  obtain ⟨d',hd',he'⟩ := hy
  exact ⟨d+d',by toll [hd, hd'], filter_all _ => add_le_add ¡he ¡he'⟩

lemma times (hx : Favor x) (ha : Size 0 a) (hn : Ev (0 ≤ a)) : Favor (a*x) := by
  obtain ⟨d,hd,he⟩ := hx
  exact ⟨a*d, by toll [hd, ha], filter_all _ => mul_le_mul_of_nonneg_left ¡he ¡hn⟩

lemma transfer (hx : Favor x) (h : Gain Size 0 (x-y)) : Favor y :=
  (hx.add (of_gain (show Gain Size 0 (-(x-y)) by toll [h]))).congr (.of_forall (by intro; rarith))

lemma gain (hx : Favor x) (hn : Ev (x ≤ 0)) : Gain Size 0 x :=
  let ⟨_, hd, he⟩ := hx
  gain_shorter (gain_norm hd) (filter_all _ => by
    rw [Real.norm_of_nonpos ¡hn, Real.norm_of_nonpos ((¡he).trans ¡hn)]
    exact neg_le_neg ¡he)

lemma positive (hx : Favor x) (h : ¬Gain Size 0 x) : Ev (0 < x) := by
  by_contra hn
  exact h (hx.gain ((ev_not.mpr hn).mono fun hh => le_of_not_gt hh))

lemma both (hx : Favor x) (hy : Favor (-x)) : Gain Size 0 x := by
  by_contra hh
  have hn : Gain Size 0 (-x) :=
    hy.gain ((hx.positive hh).mono fun h => neg_nonpos.mpr h.le)
  apply hh
  simpa only [neg_neg] using (show Gain Size 0 (- -x) by toll [hn])

lemma deficit (hx : Favor x) : Gain Size 0 (|x|-x) := by
  by_cases h : Gain Size 0 x
  · have h' : Gain Size 0 |x| := gain_norm h
    toll [h', h]
  · exact gain_congr (E := ℝ) (x := 0) ⟨1,zero_lt_one,Size.zero⟩
      ((hx.positive h).mono fun hp => by rw [abs_of_pos hp, sub_self])

end Favor

/-! ## Samples -/

structure Sample (ι : Type) where
  idx : Hy ι
  /-- Multiplier; multiply ℓ² quantities by this, and ℓ¹ quantities
  by its square. -/
  scale : Hy ℝ

variable {ι κ : Type}

def Sample.map (j : Hy (ι → κ)) (s : Sample ι) : Sample κ where
  idx := j s.idx
  scale := s.scale

structure Fee (d : Hy (ι → ℝ)) : Prop where
  nonneg : Ev (∀ i, 0 ≤ d i)
  summ : Ev (Summable d)
  size : Size 0 (∑' i, d i)

variable {d e : Hy (ι → ℝ)}

lemma Fee.zero : Fee (ι := ι) 0 :=
  ⟨.of_forall fun _ => le_rfl, .of_forall summable_zero,
    Size.zero.congr (.of_forall tsum_zero.symm)⟩

lemma Fee.add (hd : Fee d) (he : Fee e) : Fee (d+e) :=
  ⟨filter_all _ => fun _ => add_nonneg ((¡hd.nonneg) _) ((¡he.nonneg) _),
   filter_all _ => (¡hd.summ).add ¡he.summ,
   (hd.size.add he.size).congr (filter_all _ => ((¡hd.summ).tsum_add ¡he.summ).symm)⟩

def samples (ι : Type) : Filter (Sample ι) where
  sets := {t | ∃ d : Hy (ι → ℝ), Fee d ∧
    ∀ s : Sample ι, Size 0 (s.scale^2 * d s.idx) → s ∈ t}
  univ_sets := ⟨_,Fee.zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨d,hd,h⟩ he => ⟨d,hd,fun s hs => he (h s hs)⟩
  inter_sets := by
    rintro _ _ ⟨d,hd,h⟩ ⟨e,he,u⟩
    refine ⟨_, hd.add he, fun s ha => ⟨h s ?_, u s ?_⟩⟩
    · exact size_less ha
        (hd.nonneg.mono fun hh => mul_nonneg (sq_nonneg _) (hh _))
        (he.nonneg.mono fun hh => mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (hh _)) (sq_nonneg _))
    · exact size_less ha
        (he.nonneg.mono fun hh => mul_nonneg (sq_nonneg _) (hh _))
        (hd.nonneg.mono fun hh => mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (hh _)) (sq_nonneg _))

lemma Fee.samples (hd : Fee d) :
    ∀ᶠ s in samples ι, Size 0 (s.scale^2 * d s.idx) :=
  ⟨_,hd,fun _ h => h⟩

lemma Fee.comp (hd : Fee d) {j : Hy (κ → ι)} (hj : Ev (Function.Injective j)) :
    Fee (d ∘ j) := by
  have hs : Ev (Summable (d ∘ j)) :=
    filter_all _ => (¡hd.summ).comp_injective ¡hj
  exact ⟨hd.nonneg.mono fun hh _ => hh _, hs, size_less hd.size
    (hd.nonneg.mono fun hh => tsum_nonneg fun _ => hh _)
    (filter_all _ => Summable.tsum_le_tsum_of_inj j ¡hj
      (fun _ _ => (¡hd.nonneg) _) (fun _ => le_rfl) ¡hs ¡hd.summ)⟩

lemma samples_map {j : Hy (κ → ι)} (hj : Ev (Function.Injective j)) :
    Tendsto (Sample.map j) (samples κ) (samples ι) := by
  rintro _ ⟨d,hd,h⟩
  exact ⟨_,hd.comp hj,fun s hs => h (s.map j) hs⟩

variable {v : ℝ}

lemma samples_nonneg (hn : Ev (∀ i, 0 ≤ d i)) (hs : Ev (Summable d))
    (hv : Size v (∑' i, d i)) :
    ∀ᶠ s in samples ι, Size v (s.scale^2 * d s.idx) := by
  have hf : Fee (fun i => w^(-v) * d i) := by
    refine ⟨hn.mono fun hh i => mul_nonneg (wppos _).le (hh i),
      hs.mono (fun h => h.mul_left _), ?_⟩
    simp only [tsum_mul_left]
    toll [Size.wp (-v), hv]
  filter_upwards [hf.samples] with s hh
  apply (((Size.wp v).product hh).mono (by rarith)).congr
  exact .of_forall (by
    intro
    rw [mul_left_comm, ← mul_assoc (w^v), ← wp_add, add_neg_cancel, Real.rpow_zero, one_mul])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (ι → E)}

lemma samples_one (hs : Ev (Summable fun i => ‖f i‖)) (hv : Size v (∑' i, ‖f i‖)) :
    ∀ᶠ s in samples ι, Size v ((s.scale^2) • f s.idx) :=
  (samples_nonneg (.of_forall fun _ => norm_nonneg _) hs hv).mono fun s h =>
    Size.norm_iff.mp (by simpa only [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] using h)

lemma samples_gain (hs : Ev (Summable fun i => ‖f i‖)) (hv : Gain Size v (∑' i, ‖f i‖)) :
    ∀ᶠ s in samples ι, Gain Size v ((s.scale^2) • f s.idx) :=
  let ⟨c,hc,h⟩ := hv
  (samples_one hs h).mono fun _ hh => ⟨c,hc,hh⟩

lemma samples_two (hs : Ev (Summable fun i => ‖f i‖^2)) (hv : Size (v*2) (∑' i, ‖f i‖^2)) :
    ∀ᶠ s in samples ι, Size v (s.scale • f s.idx) := by
  filter_upwards [samples_nonneg (.of_forall fun _ => sq_nonneg _) hs hv] with s hh
  apply Size.norm_iff.mp
  apply (size_sq_iff (.of_forall (norm_nonneg _))).mp
  simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using hh

/-! ## Gain transfer -/

lemma samples_fee
    (h : ∀ᶠ s in samples ι, Gain Size v ((s.scale^2) • f s.idx)) :
    ∃ d : Hy (ι → ℝ), Fee d ∧ ∃ c > v, Ev (∀ i, ‖f i‖ ≤ w^c * d i) := by
  obtain ⟨d,hd,hg⟩ := h
  obtain ⟨c,hc,hu⟩ := uniform_gain (v := v)
    (s := {r : ι × ℝ | ‖r.2^2 * d r.1‖ ≤ 1})
    (f := fun r => (r.2^2) • f r.1) fun r hr =>
      hg ⟨r.1,r.2⟩ (Size.of_le (hr.mono fun hh => by rw [Real.rpow_zero]; exact hh))
  refine ⟨d,hd,c,hc,?_⟩
  filter_upwards [hu, hd.nonneg] with _ hh hn i
  rw [mul_comm, ← div_le_iff₀ (wppos _)]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀ (wppos _)).mpr ?_
  have ap := (hn i).trans_lt ha
  specialize hh (i,Real.sqrt a⁻¹)
  change ‖(Real.sqrt _)^2 * d i‖ ≤ 1 → ‖((Real.sqrt _)^2) • f i‖ ≤ _ at hh
  rw [Real.sq_sqrt (inv_nonneg.mpr ap.le),
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ap.le) (hn i)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ap.le),
    inv_mul_le_iff₀ ap, inv_mul_le_iff₀ ap, mul_one] at hh
  exact hh ha.le

lemma samples_gain_iff :
    (∀ᶠ s in samples ι, Gain Size v ((s.scale^2) • f s.idx)) ↔
    Ev (Summable fun i => ‖f i‖) ∧ Gain Size v (∑' i, ‖f i‖) := by
  refine ⟨fun h => ?_, fun ⟨hs,h⟩ => samples_gain hs h⟩
  obtain ⟨d,hd,c,hc,he⟩ := samples_fee h
  have hs : Ev (Summable fun i => ‖f i‖) :=
    filter_all _ => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ¡he
      ((¡hd.summ).mul_left _)
  refine ⟨hs,c,hc,size_less (((Size.wp c).product hd.size).mono (by rarith))
    (.of_forall (tsum_nonneg fun _ => norm_nonneg _)) ?_⟩
  filter_upwards [he, hs, hd.summ] with _ hh hs hd
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hh (hd.mul_left _)

lemma samples_total (h : ∀ᶠ s in samples ι, Gain Size v ((s.scale^2) • f s.idx)) :
    Gain Size v (∑' i, f i) :=
  let ⟨hs,h⟩ := samples_gain_iff.mp h
  gain_shorter h (hs.mono fun hh => norm_tsum_le_tsum_norm hh)

lemma samples_sum {x : Hy E} (he : Ev (HasSum f x))
    (h : ∀ᶠ s in samples ι, Gain Size v ((s.scale^2) • f s.idx)) :
    Gain Size v x :=
  gain_congr (samples_total h) (he.mono fun hh => hh.tsum_eq)

variable {x : Hy ℝ}

lemma samples_deficit (he : Ev (HasSum d x))
    (h : ∀ᶠ s in samples ι, Favor ((s.scale^2) * d s.idx)) :
    Gain Size 0 ((∑' i, ‖d i‖) - x) := by
  refine samples_sum (f := fun i => ‖d i‖ - d i)
    (he.mono fun hh => hh.summable.norm.hasSum.sub hh) ?_
  filter_upwards [h] with s hs
  simpa only [abs_mul, abs_sq, smul_eq_mul, Real.norm_eq_abs, mul_sub]
    using hs.deficit

lemma samples_favor (he : Ev (HasSum d x))
    (h : ∀ᶠ s in samples ι, Favor ((s.scale^2) * d s.idx)) :
    Favor x :=
  (Favor.of_nonneg (.of_forall (tsum_nonneg fun _ => norm_nonneg _))).transfer
    (samples_deficit he h)

lemma samples_balance (he : Ev (HasSum d x)) (hx : Gain Size 0 x)
    (h : ∀ᶠ s in samples ι, Favor ((s.scale^2) * d s.idx)) :
    ∀ᶠ s in samples ι, Gain Size 0 ((s.scale^2) * d s.idx) :=
  samples_gain (he.mono fun hh => hh.summable.norm) <|
    gain_congr (x := ((∑' i, ‖d i‖) - x + x)) (by toll [samples_deficit he h, hx])
      (.of_forall (sub_add_cancel _ _))

/-! ## Sums over a small set of charges -/

omit [NormedSpace ℝ E] in
lemma gain_hsum {u : Hy (Finset ι)}
    (hu : Size 0 (Nat.cast (R := ℝ) u.card))
    (h : ∀ i : Hy ι, Ev (i ∈ u) → Gain Size v (f i)) :
    Gain Size v (∑ i ∈ u, f i) := by
  obtain ⟨c,hc,he⟩ := uniform_gain (s := {i | i ∈ u}) h
  exact ⟨c,hc, Size.hsum hu fun _ hi => Size.of_le (filter_all _ => (¡he) _ ¡hi)⟩

lemma samples_hsum {u : Hy (Finset κ)} {a : Hy (κ → ι → E)}
    (hu : Size 0 (Nat.cast (R := ℝ) u.card))
    (h : ∀ j : Hy κ, Ev (j ∈ u) →
      ∀ᶠ s in samples ι, Gain Size v ((s.scale^2) • a j s.idx)) :
    ∀ᶠ s in samples ι, Gain Size v ((s.scale^2) • ∑ j ∈ u, a j s.idx) := by
  have hs : Ev (∀ j ∈ u, Summable fun i => ‖a j i‖) :=
    ev_forall.mpr fun j => ev_imp.mpr fun hj => (samples_gain_iff.mp (h j hj)).1
  obtain ⟨c,hc,ht⟩ := gain_hsum (f := fun j => ∑' i, ‖a j i‖) hu fun j hj => (samples_gain_iff.mp (h j hj)).2
  have hk : Size c (∑' i, ∑ j ∈ u, ‖a j i‖) :=
    ht.congr (hs.mono fun hh => (Summable.tsum_finsetSum hh).symm)

  filter_upwards [samples_nonneg (.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hs.mono fun hh => summable_sum hh) hk] with s hh
  refine ⟨c,hc,size_shorter hh (.of_forall ?_)⟩
  intro
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)

end
end

/-!
# Fourier samples on a slab

We work with real fields. Use cos and sin at spacetime torus
frequencies, using both signs of the frequencies. No factor of two
in Parseval.

Linear extensions allow unrestricted algebra at a sample, and `samples`
to reason at the generic frequency. We'll use this for fields
localized in boxes (spacetime windows). See ADS, trilinear estimates.

* `mean`, `hat`: total and Fourier coefficients on the slab.
* `tone`: the modes.
* `Sample.coeff`: scaled Fourier coefficients.
-/

@[expose] public section
noncomputable section

open Ultra Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed Fleet

open MeasureTheory
open Micro (freq)

variable [Setup]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-! ## Integral as a receiver -/

section
variable [UIdx] {f : Fld E}

namespace Extend

def scalar : Fld ℝ →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap ∘ₗ
  ((Micro.hintegral svol).restrictScalars ℝ) ∘ₗ LinearMap.pi fun x =>
    Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj x

lemma scalar_eq {f : Fld ℝ} (hf : Integrable f svol) :
    scalar f = ∫ x, f x ∂svol := by
  change (Micro.hintegral svol (fun x => ↑(f x))).re = _
  exact congrArg Complex.re ((Micro.hintegral_eq svol hf.ofReal).trans integral_complex_ofReal)

def read (f : Fld E) : E :=
  (Module.evalEquiv ℝ E).symm (scalar ∘ₗ
    LinearMap.pi (fun x => Module.evalEquiv ℝ E (f x)))

lemma test (p : Module.Dual ℝ E) (f : Fld E) :
    p (read f) = scalar (fun x => p (f x)) := by
  change Module.evalEquiv ℝ E (read f) p = _
  rw [read, LinearEquiv.apply_symm_apply]
  rfl

omit [Setup] [UIdx] in
lemma detect {x y : E} (h : ∀ p : Module.Dual ℝ E, p x = p y) : x = y :=
  (Module.evalEquiv ℝ E).injective (LinearMap.ext h)

lemma lin : IsLinearMap ℝ (read (E := E)) := by
  constructor
  · intro f g
    apply detect
    intro p
    rw [map_add, test, test, test, ← map_add]
    exact congrArg scalar (funext fun _ => map_add ..)
  · intro c f
    apply detect
    intro p
    rw [map_smul, test, test, ← map_smul]
    exact congrArg scalar (funext fun _ => map_smul ..)

lemma natural {L : E → F} (h : IsLinearMap ℝ L) (f : Fld E) :
    L (read f) = read (fun x => L (f x)) := by
  apply detect
  intro p
  rw [test]
  exact test (p ∘ₗ h.mk' L) f

lemma eq (hf : Integrable f svol) : read f = ∫ x, f x ∂svol := by
  have := FiniteDimensional.complete ℝ E
  apply detect
  intro p
  refine (test ..).trans ((scalar_eq (p.toContinuousLinearMap.integrable_comp hf)).trans ?_)
  exact p.toContinuousLinearMap.integral_comp_comm hf

lemma across {f g : Fld E} (e : slab.EqOn f g) :
    read f = read g := by
  apply sub_eq_zero.mp
  have e' : f - g =ᵐ[svol] 0 :=
    (ae_restrict_mem (μ := volume) (s := cell) measurableSet_Icc).mono fun x hx =>
      sub_eq_zero.mpr (e ⟨hx.1 0,hx.2 0⟩)
  rw [← lin.map_sub, eq ((integrable_zero ..).congr e'.symm),
    integral_congr_ae e']
  exact integral_zero ..

attribute [irreducible] read

end Extend

/-- Slab integral, as a linear receiver (on arbitrary inputs). -/
def mean : Receiver (V 4) where
  zone := slab
  read := Extend.read
  lin := Extend.lin
  transport := Extend.natural
  across := Extend.across

lemma mean_of_integrable (hf : Integrable f svol) :
    mean f = ∫ x, f x ∂svol := Extend.eq hf

lemma mean_eq (hf : Continuous f) : mean f = ∫ x, f x ∂svol :=
  mean_of_integrable hf.integrableOn_Icc

end

/-! ## Modes -/
section

omit [Setup]

/-- `false`=cosine mode, `true`=sine mode. -/
def tone (k : Axis) : Bool → Fld ℝ
  | false => fun x => Real.cos (freq k ⬝ᵥ x)
  | true => fun x => Real.sin (freq k ⬝ᵥ x)

/-- Sign of derivative transfer on a coefficient. -/
def twist : Bool → ℝ
  | false => 1
  | true => -1

lemma tone_bound (k : Axis) (t : Bool) (x : V 4) : |tone k t x| ≤ 1 := by
  cases t
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

open Micro

lemma cos_mode (k : Axis) : tone k false = fun x => (osc k x).re := by
  funext x
  unfold osc cis
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rfl

lemma sin_mode (k : Axis) : tone k true = fun x => (osc k x).im := by
  funext x
  unfold osc cis
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rfl

lemma fine_osc (k : Axis) : Fine (osc k) := by
  refine ⟨contDiff_osc k, fun x j => ?_⟩
  have e : lat j = grid (Fin.cons 0 j) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [lat, grid_apply]
    | succ i => simp [lat, grid_apply]
  rw [e]
  exact tper_osc k x _

lemma fine_tone (k : Axis) (t : Bool) : Fine (tone k t) := by
  cases t
  · rw [cos_mode]; exact (fine_osc k).lin Complex.reCLM
  · rw [sin_mode]; exact (fine_osc k).lin Complex.imCLM

lemma pd_tone (i : Fin 4) (k : Axis) (t : Bool) (x : V 4) :
    pd i (tone k t) x = -twist t * freq k i * tone k (!t) x := by
  have h := (fine_osc k).diff x
  cases t
  · rw [cos_mode, Bool.not_false, sin_mode]
    refine (pd_clm_comp Complex.reCLM h).trans ?_
    rw [pd_osc]
    simp [Complex.mul_re, Complex.mul_im, twist]
  · rw [sin_mode, Bool.not_true, cos_mode]
    refine (pd_clm_comp Complex.imCLM h).trans ?_
    rw [pd_osc]
    simp [Complex.mul_re, Complex.mul_im, twist]

lemma tone_pair (k n : Axis) (t u : Bool) (x : V 4) :
    tone k t x * tone n u x =
      twist (t && u) / 2 * tone (k+n) (xor t u) x +
      twist (!t && u) / 2 * tone (k-n) (xor t u) x := by
  cases t <;> cases u <;>
    simp [tone, twist, freq_add, sub_eq_add_neg, add_dotProduct,
      Real.cos_add, Real.sin_add] <;> rarith

lemma twist_flip (t : Bool) : twist (!t) = -twist t := by cases t <;> simp [twist]
lemma twist_abs (t : Bool) : |twist t| = 1 := by cases t <;> simp [twist]

end

open Micro

section
open scoped Stability.Gather DecArith
variable [UIdx]

def hat (k : Axis) (t : Bool) : Receiver (V 4) := mean.test (tone k t)

lemma hat_def (k : Axis) (t : Bool) (f : Fld E) :
    hat k t f = mean (fun x => tone k t x • f x) := rfl

lemma hat_eq {f : Fld E} (hf : Continuous f) (k : Axis) (t : Bool) :
    hat k t f = ∫ x, tone k t x • f x ∂svol :=
  mean_eq ((fine_tone k t).cd.continuous.smul hf)

lemma hat_shift (k n : Axis) (t u : Bool) (f : Fld E) :
    hat k t (fun x => tone n u x • f x) =
      (twist (t && u) / 2) • hat (k+n) (xor t u) f +
      (twist (!t && u) / 2) • hat (k-n) (xor t u) f := by
  rw [hat_def, hat_def, hat_def]
  gather_into
  intro x _
  rw [smul_smul, tone_pair, add_smul, mul_smul, mul_smul]

/-! ## Parseval on the slab -/

open scoped ComplexConjugate

private def corner : V 4 := tx firstTime 0
private def earlier := (fun x => x + corner) ⁻¹' cell

private lemma earlier_meas : MeasurableSet earlier :=
  measurableSet_Icc.preimage (measurable_id.add measurable_const)

private lemma earlier_box (hs : Span) : earlier ⊆ Set.Icc 0 1 := by
  intro x hx
  change corner ≤ x + corner ∧ x + corner ≤ tx topTime 1 at hx
  refine ⟨nonneg_of_le_add_left hx.1, le_of_add_le_add_right (hx.2.trans ?_)⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [corner, Pi.add_apply, tx_zero, tx_zero, Pi.one_apply]
    unfold topTime
    darith [hs.after]
  | succ i => simp [corner]

private def early (f : Fld ℂ) : Fld ℂ :=
  earlier.indicator (fun x => f (x + corner))

private lemma integral_early (hs : Span) (f : Fld ℂ) :
    ∫ x, early f x ∂tvol = ∫ x, f x ∂svol := by
  rw [early, tvol, setIntegral_indicator earlier_meas,
    Set.inter_eq_self_of_subset_right (earlier_box hs)]
  exact (measurePreserving_add_right volume corner).setIntegral_preimage_emb
    (MeasurableEquiv.addRight corner).measurableEmbedding f cell

private def coeffC (f : Fld ℝ) (k : Axis) :=
  mean (fun x => osc (-k) x * f x)

private lemma coeffC_parts (f : Fld ℝ) (k : Axis) :
    (coeffC f k).re = hat k false f ∧ (coeffC f k).im = -hat k true f := by
  simp only [coeffC, hat_def, cos_mode, sin_mode]
  constructor
  · have h : IsLinearMap ℝ Complex.re := Complex.reCLM.isLinear
    gather_into [h]
    intro x _
    rw [← conj_osc]
    simp
  · have h : IsLinearMap ℝ Complex.im := Complex.imCLM.isLinear
    gather_into [h]
    intro x _
    rw [← conj_osc]
    simp

private def earlyR (f : Fld ℝ) := early fun x => ↑(f x)

private lemma mem_early {f : Fld ℝ} (hf : Continuous f) :
    MemLp (earlyR f) 2 tvol :=
  (memLp_tvol (Complex.continuous_ofReal.comp
    (hf.comp (continuous_id.add continuous_const))) _).indicator earlier_meas

private lemma analyze_early {f : Fld ℝ} (hs : Span) (hf : Continuous f) (k : Axis) :
    analyze (earlyR f) k = osc k corner * coeffC f k := by
  rw [analyze_eq ((mem_early hf).integrable (by norm_num)), coeffC,
    mean_eq (f := fun x => osc (-k) x * f x) ((continuous_osc _).mul (Complex.continuous_ofReal.comp hf)),
    ← integral_early hs, ← integral_const_mul]
  congr 1
  funext x
  rw [earlyR, early, early]
  by_cases hx : x ∈ earlier
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, osc_at_add,
      ← mul_assoc, mul_comm (osc (-k) x) (osc (-k) corner), ← mul_assoc, osc_mul_neg, one_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero]

lemma parseval_real (hs : Span) {f g : Fld ℝ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun k => ∑ t, hat k t f * hat k t g) (mean (fun x => f x * g x)) := by
  have he : (∫ x, conj (earlyR f x) * earlyR g x ∂tvol) =
      Complex.ofReal (mean (fun x => f x * g x)) := by
    rw [mean_eq (f := fun x => f x * g x) (hf.mul hg),
      ← integral_complex_ofReal, ← integral_early hs]
    congr 1
    funext x
    simp only [earlyR, early]
    by_cases hx : x ∈ earlier <;> simp [hx]
  have h := hasSum_analyze_pair (mem_early hf) (mem_early hg)
  rw [he] at h
  refine (Complex.reCLM.hasSum h).congr_fun fun k => ?_
  change _ = Complex.re _
  rw [analyze_early hs hf, analyze_early hs hg,
    map_mul, conj_osc, mul_mul_mul_comm, osc_neg_mul, one_mul,
    Complex.mul_re, Complex.conj_re, Complex.conj_im,
    (coeffC_parts f k).1, (coeffC_parts f k).2, (coeffC_parts g k).1,
    (coeffC_parts g k).2, Fintype.sum_bool]
  rarith

omit [Setup] [UIdx] in
lemma hasSum_by_dual {ι : Type} {a : ι → E} {x : E}
    (h : ∀ p : Module.Dual ℝ E, HasSum (fun i => p (a i)) (p x)) : HasSum a x := by
  let b := Module.finBasis ℝ E
  have e (y : E) : ∑ i, b.coord i y • b i = y := b.sum_repr y
  rw [← e x]
  exact (hasSum_sum fun i _ => (h (b.coord i)).smul_const (b i)).congr_fun
    fun _ => (e _).symm

lemma parseval (hs : Span) {B : E → F → G} (hB : IsBilinearMap ℝ B)
    {f : Fld E} {g : Fld F} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun k => ∑ t, B (hat k t f) (hat k t g))
      (mean (fun x => B (f x) (g x))) := by
  refine hasSum_by_dual fun p => ?_
  let b := Module.finBasis ℝ E
  let p' (i) := p ∘ₗ hB.toLinearMap (b i)
  have identity (e : E) (f : F) :
      p (B e f) = ∑ i, b.coord i e * p' i f := by
    have h := congrArg (p ∘ₗ (hB.toLinearMap.flip f)) (b.sum_repr e).symm
    simp only [map_sum, map_smul, smul_eq_mul] at h
    exact h
  have h (i) := parseval_real hs
    ((b.coord i).continuous_of_finiteDimensional.comp hf)
    ((p' i).continuous_of_finiteDimensional.comp hg)

  have em : p (mean (fun x => B (f x) (g x))) =
      ∑ i, mean (fun x => b.coord i (f x) * p' i (g x)) := by
    rw [mean.transport p.isLinear, ← mean.sum]
    exact mean.across fun x _ => by rw [Finset.sum_apply, identity]
  rw [em]
  refine (hasSum_sum fun i _ => h i).congr_fun fun k => ?_
  rw [map_sum, Finset.sum_comm (f := fun i t =>
    hat k t ((b.coord i) ∘ f) * hat k t ((p' i) ∘ g))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [identity]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
    ((hat k t).transport (b.coord i).isLinear _) ((hat k t).transport (p' i).isLinear _)

end

/-! ## Positive quadratic form -/

section
omit [Setup]

theorem exists_solid : ∃ B : E → E → ℝ, IsBilinearMap ℝ B ∧ ∀ x, ‖x‖^2 ≤ B x x := by
  let r := toEuclidean (E := E)
  let K := ‖r.symm.toContinuousLinearMap‖
  refine ⟨fun x y => K^2 * inner ℝ (r x) (r y), ?_, fun x => ?_⟩
  · constructor
    · intro x y z; rw [map_add, inner_add_left, mul_add]
    · intro c x y; rw [map_smul, real_inner_smul_left, smul_eq_mul, mul_left_comm]
    · intro x y z; rw [map_add, inner_add_right, mul_add]
    · intro c x y; rw [map_smul, real_inner_smul_right, smul_eq_mul, mul_left_comm]
  · beta_reduce
    rw [real_inner_self_eq_norm_sq, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    have h : ‖r.symm (r x)‖ ≤ K * ‖r x‖ :=
      r.symm.toContinuousLinearMap.le_opNorm _
    rwa [r.symm_apply_apply] at h

def solid : E → E → ℝ := exists_solid.choose

@[toll_rule]
lemma solid_bi : IsBilinearMap ℝ (solid (E := E)) :=
  exists_solid.choose_spec.1

lemma le_solid (x : E) : ‖x‖^2 ≤ solid x x :=
  exists_solid.choose_spec.2 x

lemma solid_nonneg (x : E) : 0 ≤ solid x x :=
  (sq_nonneg _).trans (le_solid _)

variable (E) in
def hardness : ℝ := ‖(solid_bi (E := E)).toContinuousBilinearMap‖ + 1

lemma hardness_pos : 0 < hardness E := add_pos_of_nonneg_of_pos (norm_nonneg (solid_bi (E := E)).toContinuousBilinearMap) zero_lt_one

lemma solid_le (x : E) : solid x x ≤ hardness E * ‖x‖^2 :=
  (le_abs_self _).trans ((solid_bi.toContinuousBilinearMap.le_opNorm₂ x x).trans (by
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))

end

section
variable [UIdx]

lemma mass_le_solid {f : Fld E} (hf : Fine f) :
    mass 0 f ^ 2 ≤ mean (fun x => solid (f x) (f x)) := by
  have h := (hf.bi solid_bi hf).cd.continuous
  rw [mass_sq_zero, mean_eq h]
  exact integral_mono (hf.cd.continuous.norm.pow 2).integrableOn_Icc h.integrableOn_Icc
    fun _ => le_solid _

lemma solid_le_mass {f : Fld E} (hf : Fine f) :
    mean (fun x => solid (f x) (f x)) ≤ hardness E * mass 0 f ^ 2 := by
  have h := (hf.bi solid_bi hf).cd.continuous
  rw [mass_sq_zero, mean_eq h, ← integral_const_mul]
  exact integral_mono h.integrableOn_Icc
    ((hf.cd.continuous.norm.pow 2).integrableOn_Icc.const_mul _) fun _ => solid_le _

end

/-! ## The sampled coefficient -/

abbrev ear := samples Axis

namespace Sample

variable (s : Sample Axis)

def coeff [UIdx] (t : Bool) : Receiver (V 4) :=
  (hat s.idx t).gain s.scale

lemma coeff_eq [UIdx] (t : Bool) (f : Fld E) :
    s.coeff t f = s.scale • hat s.idx t f := rfl

/-- Frequency translations. -/
def shift (n : Hy Axis) := s.map (· + n)
def back (n : Hy Axis) := s.map (· - n)

lemma coeff_shift (n : Hy Axis) [UIdx] (t u : Bool) (f : Fld E) :
    s.coeff t (fun x => tone n u x • f x) =
      (twist (t && u) / 2) • (s.shift n).coeff (xor t u) f +
      (twist (!t && u) / 2) • (s.back n).coeff (xor t u) f := by
  simp only [coeff_eq, hat_shift]
  rw [smul_add, smul_comm s.scale, smul_comm s.scale]
  rfl

end Sample

lemma ear_shift (n : Hy Axis) : Tendsto (fun s => s.shift n) ear ear :=
  samples_map (j := (· + n)) (.of_forall fun h => add_left_injective _ h)

lemma ear_back (n : Hy Axis) : Tendsto (fun s => s.back n) ear ear :=
  samples_map (j := (· - n)) (.of_forall fun h => sub_left_injective h)

variable [Ready] {f : HF E} {g : HF F} {v : ℝ}

lemma coeff_size (hf : Sea v f) :
    ∀ᶠ s in ear, ∀ t, Size v (s.coeff t f) := by
  let d : Hy (Axis → ℝ) := fun k => ∑ t, solid (hat k t f) (hat k t f)
  have hn : Ev (∀ i, 0 ≤ d i) :=
    .of_forall fun _ => Finset.sum_nonneg fun _ _ => solid_nonneg _
  have hp : Ev (HasSum d (mean (fun x => solid (f x) (f x)))) :=
    filter_all _ => parseval ¡span solid_bi (¡hf.fine).cd.continuous (¡hf.fine).cd.continuous
  have hi : Size (v*2) (hardness E * mass 0 f ^ 2) := by
    simp only [sq]
    toll [Size.const (hardness E), show Size v (mass 0 f) from hf.est]
  have hd : Size (v*2) (∑' i, d i) :=
    size_less hi (hn.mono fun hh => tsum_nonneg hh) (filter_all _ => by
      rw [(¡hp).tsum_eq]; exact solid_le_mass ¡hf.fine)
  filter_upwards [samples_nonneg hn (hp.mono fun hh => hh.summable) hd] with s hs t

  apply Size.norm_iff.mp
  apply (size_sq_iff (.of_forall (norm_nonneg _))).mp
  refine size_less hs (.of_forall (sq_nonneg _)) (.of_forall ?_)
  intro
  rw [s.coeff_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left ((le_solid _).trans
    (Finset.single_le_sum (f := fun t => solid (hat s.idx t f) (hat s.idx t f))
      (fun _ _ => solid_nonneg _) (Finset.mem_univ t))) (sq_nonneg _)

lemma coeff_gain (hf : Gain Sea v f) :
    ∀ᶠ s in ear, ∀ t, Gain Size v (s.coeff t f) :=
  let ⟨c,hc,h⟩ := hf
  (coeff_size h).mono fun _ hs t => ⟨c,hc,hs t⟩

/-! ## Parseval transfers -/

variable {B : Hy (E → F → G)}

omit [Ready] [FiniteDimensional ℝ G] in
lemma coeff_pair [UIdx] {B : E → F → G}
    (h : IsBilinearMap ℝ B) (s : Sample Axis) (t : Bool)
    (f : Fld E) (g : Fld F) :
    (s.scale^2) • B (hat s.idx t f) (hat s.idx t g) =
      B (s.coeff t f) (s.coeff t g) := by
  simp only [s.coeff_eq]
  tollring [h]

omit [Ready] [FiniteDimensional ℝ G] in
lemma coeff_pairs [UIdx] {B : E → F → G}
    (h : IsBilinearMap ℝ B) (s : Sample Axis) (f : Fld E) (g : Fld F) :
    (s.scale^2) • ∑ t, B (hat s.idx t f) (hat s.idx t g) =
      ∑ t, B (s.coeff t f) (s.coeff t g) := by
  simp only [Finset.smul_sum, coeff_pair h]

lemma mean_gain (h : Ev (IsBilinearMap ℝ B)) (hf : Ev (Fine f)) (hg : Ev (Fine g))
    (hs : ∀ᶠ s in ear, ∀ t, Gain Size v (B (s.coeff t f) (s.coeff t g))) :
    Gain Size v (mean (fun x => B (f x) (g x))) := by
  refine samples_sum
    (filter_all _ => parseval ¡span ¡h (¡hf).cd.continuous (¡hg).cd.continuous) ?_
  filter_upwards [hs] with s hs
  refine gain_congr ?_ (filter_all _ => (coeff_pairs ¡h s f g).symm)
  simp only [Fintype.sum_bool]
  toll [hs false, hs true]

variable {Q : Hy (E → F → ℝ)}

lemma mean_favor (h : Ev (IsBilinearMap ℝ Q)) (hf : Ev (Fine f)) (hg : Ev (Fine g))
    (hs : ∀ᶠ s in ear, Favor (∑ t, Q (s.coeff t f) (s.coeff t g))) :
    Favor (mean (fun x => Q (f x) (g x))) :=
  samples_favor (filter_all _ => parseval ¡span ¡h (¡hf).cd.continuous (¡hg).cd.continuous)
    (hs.mono fun s h' => h'.congr (filter_all _ => (coeff_pairs ¡h s f g).symm))

lemma mean_balance (h : Ev (IsBilinearMap ℝ Q)) (hf : Ev (Fine f)) (hg : Ev (Fine g))
    (hx : Gain Size 0 (mean (fun x => Q (f x) (g x))))
    (hs : ∀ᶠ s in ear, Favor (∑ t, Q (s.coeff t f) (s.coeff t g))) :
    ∀ᶠ s in ear, Gain Size 0 (∑ t, Q (s.coeff t f) (s.coeff t g)) :=
  (samples_balance
    (filter_all _ => parseval ¡span ¡h (¡hf).cd.continuous (¡hg).cd.continuous) hx
    (hs.mono fun s h' => h'.congr (filter_all _ => (coeff_pairs ¡h s f g).symm))).mono
      fun s h' => gain_congr h' (filter_all _ => coeff_pairs ¡h s f g)

omit [Ready] [FiniteDimensional ℝ G] in
/-- Generic gain at each charge gives generic gain for their sum.
More than just summing, since the number of charges can be hyperfinite.
We invoke the converse transfer in `samples_hsum`. -/
lemma coeff_hsum {κ : Type} {u : Hy (Finset κ)} {a : Hy (κ → Fld F)}
    (h : Ev (IsBilinearMap ℝ B)) (hu : Size 0 (Nat.cast (R := ℝ) u.card)) (t : Bool)
    (hs : ∀ i : Hy κ, Ev (i ∈ u) →
      ∀ᶠ s in ear, Gain Size v (B (s.coeff t f) (s.coeff t (a i)))) :
    ∀ᶠ s in ear, Gain Size v (B (s.coeff t f) (s.coeff t (∑ i ∈ u, a i))) := by
  have h' := samples_hsum (a := fun i k => B (hat k t f) (hat k t (a i))) hu
    (fun i hi => (hs i hi).mono fun s hg =>
      gain_congr hg (filter_all _ => (coeff_pair ¡h s t f (a i)).symm))
  filter_upwards [h'] with s hg
  refine gain_congr hg ?_
  filter_upwards [h] with _ hb
  rw [← coeff_pair hb, Receiver.sum]
  exact congrArg _ (map_sum (hb.toLinearMap (hat s.idx t f)) _ _).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
