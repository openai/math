module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Symbols
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondBeatJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ

/-!
# Differencing to mixed order

Nine slots (zero/real/imaginary update for each of two probes): `Cube`.
Data fields on a cube in; two-wave jet out. Main relation: `Extract`.

Two layers:

* Make a `Table`. Input raw fields (strong + weak); take first and mixed
  differences (`Step.tab`). **Require** all tabulated fields have polynomial
  bounds locally (`Extract.exists_iff`); each entry then represents an
  element in `A`.
* Collapse to complex slots (`jam`): combine the two directions in
  each probe by adding i times the second slot to the first.
  The output is a jet with coefficients in `A`.

This process is multiplicative! By the bounds and negligible step,
differences in the raw fields are invisible in `A` *before division*
(`Step.restore`). Thus after division the finite product rule
becomes Leibniz in `A`; explicitly `Table.mul`. Extract jets
to transfer equations exactly up to mixed order.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

/-! ### The splitting into strong and weak parts also works on jets -/

@[expose] public section

open TrivSqZeroExt
open scoped DualNumber

variable {R : Type} [CommRing R] [Split R]

instance : Split R[ε] where
  pr := dMap pr
  pr_pr _ := ext (pr_pr _) (pr_pr _)

variable {ι : Type} {D : Diff ι R}

theorem Compatible.onDual (h : Compatible D) : Compatible D.onDual :=
  fun _ _ => ext (h ..) (h ..)

instance : Split (Jet R) := inferInstanceAs (Split (R[ε][ε]))

lemma Compatible.onJets (h : Compatible D) : Compatible D.onJets :=
  h.onDual.onDual

variable (c : Bool) (x : Jet R)

@[simp] theorem jb_pr : jb (pr x) = pr (jb x) := rfl
@[simp] theorem js_pr : js c (pr x) = pr (js c x) := by cases c <;> rfl
@[simp] theorem jc_pr : jc (pr x) = pr (jc x) := rfl

end

/-! ### Tables -/

open Filter Weak
open scoped Room Quick Accelerate

variable {E ι : Type} [Fintype ι] [Room E ι]
  {K : Scale} {S : Set E} {r s : Raw E} {a b : A K S}
  {p q : Cube (Raw E)} {t u : Cube (A K S)}
  {α β : Jet (A K S)}

public structure Step (K : Scale) where
  δ : ℋ ℝ
  ok : IsStep K δ

namespace Step

variable (l : Step K)

/-- Scale a field by the (negligible) step. -/
def shrink (r : Raw E) : Raw E :=
  ⟨fun y => l.δ • r.f y, fun y => l.δ • r.w y⟩

/-- One edge difference, computed in both slots of the raw field. -/
@[expose] public def diff (r s : Raw E) : Raw E :=
  ⟨fun y => l.δ⁻¹ • (s.f y - r.f y), fun y => l.δ⁻¹ • (s.w y - r.w y)⟩

def factor : Raw E := ⟨fun _ => (l.δ⁻¹ : ℝ), 0⟩

theorem diff_eq (r s : Raw E) : l.diff r s = l.factor * (s-r) := by
  apply Raw.ext
  · intros; rfl
  · intros; simp [diff, factor, Complex.real_smul]

theorem diff_add (r s t u : Raw E) : l.diff (r+t) (s+u) = l.diff r s + l.diff t u := by
  simp only [diff_eq]; ring

theorem diff_mul (r s t u : Raw E) :
    l.diff (r*t) (s*u) = l.diff r s * u + r * l.diff t u := by
  simp only [diff_eq]; ring

@[simp] theorem diff_self (r : Raw E) : l.diff r r = 0 := by rw [diff_eq, sub_self, mul_zero]

theorem diff_diff (r s t u : Raw E) :
    l.diff (l.diff r s) (l.diff t u) = l.diff (l.diff r t) (l.diff s u) := by
  simp only [diff_eq]; ring

def edge (p : Slot → Raw E) : Slot → Raw E
  | none => p none
  | some i => l.diff (p none) (p i)

public def tab (p : Cube (Raw E)) : Cube (Raw E) :=
  fun i j => l.edge (fun ii => l.edge (p ii) j) i

theorem tab_alt (p : Cube (Raw E)) (i j) :
    l.tab p i j = l.edge (fun jj => l.edge (fun ii => p ii jj) i) j := by
  cases i <;> cases j
  all_goals first | rfl | exact diff_diff ..

end Step

variable {l : Step K}

/-- Table relation: keep all real-direction differences in both fields. -/
def Table (l : Step K) (p : Cube (Raw E)) (t : Cube (A K S)) : Prop :=
  ∀ i j, Rep (l.tab p i j) (t i j)

theorem Stage.Rel.shrink (hr : Rep r a) (l : Step K) : Rep (l.shrink r) (0 : A K S) := by
  let d : ℋ ℂ := l.δ
  have hd : K.Negl d := fun m => (l.ok.negl m).mono_left (Ev.all (by simp [d]))
  have h : Shows (fun _ => d) (0 : A K S) :=
    Shows.zero_iff.mpr (Eventually.of_forall fun _ => Tiny.const hd)
  have g := h.rep.mul hr
  rw [zero_mul] at g
  have e : Raw.mk (fun _ => d) 0 * r = l.shrink r := by
    apply Raw.ext <;> intros <;> simp [d, Step.shrink, Complex.real_smul]
  rwa [e] at g

theorem Step.restore (hr : Rep r a) (hd : Rep (l.diff r s) b) : Rep s a := by
  have h := hr.add (hd.shrink l)
  rw [add_zero] at h
  refine h.congr (Eventually.of_forall fun U => ?_)
  evt [l.ok.positive] with hp
  constructor
  · intro x _
    simp [Step.shrink, Step.diff, hp.ne']
  · intro _ x _
    simp [Step.shrink, Step.diff, hp.ne']

theorem Step.rest {p : Slot → Raw E} {a : Slot → A K S}
    (h : ∀ i, Rep (l.edge p i) (a i)) (i) : Rep (p i) (a none) := by
  cases i with
  | none => exact h none
  | some i => exact Step.restore (l := l) (h none) (h (some i))

namespace Table

theorem vert (hp : Table l p t) (i j) : Rep (l.edge (p i) j) (t none j) :=
  Step.rest (p := fun ii => l.edge (p ii) j) (l := l) (fun ii => hp ii j) i

theorem hor (hp : Table l p t) (i j) : Rep (l.edge (fun ii => p ii j) i) (t i none) :=
  Step.rest (p := fun jj => l.edge (fun ii => p ii jj) i) (l := l)
    (fun jj => by rw [← l.tab_alt]; exact hp i jj) j

theorem corner (hp : Table l p t) (i j) : Rep (p i j) (t none none) :=
  Step.rest (hp.vert i) j

theorem add (hp : Table l p t) (hq : Table l q u) :
    Table l (fun i j => p i j + q i j) (fun i j => t i j + u i j) := by
  intro i j
  have h := (hp i j).add (hq i j)
  cases i <;> cases j <;> simp only [Step.tab, Step.edge, Step.diff_add]
  all_goals exact h

def product (t u : Cube (A K S)) : Cube (A K S)
  | none, none => t none none * u none none
  | none, some j => t none j * u none none + t none none * u none j
  | some i, none => t i none * u none none + t none none * u i none
  | some i, some j =>
    (t i j * u none none + t none j * u i none) +
    (t i none * u none j + t none none * u i j)

theorem mul (hp : Table l p t) (hq : Table l q u) :
    Table l (fun i j => p i j * q i j) (product t u) := by
  intro i j
  have h := hp none none
  cases i <;> cases j <;> simp only [Step.tab, Step.edge, Step.diff_mul, Step.diff_add, product]
  · exact h.mul (hq none none)
  · rename_i j
    exact ((hp none j).mul (hq.corner none j)).add (h.mul (hq none j))
  · rename_i i
    exact ((hp i none).mul (hq.corner i none)).add (h.mul (hq i none))
  · rename_i i j
    exact (((hp i j).mul (hq.corner i j)).add ((hp none j).mul (hq.hor i j))).add
      (((hp i none).mul (hq.vert i j)).add (h.mul (hq i j)))

end Table

theorem Step.tab_pair {F : Type} {q : Cube (Raw F)} (P : Raw E → Raw F → Prop) (l : Step K)
    (h : ∀ i j, P (p i j) (q i j))
    (step : ∀ {a b c d}, P a b → P c d → P (l.diff a c) (l.diff b d))
    (i j) : P (l.tab p i j) (l.tab q i j) := by
  have v (u) : P (l.edge (p u) j) (l.edge (q u) j) := by
    cases j
    · exact h u _
    · exact step (h _ _) (h _ _)
  cases i
  · exact v none
  · exact step (v _) (v _)

def Der (i : ι) (x : E) (f g : E → ℂ) :=
  DifferentiableAt ℝ f x ∧ g x = pd i f x

theorem Der.diff {i : ι} {x : E} {f g f' g' : E → ℂ}
    (h : Der i x f f') (k : Der i x g g') (c : ℝ) :
    Der i x (fun x => c • (g x - f x)) (fun x => c • (g' x - f' x)) := by
  refine ⟨(k.1.sub h.1).const_smul c, ?_⟩
  rw [pd_smul i (differentiableAt_const c) (k.1.fun_sub h.1), pd_sub i k.1 h.1,
    pd_const, zero_smul, zero_add, ← h.2, ← k.2]

theorem Table.d (hp : Table l p t) (k : ι) :
    Table l (fun i j => (p i j).d k) (fun i j => d k (t i j)) := by
  let q i j := (p i j).d k
  let P (a b : Raw E) := ∀ᶠ U in along S,
    Ev (∀ x ∈ U, Der k x a.f b.f ∧ ∀ [Tick], Der k x a.w b.w)
  have h i j : P (p i j) (q i j) :=
    (hp.corner i j).diff.mono fun _ h => h.mono fun h x hx =>
      ⟨⟨(h x hx).1, rfl⟩, ⟨(h x hx).2, rfl⟩⟩
  intro i j
  have g := l.tab_pair P h (fun ha hc =>
    (ha.and hc).mono fun _ ⟨ha, hc⟩ => (ha.and hc).mono fun ⟨ha, hc⟩ x hx =>
      ⟨Der.diff (ha x hx).1 (hc x hx).1 _, Der.diff (ha x hx).2 (hc x hx).2 _⟩) i j
  exact ((hp i j).d k).congr (g.mono fun _ h => h.mono fun h =>
    ⟨fun x hx => (h x hx).1.2, fun hx => (h _ hx).2.2⟩)

theorem Table.congr (hp : Table l p t) (h : ∀ i j, Agrees S (p i j) (q i j)) : Table l q t :=
  fun i j => (hp i j).agree (l.tab_pair (Agrees S) h (by
    intro a b c d ha hc
    filter_upwards [ha, hc] with U ha hc
    evt [ha, hc]
    constructor
    · intro x hx
      simp only [Step.diff, ha.1 hx, hc.1 hx]
    · intro x hx
      let := Axes.finiteDimensional (E := E)
      exact ((hc.2 x hx).sub (ha.2 x hx)).smul (Eventually.of_forall fun _ => CAt.const _)) i j)

def base (a : A K S) : Cube (A K S)
  | none, none => a
  | _, _ => 0

theorem table_base (hr : Rep r a) (l : Step K) : Table l (fun _ _ => r) (base a) := by
  intro i j
  cases i <;> cases j <;> simp only [Step.tab, Step.edge, Step.diff_self, base]
  · exact hr
  all_goals exact Stage.Rel.zero

/-! ### Collapse into complex slots -/

public def eye : A K S := embed K S (.const Complex.I)

public theorem shows_eye : Shows (fun _ => Complex.I) (eye : A K S) :=
  Shows.mk (Eventually.of_forall fun _ => .const₀ _)

@[simp] theorem d_eye (i : ι) : d i (eye : A K S) = 0 :=
  (shows_eye.d i).eqOn Shows.zero (Eventually.of_forall fun _ => Ev.all (fun _ => pd_const ..))

def blend (f : Bool → A K S) : A K S := f false + eye * f true

def jam (t : Cube (A K S)) : Jet (A K S) :=
  Jet.of (t none none)
    (fun c => blend (if c then fun j => t none j else fun i => t i none))
    (blend fun i => blend fun j => t i j)

lemma ext4 {R : Type} [CommRing R] {x y : Jet R}
    (h : jb x = jb y) (h₀ : js false x = js false y)
    (h₁ : js true x = js true y) (h₂ : jc x = jc y) :
    x = y :=
  jet_ext h (Bool.rec h₀ h₁) h₂

theorem jam_add (t u : Cube (A K S)) :
    jam (fun i j => t i j + u i j) = jam t + jam u := by
  apply ext4 <;>
    simp only [jam, blend, map_add, jb_of, js_of, jc_of, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem jam_product (t u : Cube (A K S)) :
    jam (Table.product t u) = jam t * jam u := by
  apply ext4 <;>
    simp only [jam, blend, map_mul, js_mul, jc_mul, jb_of, js_of, jc_of,
      Bool.false_eq_true, ↓reduceIte, Table.product] <;> ring

theorem jam_d (t : Cube (A K S)) (k : ι) :
    jam (fun i j => d k (t i j)) = d.onJets k (jam t) := by
  apply ext4 <;> simp [jam, blend, Diff.add, Diff.mul]

public section

/-- Cube of raw fields represents a jet by taking differences at step l.
See `Extract.left`, `right`, `beat` and `corner` for how to read off the slots. -/
def Extract (l : Step K) (p : Cube (Raw E)) (α : Jet (A K S)) : Prop :=
  ∃ t, Table l p t ∧ jam t = α

namespace Extract

theorem unique (hp : Extract l p α) (hq : Extract l p β) : α = β := by
  obtain ⟨t, hp, rfl⟩ := hp
  obtain ⟨u, hq, rfl⟩ := hq
  exact congrArg jam (funext fun i => funext fun j => (hp i j).unique (hq i j))

theorem add (hp : Extract l p α) (hq : Extract l q β) :
    Extract l (fun i j => p i j + q i j) (α+β) :=
  let ⟨_, hp, he⟩ := hp; let ⟨_, hq, hf⟩ := hq
  ⟨_, hp.add hq, by rw [jam_add, he, hf]⟩

theorem mul (hp : Extract l p α) (hq : Extract l q β) :
    Extract l (fun i j => p i j * q i j) (α*β) :=
  let ⟨_, hp, he⟩ := hp; let ⟨_, hq, hf⟩ := hq
  ⟨_, hp.mul hq, by rw [jam_product, he, hf]⟩

theorem d (hp : Extract l p α) (k : ι) :
    Extract l (fun i j => (p i j).d k) (d.onJets k α) :=
  let ⟨_, hp, he⟩ := hp
  ⟨_, hp.d k, by rw [jam_d, he]⟩

theorem corner (hp : Extract l p α) (i j) : Rep (p i j) (jb α) := by
  obtain ⟨t, hp, rfl⟩ := hp
  exact hp.corner i j

theorem congr (hp : Extract l p α) (h : ∀ i j, Agrees S (p i j) (q i j)) :
    Extract l q α :=
  let ⟨_, hp, e⟩ := hp
  ⟨_, hp.congr h, e⟩

theorem const (hr : Rep r a) : Extract l (fun _ _ => r) (jin a) :=
  ⟨_, table_base hr _, by apply ext4 <;> simp [jam, base, blend]⟩

theorem zero : Extract l (fun _ _ => 0) (0 : Jet (A K S)) := const Stage.Rel.zero

theorem rat (x) :
    Extract l (fun _ _ => algebraMap ℚ _ x) (algebraMap ℚ (Jet (A K S)) x) :=
  const (Stage.Rel.rat _)

theorem exists_iff :
    (∃ α : Jet (A K S), Extract l p α) ↔ ∀ i j, Good K S (l.tab p i j) :=
  ⟨fun ⟨_, _, h, _⟩ i j => (h i j).good, fun h => ⟨_, _, fun i j => (h i j).rep, rfl⟩⟩

end Extract

theorem Extract.map {F κ : Type} [Fintype κ] [Room F κ] {T : Set F}
    (hp : Extract l p α)
    (f : A K S →+* A K T) (L : Raw E → Raw F)
    (he : f eye = eye) (hd : ∀ r s, L (l.diff r s) = l.diff (L r) (L s))
    (hm : ∀ ⦃r a⦄, Rep r a → Rep (L r) (f a)) :
    Extract l (fun i j => L (p i j)) (jmap f α) := by
  let q i j := L (p i j)
  have h i j : L (l.tab p i j) = l.tab q i j :=
    l.tab_pair (fun r s => L r = s) (fun _ _ => rfl) (fun h g => by rw [hd, h, g]) i j
  obtain ⟨t, hp, rfl⟩ := hp
  refine ⟨fun i j => f (t i j), fun i j => ?_, ?_⟩
  · change Rep (l.tab q i j) _
    rw [← h]
    exact hm (hp i j)
  · apply ext4 <;> simp [jam, blend, he]

theorem Extract.res (hp : Extract l p α) {T : Set E} (h : T ⊆ S) :
    Extract l p (jmap (res h) α) :=
  hp.map _ id ((shows_eye.res _).unique shows_eye) (fun _ _ => rfl) (fun _ _ g => g.res h)

theorem Extract.project (hp : Extract l p α) :
    Extract l (fun i j => pr (p i j)) (pr α) := by
  apply hp.map pr pr shows_eye.fixed _ (fun _ _ g => g.project)
  intro r s
  apply Raw.ext
  · intros; rfl
  · intros; simp [Step.diff]

theorem Extract.neg (hp : Extract l p α) : Extract l (fun i j => -p i j) (-α) := by
  simpa using (Extract.rat (-1)).mul hp

private theorem blend_rep {f g : ℋ (E → ℂ)} {u v : ℋ (𝒲 (E → ℂ))}
    (hr : Rep ⟨f, u⟩ a) (hs : Rep ⟨g, v⟩ b) :
    Rep ⟨f + Complex.I • g, u + Complex.I • v⟩ (a + eye * b) := by
  have h := hr.add (shows_eye.rep.mul hs)
  have e : Raw.mk f u + Raw.mk (fun _ => Complex.I) 0 * Raw.mk g v =
      ⟨f + Complex.I • g, u + Complex.I • v⟩ := by
    apply Raw.ext <;> intros <;> simp
  rwa [e] at h

theorem Extract.left (hp : Extract l p α) : Rep
    ⟨Cube.left l.δ (fun i j => (p i j).f), Cube.left l.δ (fun i j => (p i j).w)⟩
    (js false α) := by
  obtain ⟨_, hp, rfl⟩ := hp
  exact blend_rep (hp false none) (hp true none)

theorem Extract.right (hp : Extract l p α) : Rep
    ⟨Cube.right l.δ (fun i j => (p i j).f), Cube.right l.δ (fun i j => (p i j).w)⟩
    (js true α) := by
  obtain ⟨_, hp, rfl⟩ := hp
  exact blend_rep (hp none false) (hp none true)

theorem Step.tab_eq (p : Cube (Raw E)) (i j) :
    l.tab p i j =
      ⟨Cube.diff l.δ (fun i j => (p i j).f) i j, Cube.diff l.δ (fun i j => (p i j).w) i j⟩ := by
  cases i <;> cases j <;> rfl

theorem Extract.beat (hp : Extract l p α) : Rep
    ⟨Cube.beat l.δ (fun i j => (p i j).f), Cube.beat l.δ (fun i j => (p i j).w)⟩
    (jc α) := by
  obtain ⟨_, hp, rfl⟩ := hp
  simp only [Table, Step.tab_eq] at hp
  simp only [Cube.beat_eq, jam, jc_of, blend]
  exact blend_rep (blend_rep (hp false false) (hp false true))
    (blend_rep (hp true false) (hp true true))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
