module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Base
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Local calculus in one parameter (also with spectators)

`dot f t` is the first derivative; `coeff n f t` is the Taylor coefficient. We call
`t` "time", even when it's e.g. a family parameter instead. For a family `f t x` of
scalar fields, joint smoothness is `niceJoint f t x`; `hoodJoint t x` lets us express
local statements in the combined variables.

This file also defines `Cal.Jac`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal

set_option autoImplicit false

@[expose] public section

open Filter

variable {F E : Type}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {α β : Type}

section Defs

def Jac [Spots F E] (f : (ι → F) → α → E) (x : ι → F) : Matrix α ι E :=
  Matrix.of fun i j => D j (fun y => f y i) x

/-- Neighborhood filter for one parameter. -/
def hoodAt [Streets F] (t : F) : Filter F :=
  (hood (fun _ : Unit => t)).map (fun s => s ())

/-- Smooth near `t` (one parameter). -/
def niceAt [Spots F E] (f : F → E) (t : F) : Prop :=
  nice (fun s : Unit → F => f (s ())) (fun _ => t)

/-- Derivative in one parameter. -/
def dot [Spots F E] (f : F → E) (t : F) : E :=
  D () (fun s => f (s ())) (fun _ => t)

/-- Taylor coefficient (with the factorial). -/
def coeff [Spots F E] [Field E] (n : ℕ) (f : F → E) (t : F) : E :=
  dot^[n] f t / n.factorial

abbrev niceAtV [Spots F E] (f : F → α → E) (t : F) : Prop :=
  ∀ i, niceAt (fun s => f s i) t

abbrev niceAtM [Spots F E] (f : F → Matrix α β E) (t : F) : Prop :=
  ∀ i j, niceAt (fun s => f s i j) t

def dotV [Spots F E] (f : F → α → E) (t : F) : α → E :=
  fun i => dot (fun s => f s i) t

def dotM [Spots F E] (f : F → Matrix α β E) (t : F) : Matrix α β E :=
  Matrix.of fun i j => dot (fun s => f s i j) t

def coeffV [Spots F E] [Field E] (n : ℕ) (f : F → α → E) (t : F) : α → E :=
  fun i => coeff n (fun s => f s i) t

def coeffM [Spots F E] [Field E] (n : ℕ) (f : F → Matrix α β E) (t : F) : Matrix α β E :=
  Matrix.of fun i j => coeff n (fun s => f s i j) t

omit [Fintype ι] [DecidableEq ι] in
/-- Combine time `t` with a position `x`. -/
def stamp (t : F) (x : ι → F) : Option ι → F :=
  fun i => i.elim t x

omit [Fintype ι] [DecidableEq ι] in
def rest (u : Option ι → F) : ι → F :=
  fun i => u (some i)

def joint (f : F → (ι → F) → E) (u : Option ι → F) : E :=
  f (u none) (rest u)

/-- Neighborhood filter in the joint variables. -/
def hoodJoint [Streets F] (t : F) (x : ι → F) : Filter (F × (ι → F)) :=
  (hood (stamp t x)).map (fun u => (u none, rest u))

/-- Joint smoothness near `(t,x)`. -/
def niceJoint [Spots F E] (f : F → (ι → F) → E) (t : F) (x : ι → F) : Prop :=
  nice (joint f) (stamp t x)

abbrev niceJointV [Spots F E] (f : F → (ι → F) → α → E) (t : F) (x : ι → F) : Prop :=
  ∀ i, niceJoint (fun s y => f s y i) t x

abbrev niceJointM [Spots F E] (f : F → (ι → F) → Matrix α β E) (t : F) (x : ι → F) :
    Prop :=
  ∀ i j, niceJoint (fun s y => f s y i j) t x

end Defs

variable {t : F} {x : ι → F}

omit [Fintype ι] [DecidableEq ι] in
theorem stamp_rest (u : Option ι → F) : stamp (u none) (rest u) = u := by
  funext i
  cases i <;> rfl

section

variable [Field E] [Spots F E]

theorem coeff_zero (f : F → E) (t : F) : coeff 0 f t = f t := by
  simp [coeff]

theorem coeff_one (f : F → E) (t : F) : coeff 1 f t = dot f t := by
  simp [coeff]

theorem coeff_succ (n : ℕ) (f : F → E) (t : F) :
    coeff (n + 1) f t = coeff n (dot f) t / (n + 1 : E) := by
  rw [coeff, Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, coeff, div_div, mul_comm]

end

variable [Field F] [Field E] [Algebra F E]
  [Streets F] [Spots F F] [Spots F E] [Laws F E]

theorem niceV.jac {f : (ι → F) → α → E} (hf : niceV f x) : niceM (Jac f) x :=
  fun i j => (hf i).diff j

omit [Field E] [Algebra F E] [Spots F E] [Laws F E] in
theorem Jac_comp [Laws F F] {f : (κ → F) → α → F} {g : (ι → F) → κ → F}
    (hf : niceV f (g x)) (hg : niceV g x) :
    Jac (fun y => f (g y)) x = Jac f (g x) * Jac g x := by
  ext i j
  simp only [Jac, Matrix.mul_apply, Matrix.of_apply]
  rw [D_comp (hf i) hg]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

section One

variable {f g : F → E}

omit [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Laws F E] in
theorem niceAt.toNice (hf : niceAt f t) :
    nice (fun s : Unit → F => f (s ())) (fun _ => t) := hf

theorem niceAt.congr (hf : niceAt f t) (h : f =ᶠ[hoodAt t] g) : niceAt g t :=
  hf.toNice.congr h

theorem dot_congr (hf : niceAt f t) (h : f =ᶠ[hoodAt t] g) :
    dot f t = dot g t :=
  D_congr hf.toNice h _

theorem niceAt.eventually (hf : niceAt f t) :
    ∀ᶠ s in hoodAt t, niceAt f s :=
  hf.toNice.eventually

theorem niceAt.eventually_ne (hf : niceAt f t) (h : f t ≠ 0) :
    ∀ᶠ s in hoodAt t, f s ≠ 0 :=
  hf.toNice.eventually_ne h

theorem niceAt.diff (hf : niceAt f t) : niceAt (dot f) t :=
  hf.toNice.diff ()

theorem niceAt.const (c : E) : niceAt (fun _ => c) t :=
  nice_const c

theorem dot_const (c : E) : dot (fun _ => c) t = 0 :=
  D_const (x := fun _ => t) () c

theorem niceAt.add (hf : niceAt f t) (hg : niceAt g t) :
    niceAt (fun s => f s + g s) t :=
  hf.toNice.add hg.toNice

theorem dot_add (hf : niceAt f t) (hg : niceAt g t) :
    dot (fun s => f s + g s) t = dot f t + dot g t :=
  D_add hf.toNice hg.toNice ()

theorem niceAt.sub (hf : niceAt f t) (hg : niceAt g t) :
    niceAt (fun s => f s - g s) t :=
  hf.toNice.sub hg.toNice

theorem dot_sub (hf : niceAt f t) (hg : niceAt g t) :
    dot (fun s => f s - g s) t = dot f t - dot g t :=
  D_sub hf.toNice hg.toNice ()

theorem niceAt.neg (hf : niceAt f t) :
    niceAt (fun s => -f s) t :=
  hf.toNice.neg

theorem dot_neg (hf : niceAt f t) :
    dot (fun s => -f s) t = -dot f t :=
  D_neg hf.toNice ()

theorem niceAt.mul (hf : niceAt f t) (hg : niceAt g t) :
    niceAt (fun s => f s * g s) t :=
  hf.toNice.mul hg.toNice

theorem dot_mul (hf : niceAt f t) (hg : niceAt g t) :
    dot (fun s => f s * g s) t = dot f t * g t + f t * dot g t :=
  D_mul hf.toNice hg.toNice ()

theorem niceAt.pow (hf : niceAt f t) (n : ℕ) :
    niceAt (fun s => f s ^ n) t :=
  hf.toNice.pow n

theorem dot_pow (hf : niceAt f t) (n : ℕ) :
    dot (fun s => f s ^ n) t = n * f t ^ (n - 1) * dot f t :=
  D_pow hf.toNice n ()

theorem niceAt.inv (hf : niceAt f t) (h : f t ≠ 0) :
    niceAt (fun s => (f s)⁻¹) t :=
  hf.toNice.inv h

theorem dot_inv (hf : niceAt f t) (h : f t ≠ 0) :
    dot (fun s => (f s)⁻¹) t = -dot f t / f t ^ 2 :=
  D_inv hf.toNice h ()

theorem niceAt.div (hf : niceAt f t) (hg : niceAt g t) (h : g t ≠ 0) :
    niceAt (fun s => f s / g s) t :=
  hf.toNice.div hg.toNice h

theorem dot_div (hf : niceAt f t) (hg : niceAt g t) (h : g t ≠ 0) :
    dot (fun s => f s / g s) t = (dot f t * g t - f t * dot g t) / g t ^ 2 :=
  D_div hf.toNice hg.toNice h ()

theorem niceAt.smul {a : F → F} (ha : niceAt a t) (hf : niceAt f t) :
    niceAt (fun s => a s • f s) t :=
  ha.toNice.smul hf.toNice

theorem dot_smul {a : F → F} (ha : niceAt a t) (hf : niceAt f t) :
    dot (fun s => a s • f s) t = dot a t • f t + a t • dot f t :=
  D_smul ha.toNice hf.toNice ()

theorem niceAt_sum {s : Finset α} {u : F → α → E}
    (h : ∀ i, niceAt (fun s => u s i) t) :
    niceAt (fun r => ∑ i ∈ s, u r i) t :=
  nice_sum (f := fun r => u (r ())) h

theorem dot_sum {s : Finset α} {u : F → α → E}
    (h : ∀ i, niceAt (fun s => u s i) t) :
    dot (fun r => ∑ i ∈ s, u r i) t = ∑ i ∈ s, dot (fun r => u r i) t :=
  D_sum (f := fun r => u (r ())) h ()

theorem Spots.nice.compAt {f : (ι → F) → E} {g : F → ι → F}
    (hf : nice f (g t)) (hg : niceAtV g t) :
    niceAt (fun s => f (g s)) t :=
  hf.comp (g := fun s => g (s ())) hg

theorem dot_compV {f : (ι → F) → E} {g : F → ι → F}
    (hf : nice f (g t)) (hg : niceAtV g t) :
    dot (fun s => f (g s)) t = ∑ j, dot (fun s => g s j) t • D j f (g t) :=
  D_comp (g := fun s => g (s ())) hf hg ()

theorem niceAt.comp_spatial {g : (ι → F) → F} (hf : niceAt f (g x)) (hg : nice g x) :
    nice (fun y => f (g y)) x :=
  hf.toNice.comp (g := fun y _ => g y) (fun _ => hg)

theorem D_comp_scalar {g : (ι → F) → F} (hf : niceAt f (g x)) (hg : nice g x) (i : ι) :
    D i (fun y => f (g y)) x = D i g x • dot f (g x) := by
  simpa only [dot, Fintype.sum_unique] using
    D_comp (x := x) (g := fun y _ => g y) hf.toNice (fun _ => hg) i

theorem niceAt.comp {g : F → F} (hf : niceAt f (g t)) (hg : niceAt g t) :
    niceAt (fun s => f (g s)) t :=
  niceAt.comp_spatial hf hg.toNice

theorem dot_comp {g : F → F} (hf : niceAt f (g t)) (hg : niceAt g t) :
    dot (fun s => f (g s)) t = dot g t • dot f (g t) :=
  D_comp_scalar hf hg.toNice ()

end One

section Domain

omit [Field E] [Algebra F E] [Spots F E] [Laws F E]

omit [Fintype ι] [DecidableEq ι] [Field F] [Streets F] in
theorem niceV.stamp {a : (κ → F) → F} {b : (κ → F) → ι → F} {p : κ → F}
    (ha : nice a p) (hb : niceV b p) :
    niceV (fun y => stamp (a y) (b y)) p := by
  rintro (_ | i)
  · exact ha
  · exact hb i

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem niceAt.id : niceAt (fun s => s) t :=
  nice_proj ()

theorem dot_id : dot (fun s => s) t = 1 := by simp [dot, D_proj]

theorem hoodAt_self {p : F → Prop} (h : ∀ᶠ s in hoodAt t, p s) : p t :=
  hood_self (x := fun _ : Unit => t) (p := fun s => p (s ())) h

theorem hoodAt_hoodAt {p : F → Prop} (h : ∀ᶠ s in hoodAt t, p s) :
    ∀ᶠ s in hoodAt t, ∀ᶠ u in hoodAt s, p u :=
  hood_hood (x := fun _ : Unit => t) (p := fun s => p (s ())) h

theorem Spots.nice.tendsto {f : (ι → F) → F} (hf : nice f x) :
    Tendsto f (hood x) (hoodAt (f x)) :=
  tendsto_map.comp (tendsto_hood (f := fun y _ => f y) fun _ : Unit => hf)

theorem niceAtV.tendsto {f : F → ι → F} (hf : niceAtV f t) :
    Tendsto f (hoodAt t) (hood (f t)) :=
  tendsto_map'_iff.mpr (tendsto_hood (f := fun s => f (s ())) hf)

theorem niceAt.tendsto {f : F → F} (hf : niceAt f t) :
    Tendsto f (hoodAt t) (hoodAt (f t)) :=
  tendsto_map'_iff.mpr hf.toNice.tendsto

theorem hoodJoint_self {p : F × (ι → F) → Prop}
    (h : ∀ᶠ v in hoodJoint t x, p v) :
    p (t, x) :=
  hood_self (x := stamp t x) (p := fun u => p (u none, rest u)) h

theorem hoodJoint_hoodJoint {p : F × (ι → F) → Prop}
    (h : ∀ᶠ v in hoodJoint t x, p v) :
    ∀ᶠ v in hoodJoint t x, ∀ᶠ w in hoodJoint v.1 v.2, p w := by
  simp only [hoodJoint, eventually_map, stamp_rest] at h ⊢
  exact hood_hood h

theorem hoodJoint_fst :
    Tendsto Prod.fst (hoodJoint t x) (hoodAt t) :=
  tendsto_map'_iff.mpr (nice_proj none).tendsto

theorem hoodJoint_snd :
    Tendsto Prod.snd (hoodJoint t x) (hood x) :=
  tendsto_map'_iff.mpr (tendsto_hood (f := rest) fun i => nice_proj (some i))

theorem tendsto_hoodJoint {a : (κ → F) → F} {b : (κ → F) → ι → F} {p : κ → F}
    (ha : nice a p) (hb : niceV b p) :
    Tendsto (fun y => (a y, b y)) (hood p) (hoodJoint (a p) (b p)) :=
  tendsto_map.comp (tendsto_hood (niceV.stamp ha hb))

variable [Laws F F]

theorem nice_stamp_left :
    niceV (stamp t) x :=
  niceV.stamp (nice_const t) (b := id) (fun i => nice_proj i)

omit [Fintype ι] [DecidableEq ι] in
theorem nice_stamp_right :
    niceAtV (fun s => stamp s x) t :=
  niceV.stamp (nice_proj ()) (niceV.const x)

theorem hoodJoint_time :
    Tendsto (fun s => (s, x)) (hoodAt t) (hoodJoint t x) :=
  tendsto_map'_iff.mpr (tendsto_hoodJoint (nice_proj ()) (niceV.const x))

theorem hoodJoint_space :
    Tendsto (fun y => (t, y)) (hood x) (hoodJoint t x) :=
  tendsto_hoodJoint (nice_const t) (b := id) (fun i => nice_proj i)

end Domain

variable {f g : F → (ι → F) → E}

omit [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Laws F E] in
theorem niceJoint.toNice (hf : niceJoint f t x) : nice (joint f) (stamp t x) := hf

theorem niceJoint.congr (hf : niceJoint f t x)
    (h : ∀ᶠ v in hoodJoint t x, f v.1 v.2 = g v.1 v.2) :
    niceJoint g t x :=
  hf.toNice.congr h

theorem niceJoint.eventually (hf : niceJoint f t x) :
    ∀ᶠ v in hoodJoint t x, niceJoint f v.1 v.2 := by
  simp only [hoodJoint, eventually_map, niceJoint, stamp_rest]
  exact hf.toNice.eventually

theorem niceJoint.const (c : E) : niceJoint (fun _ _ => c) t x :=
  nice_const c

theorem niceJoint.add (hf : niceJoint f t x) (hg : niceJoint g t x) :
    niceJoint (fun s y => f s y + g s y) t x :=
  hf.toNice.add hg.toNice

theorem niceJoint.sub (hf : niceJoint f t x) (hg : niceJoint g t x) :
    niceJoint (fun s y => f s y - g s y) t x :=
  hf.toNice.sub hg.toNice

theorem niceJoint.neg (hf : niceJoint f t x) :
    niceJoint (fun s y => -f s y) t x :=
  hf.toNice.neg

theorem niceJoint.mul (hf : niceJoint f t x) (hg : niceJoint g t x) :
    niceJoint (fun s y => f s y * g s y) t x :=
  hf.toNice.mul hg.toNice

theorem niceJoint.pow (hf : niceJoint f t x) (n : ℕ) :
    niceJoint (fun s y => f s y ^ n) t x :=
  hf.toNice.pow n

theorem niceJoint.inv (hf : niceJoint f t x) (h : f t x ≠ 0) :
    niceJoint (fun s y => (f s y)⁻¹) t x :=
  hf.toNice.inv h

theorem niceJoint.div (hf : niceJoint f t x) (hg : niceJoint g t x) (h : g t x ≠ 0) :
    niceJoint (fun s y => f s y / g s y) t x :=
  hf.toNice.div hg.toNice h

theorem niceJoint.smul {a : F → (ι → F) → F} (ha : niceJoint a t x) (hf : niceJoint f t x) :
    niceJoint (fun s y => a s y • f s y) t x :=
  ha.toNice.smul hf.toNice

theorem niceJoint_sum {s : Finset α} {u : F → (ι → F) → α → E}
    (h : ∀ i, niceJoint (fun s y => u s y i) t x) :
    niceJoint (fun r y => ∑ i ∈ s, u r y i) t x :=
  nice_sum (f := joint u) h

theorem niceJoint.comp_spatial
    {a : (κ → F) → F} {b : (κ → F) → ι → F} {p : κ → F}
    (hf : niceJoint f (a p) (b p)) (ha : nice a p) (hb : niceV b p) :
    nice (fun y => f (a y) (b y)) p :=
  hf.toNice.comp (g := fun y => stamp (a y) (b y)) (niceV.stamp ha hb)

theorem niceJoint.comp
    {a : F → (κ → F) → F} {b : F → (κ → F) → ι → F} {p : κ → F}
    (hf : niceJoint f (a t p) (b t p)) (ha : niceJoint a t p) (hb : niceJointV b t p) :
    niceJoint (fun s y => f (a s y) (b s y)) t p :=
  hf.comp_spatial (a := joint a) (b := joint b) ha hb

theorem Spots.nice.compJoint {f : (κ → F) → E} {g : F → (ι → F) → κ → F}
    (hf : nice f (g t x)) (hg : niceJointV g t x) :
    niceJoint (fun s y => f (g s y)) t x :=
  hf.comp (g := joint g) hg

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem Spots.nice.toJoint {f : (ι → F) → E} (hf : nice f x) :
    niceJoint (fun _ => f) t x :=
  hf.comp (g := rest) (fun i => nice_proj (some i))

theorem niceAt.toJoint {f : F → E} (hf : niceAt f t) :
    niceJoint (fun s _ => f s) t x :=
  hf.comp_spatial (g := fun u => u none) (nice_proj none)

variable [Laws F F]

theorem niceJoint.space (hf : niceJoint f t x) : nice (f t) x :=
  hf.toNice.comp (g := stamp t) nice_stamp_left

theorem niceJoint.time (hf : niceJoint f t x) : niceAt (fun s => f s x) t :=
  hf.toNice.compAt (g := fun s => stamp s x) nice_stamp_right

theorem D_joint (hf : niceJoint f t x) (i : ι) :
    D i (f t) x = D (some i) (joint f) (stamp t x) := by
  change D i (fun y => joint f (stamp t y)) x = _
  rw [D_comp (g := stamp t) hf.toNice nice_stamp_left, Fintype.sum_option]
  simp [stamp, D_const, D_proj, ite_smul]

theorem dot_joint (hf : niceJoint f t x) :
    dot (fun s => f s x) t = D none (joint f) (stamp t x) := by
  change dot (fun s => joint f (stamp s x)) t = _
  rw [dot_compV (g := fun s => stamp s x) hf.toNice nice_stamp_right, Fintype.sum_option]
  simp [stamp, dot_const, dot_id]

private theorem joint_diff (hf : niceJoint f t x) (i : ι) :
    D (some i) (joint f) =ᶠ[hood (stamp t x)] joint (fun s => D i (f s)) := by
  have h := hf.eventually
  rw [hoodJoint, eventually_map] at h
  refine h.mono fun u hu => ?_
  simpa only [joint, stamp_rest] using (D_joint hu i).symm

private theorem joint_dot (hf : niceJoint f t x) :
    D none (joint f) =ᶠ[hood (stamp t x)] joint (fun s y => dot (fun r => f r y) s) := by
  have h := hf.eventually
  rw [hoodJoint, eventually_map] at h
  refine h.mono fun u hu => ?_
  simpa only [joint, stamp_rest] using (dot_joint hu).symm

theorem niceJoint.diff (hf : niceJoint f t x) (i : ι) :
    niceJoint (fun s => D i (f s)) t x :=
  (hf.toNice.diff (some i)).congr (joint_diff hf i)

theorem niceJoint.diffTime (hf : niceJoint f t x) :
    niceJoint (fun s y => dot (fun r => f r y) s) t x :=
  (hf.toNice.diff none).congr (joint_dot hf)

theorem dot_D (hf : niceJoint f t x) (i : ι) :
    dot (fun s => D i (f s) x) t = D i (fun y => dot (fun s => f s y) t) x := by
  rw [dot_joint (hf.diff i), D_joint hf.diffTime,
    ← D_congr (hf.toNice.diff _) (joint_diff hf i),
    ← D_congr (hf.toNice.diff _) (joint_dot hf),
    D_comm hf.toNice]

section

variable {f : F → (ι → F) → α → E}

theorem niceJointV.space (hf : niceJointV f t x) : niceV (f t) x :=
  fun i => (hf i).space

theorem niceJointV.time (hf : niceJointV f t x) : niceAtV (fun s => f s x) t :=
  fun i => (hf i).time

theorem niceJointV.diffTime (hf : niceJointV f t x) :
    niceJointV (fun s y => dotV (fun r => f r y) s) t x :=
  fun i => (hf i).diffTime

omit [Laws F F]

theorem niceV.toJoint {f : (ι → F) → α → E} (hf : niceV f x) :
    niceJointV (fun _ => f) t x :=
  fun i => (hf i).toJoint

theorem niceAtV.toJoint {f : F → α → E} (hf : niceAtV f t) :
    niceJointV (fun s _ => f s) t x :=
  fun i => (hf i).toJoint

omit [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem niceJointV.eventually [Finite α] (hf : niceJointV f t x) :
    ∀ᶠ v in hoodJoint t x, niceJointV f v.1 v.2 := by
  simpa only [niceJointV, eventually_all] using (fun i => (hf i).eventually)

end

section

variable {f : F → (ι → F) → Matrix α β E}

theorem niceJointM.space (hf : niceJointM f t x) : niceM (f t) x :=
  fun i j => (hf i j).space

theorem niceJointM.time (hf : niceJointM f t x) : niceAtM (fun s => f s x) t :=
  fun i j => (hf i j).time

theorem niceJointM.diffTime (hf : niceJointM f t x) :
    niceJointM (fun s y => dotM (fun r => f r y) s) t x :=
  fun i j => (hf i j).diffTime

omit [Laws F F]

theorem niceM.toJoint {f : (ι → F) → Matrix α β E} (hf : niceM f x) :
    niceJointM (fun _ => f) t x :=
  fun i j => (hf i j).toJoint

theorem niceAtM.toJoint {f : F → Matrix α β E} (hf : niceAtM f t) :
    niceJointM (fun s _ => f s) t x :=
  fun i j => (hf i j).toJoint

omit [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem niceJointM.eventually [Finite α] [Finite β] (hf : niceJointM f t x) :
    ∀ᶠ v in hoodJoint t x, niceJointM f v.1 v.2 := by
  simpa only [niceJointM, eventually_all] using (fun i j => (hf i j).eventually)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal
