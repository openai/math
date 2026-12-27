module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.External
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

/-!
# Contact geometry, pages and tags

The open halfspace convention is for *positive* signals
(zero constant coefficient). Algorithms with constants will
set their frequency to the origin and use closed facets there.
-/

section

variable (w v x y : Plane d) (c : ℝ)

theorem dot_symm : dot w v = dot v w := by
  simp only [dot, mul_comm]

@[simp] theorem zero_dot : dot 0 x = 0 := by simp [dot]
@[simp] theorem add_dot : dot (w + v) x = dot w x + dot v x := by
  simp [dot, add_mul, Finset.sum_add_distrib]; ring
@[simp] theorem smul_dot : dot (c • w) x = c * dot w x := by
  simp [dot, mul_assoc, mul_add, Finset.mul_sum]
@[simp] theorem neg_dot : dot (-w) x = -dot w x := by
  simpa using smul_dot w x (-1)
@[simp] theorem sub_dot : dot (w - v) x = dot w x - dot v x := by
  simp [sub_eq_add_neg]

def dotL (w : Plane d) : Plane d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := dot w
    map_add' x y := by rw [dot_symm, add_dot, dot_symm x, dot_symm y]
    map_smul' c x := by rw [dot_symm, smul_dot, dot_symm x]; rfl
  }

@[simp] theorem dotL_apply : dotL w x = dot w x := rfl
@[simp] theorem dot_zero : dot w 0 = 0 := (dotL w).map_zero
@[simp] theorem dot_add : dot w (x+y) = dot w x + dot w y := (dotL w).map_add ..
@[simp] theorem dot_sub : dot w (x-y) = dot w x - dot w y := (dotL w).map_sub ..
@[simp] theorem dot_smul : dot w (c • x) = c * dot w x := (dotL w).map_smul ..

end

@[fun_prop] theorem continuous_dot : Continuous fun z : Plane d × Plane d => dot z.1 z.2 := by
  unfold dot
  fun_prop

@[ext] structure Dir (d : Type) where
  w : Plane d
  ne : w ≠ 0

namespace Dir

instance : Neg (Dir d) where
  neg u := ⟨-u.w, neg_ne_zero.mpr u.ne⟩

instance : InvolutiveNeg (Dir d) where
  neg_neg _ := Dir.ext (neg_neg _)

variable (u : Dir d) (x y : Plane d) (c : ℝ)

omit [Fintype d] in
@[simp] theorem neg_w : (-u).w = -u.w := rfl

def r : Dir d where
  w := (1, 0)
  ne := fun h => one_ne_zero (congrArg Prod.fst h)

def coord (i : d) : Dir d where
  w := (0, Pi.single i 1)
  ne := by
    intro h
    apply one_ne_zero (α := ℝ)
    simpa using congrFun (congrArg Prod.snd h) i

def val : Plane d → ℝ := dot u.w

instance : CoeFun (Dir d) (fun _ => Plane d → ℝ) := ⟨val⟩

@[simp] theorem dot_w : dot u.w x = u x := rfl

@[simp] theorem apply_zero : u 0 = 0 := dot_zero _
@[simp] theorem apply_add : u (x+y) = u x + u y := dot_add ..
@[simp] theorem apply_sub : u (x-y) = u x - u y := dot_sub ..
@[simp] theorem apply_smul : u (c • x) = c * u x := dot_smul ..
@[simp] theorem neg_apply : (-u) x = -u x := neg_dot ..
@[simp] theorem r_apply : (r (d := d)) x = x.1 := by simp [val,r,dot]
@[simp] theorem coord_apply (i : d) : coord i x = x.2 i := by
  simp [val,coord,dot,Pi.single_apply]

@[fun_prop] theorem continuous : Continuous (u : Plane d → ℝ) := (dotL u.w).continuous

theorem haar : Measure.IsAddHaarMeasure (volume : Measure (Plane d)) := by
  change Measure.IsAddHaarMeasure (volume.prod volume : Measure (Plane d))
  infer_instance

theorem dotL_ne : dotL u.w ≠ 0 := by
  intro e
  have h' (v : Dir d) : v u.w = 0 := by
    rw [← dot_w,dot_symm,←dotL_apply,e]
    rfl
  apply u.ne
  exact Prod.ext (by simpa using h' r) (funext fun i => by simpa using h' (coord i))

theorem ae_ne : ∀ᵐ x ∂volume, u x ≠ c := by
  simp only [ne_eq,ae_iff,not_not]
  exact Band.null_slice u.dotL_ne c

end Dir

@[ext] structure Cut (d : Type) where
  u : Dir d
  b : ℝ

namespace Cut

instance : Neg (Cut d) := ⟨fun C => ⟨-C.u, -C.b⟩⟩

omit [Fintype d] in
@[simp] theorem neg_u (C : Cut d) : (-C).u = -C.u := rfl
omit [Fintype d] in
@[simp] theorem neg_b (C : Cut d) : (-C).b = -C.b := rfl

instance : InvolutiveNeg (Cut d) where
  neg_neg _ := Cut.ext (neg_neg _) (neg_neg _)

end Cut

abbrev Cell (d : Type) := Finset (Cut d)

def region (a : ℝ) (S : Cell d) : Set (Plane d) :=
  {x | a < x.1 ∧ ∀ C ∈ S, C.u x < C.b}

section

variable (a : ℝ) (S S' : Cell d) (x : Plane d) (C : Cut d)

theorem mem_region :
    x ∈ region a S ↔ a < x.1 ∧ ∀ C ∈ S, C.u x < C.b := Iff.rfl

@[simp] theorem region_empty : x ∈ region a (∅ : Cell d) ↔ a < x.1 := by
  simp [mem_region]

@[simp] theorem region_insert :
    x ∈ region a (insert C S) ↔ C.u x < C.b ∧ x ∈ region a S := by
  simp [mem_region, and_left_comm]

@[simp] theorem region_union :
    x ∈ region a (S ∪ S') ↔ x ∈ region a S ∧ x ∈ region a S' := by
  simp [mem_region, or_imp, forall_and]; tauto

@[simp] theorem region_singleton :
    x ∈ region a ({C} : Cell d) ↔ a < x.1 ∧ C.u x < C.b := by simp [mem_region]

theorem region_anti : Antitone (region (d := d) a) :=
  fun _ _ h _ hx => ⟨hx.1, fun _ h' => hx.2 _ (h h')⟩

theorem isOpen_region : IsOpen (region a S) := by
  induction S using Finset.induction with
  | empty => simpa only [region, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true] using isOpen_lt continuous_const continuous_fst
  | @insert C s _ ih =>
    rw [show region a (insert C s) = {x | C.u x < C.b} ∩ region a s by ext; simp]
    exact (isOpen_lt C.u.continuous continuous_const).inter ih

theorem measurable_region : MeasurableSet (region a S) := (isOpen_region a S).measurableSet

theorem lam_region_lt (B : Basis d) {a : ℝ} (ha : 0 < a) :
    lam d (region a S) < ⊤ := by
  apply B.lam_finite
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
    (show (0 : Plane d).1 < a from ha)] with x hx h using (not_lt_of_ge (le_of_lt hx)) h.1

end

/-! ## Price comparison in the geometry -/

structure Form where
  c : ℝ
  h : ℝ

omit [Fintype d] in section

def Form.level (L : Form) (x : Plane d) := -(max L.c 0) * x.1 + L.h

@[simp] theorem Form.level_mk (c h : ℝ) (x : Plane d) :
    (Form.mk c h).level x = -(max c 0) * x.1 + h := rfl

theorem Form.level_le (L : Form) {x : Plane d} (hx : 0 ≤ x.1) :
    L.level x ≤ L.h := add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (le_max_right ..)) hx)

@[fun_prop] theorem Form.continuous (L : Form) : Continuous (L.level (d := d)) := by
  unfold level
  fun_prop

end

def gain (a : ℝ) (S : Cell d) (L L' : Form) : Plane d → ℝ :=
  (region a S).indicator fun x => max (L'.level x - L.level x) 0

def price (a : ℝ) (S : Cell d) (L L' : Form) : ℝ :=
  ∫ x, gain a S L L' x ∂lam d

/-- A ticket to pay for upgrading L to L'. -/
def Covers (a : ℝ) (S : Cell d) (L L' : Form) (z : ℝ) : Prop :=
  Integrable (gain a S L L') (lam d) ∧ price a S L L' ≤ z

section

variable {a z : ℝ} {S : Cell d} {L L' : Form}

@[fun_prop] theorem measurable_gain : Measurable (gain a S L L') :=
  Measurable.indicator (((L'.continuous.sub L.continuous).max
    continuous_const).measurable) (measurable_region ..)

theorem gain_nonneg (x : Plane d) : 0 ≤ gain a S L L' x :=
  Set.indicator_nonneg (fun _ _ => le_max_right ..) _

theorem Covers.nonneg (h : Covers a S L L' z) : 0 ≤ z :=
  (integral_nonneg gain_nonneg).trans h.2

theorem Covers.mono (h : Covers a S L L' z) {z' : ℝ} (hz : z ≤ z') :
    Covers a S L L' z' := ⟨h.1, h.2.trans hz⟩

theorem Covers.of_le (h : ∀ x ∈ region a S, L'.level x ≤ L.level x) : Covers a S L L' 0 := by
  have e : gain a S L L' = fun _ => 0 := by
    ext x
    by_cases hx : x ∈ region a S
    · simp [gain, hx, h x hx]
    · simp [gain, hx]
  simp [Covers, price, e]

theorem Covers.of_bound {f : Plane d → ℝ}
    (hi : Integrable f (lam d))
    (hf : ∀ x, gain a S L L' x ≤ f x)
    (hz : (∫ x, f x ∂lam d) ≤ z) : Covers a S L L' z := by
  have i := hi.mono' measurable_gain.aestronglyMeasurable (ae_of_all _ (fun x => by
    rw [Real.norm_of_nonneg (gain_nonneg x)]; exact hf x))
  exact ⟨i, (integral_mono i hi hf).trans hz⟩

theorem Covers.of_const (B : Basis d) (ha : 0 < a) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x ∈ region a S, L'.level x - L.level x ≤ k) :
    Covers a S L L' ((lam d).real (region a S) * k) := by
  refine Covers.of_bound (f := (region a S).indicator (fun _ => k)) ?_ ?_ ?_
  · rw [integrable_indicator_iff (measurable_region ..)]
    exact integrableOn_const (lam_region_lt S B ha).ne
  · intro x
    by_cases hx : x ∈ region a S
    · simp [gain, hx, hk, h x hx]
    · simp [gain, hx]
  · rw [integral_indicator (measurable_region ..), setIntegral_const, smul_eq_mul]

end

/-! ## Formal tags -/

-- scales: use t → ∞ and δ→0⁺ instead of 1/s
abbrev Site (d : Type) := ℝ → Point d

@[ext] structure Tag (d : Type) where
  site : Site d
  bonus : ℝ → ℝ

def shift (c δ : ℝ) := 1 - (max δ 0)^2 * max c 0

def mark (L : Form) : Tag d := ⟨fun δ => (shift L.c δ, 0), fun δ => δ^2 * L.h⟩
abbrev base (h : ℝ) : Tag d := mark ⟨0,h⟩

def facet (P : Page d) (C : Cut d) : Tag d :=
  ⟨fun δ => P.place (Dir.r.w + max δ 0 • C.u.w), fun δ => -(δ*C.b)⟩

omit [Fintype d] in section

@[simp] theorem base_site (h : ℝ) : (base (d := d) h).site = fun _ => e := by
  ext δ : 1
  simp [base,mark,shift,e]

theorem facet_shared {P Q : Page d} {u v : Dir d}
    (he : ∀ δ : ℝ, 0 ≤ δ →
      P.place (Dir.r.w + δ • u.w) = Q.place (Dir.r.w + δ • v.w))
    (b : ℝ) : facet P ⟨u,b⟩ = facet Q ⟨v,b⟩ :=
  Tag.ext (funext fun _ => he _ (le_max_right ..)) rfl

end

inductive Item (d : Type)
  | mark (L : Form)
  | facet (C : Cut d)

namespace Item

def pos : Item d → ℝ → Plane d
  | mark L, δ => (1 - δ^2 * max L.c 0, 0)
  | facet C, δ => Dir.r.w + δ • C.u.w

def bonus : Item d → ℝ → ℝ
  | mark L, δ => δ^2 * L.h
  | facet C, δ => -(δ*C.b)

def tag (P : Page d) : Item d → Tag d
  | mark L => Edge.mark L
  | facet C => Edge.facet P C
omit [Fintype d] in section

@[simp] theorem tag_bonus (P : Page d) (i : Item d) : (tag P i).bonus = i.bonus :=
  by cases i <;> rfl

theorem tag_site (P : Page d) (i : Item d) {δ : ℝ} (hd : 0 ≤ δ) :
    (tag P i).site δ = P.place (i.pos δ) := by
  cases i
  · simp [tag,Edge.mark,shift,max_eq_left hd,pos,Page.place_axis]
  · simp [tag,Edge.facet,pos,max_eq_left hd]

theorem bonus_lt {a : ℝ} (ha : 0 < a) (i : Item d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), i.bonus δ < a :=
  (show Continuous i.bonus by cases i <;> unfold bonus <;> fun_prop).continuousWithinAt.eventually
    (gt_mem_nhds (by cases i <;> simpa [bonus]))

end

def score (δ : ℝ) (x : Plane d) (i : Item d) :=
  dot (i.pos δ) x + i.bonus δ

@[fun_prop] theorem continuous_score (δ : ℝ) (i : Item d) :
    Continuous fun x => score δ x i :=
  (dotL _).continuous.add continuous_const

theorem score_mark (δ : ℝ) (x : Plane d) (L : Form) :
    score δ x (mark L) = x.1 + δ^2 * L.level x := by
  simp [score,pos,bonus,Form.level,dot]; ring

theorem score_facet (δ : ℝ) (x : Plane d) (C : Cut d) :
    score δ x (facet C) = x.1 + δ * (C.u x - C.b) := by
  simp [score,pos,bonus]; ring

end Item

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
