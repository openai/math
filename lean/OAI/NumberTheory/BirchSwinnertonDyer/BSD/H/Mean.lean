module
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Means and temperature filter

Positive normalized linear functionals on the bounded real-valued functions.
For convenience each bundle contains a chosen arbitrary linear extension to *all*
functions. Only values on bounded functions are intended to be meaningful.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Filter
open scoped Topology

/-- Inverse-temperature parameter for H. -/
abbrev Temp := ℕ+

/-- Fixed nonprincipal divisible ultrafilter. -/
def uTemp : Ultrafilter Temp :=
  (Ultrafilter.of (atTop : Filter ℕ)).map fun n => ⟨n.factorial, n.factorial_pos⟩

lemma uTemp_dvd {n : ℕ} (hn : 0 < n) :
    ∀ᶠ (t : Temp) in (uTemp : Filter Temp), n ∣ (t : ℕ) := by
  change ∀ᶠ m in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), n ∣ m.factorial
  apply Ultrafilter.of_le
  exact (eventually_ge_atTop n).mono fun m => Nat.dvd_factorial hn

lemma uTemp_nat : Tendsto (fun t : Temp => (t : ℕ)) uTemp atTop := by
  apply tendsto_atTop.2
  intro n
  exact (uTemp_dvd (Nat.succ_pos n)).mono fun t ht =>
    (Nat.le_succ _).trans (Nat.le_of_dvd t.2 ht)

lemma uTemp_real : Tendsto (fun t : Temp => (t : ℝ)) uTemp atTop :=
  tendsto_natCast_atTop_atTop.comp uTemp_nat

variable {Ω : Type*}

/-- Bounded real-valued function. -/
def Dom (f : Ω → ℝ) := ∃ C, ∀ i, |f i| ≤ C

namespace Dom

variable {f g : Ω → ℝ}

lemma const (c : ℝ) : Dom (fun _ : Ω => c) := ⟨_, fun _ => le_rfl⟩

lemma zero : Dom (0 : Ω → ℝ) := const _

lemma one : Dom (1 : Ω → ℝ) := const _

lemma comp (hf : Dom f) {Ω' : Type*} (p : Ω' → Ω) : Dom (fun i => f (p i)) := by
  obtain ⟨c,h⟩ := hf
  exact ⟨c, fun _ => h _⟩

lemma add (hf : Dom f) (hg : Dom g) : Dom (f + g) := by
  obtain ⟨x,h⟩ := hf
  obtain ⟨y,j⟩ := hg
  exact ⟨x+y, fun i => (abs_add_le _ _).trans (add_le_add (h i) (j i))⟩

lemma neg (hf : Dom f) : Dom (-f) := by simpa [Dom]

lemma sub (hf : Dom f) (hg : Dom g) : Dom (f - g) := hf.add hg.neg

lemma mul (hf : Dom f) (hg : Dom g) : Dom (f * g) := by
  obtain ⟨x,h⟩ := hf
  obtain ⟨y,j⟩ := hg
  exact ⟨x*y, fun i => (abs_mul _ _).trans_le
    (mul_le_mul (h i) (j i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))⟩

lemma smul (hf : Dom f) (r : ℝ) : Dom (r • f) := (const r).mul hf

lemma sandwich {h : Ω → ℝ} (hf : Dom f) (hg : Dom g) (a : f ≤ h) (b : h ≤ g) :
    Dom h := by
  obtain ⟨x,hf⟩ := hf
  obtain ⟨y,hg⟩ := hg
  refine ⟨max x y, fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · exact neg_le_neg (le_max_left x y) |>.trans (((abs_le.mp (hf i)).1).trans (a i))
  · exact (b i).trans (((abs_le.mp (hg i)).2).trans (le_max_right _ _))

end Dom

/-- Submodule of bounded functions. -/
def bounded (Ω : Type*) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | Dom f}
  zero_mem' := Dom.zero
  add_mem' := Dom.add
  smul_mem' r _ h := Dom.smul h r

/-- Positive normalized linear functional on the bounded real-valued functions, equipped with an
arbitrary linear extension as a bookkeeping convenience. -/
structure Mean (Ω : Type*) extends (Ω → ℝ) →ₗ[ℝ] ℝ where
  one' : toLinearMap 1 = 1
  nonneg' {f} : Dom f → 0 ≤ f → 0 ≤ toLinearMap f

namespace Mean

instance : FunLike (Mean Ω) (Ω → ℝ) ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨m,_,_⟩ ⟨n,_,_⟩ h
    have : m = n := DFunLike.coe_injective h
    cases this; rfl

instance : LinearMapClass (Mean Ω) ℝ (Ω → ℝ) ℝ where
  map_add m := m.toLinearMap.map_add
  map_smulₛₗ m r := m.toLinearMap.map_smul r

variable (m : Mean Ω) {f g : Ω → ℝ}

@[simp] lemma one : m 1 = 1 := m.one'

lemma nonneg (hf : Dom f) : 0 ≤ f → 0 ≤ m f := m.nonneg' hf

lemma mono (hf : Dom f) (hg : Dom g) (h : f ≤ g) : m f ≤ m g := by
  simpa using m.nonneg (hg.sub hf) (sub_nonneg.mpr h)

@[simp] lemma const (c : ℝ) : m (fun _ => c) = c := by
  rw [show (fun _ : Ω => c) = c • (1 : Ω → ℝ) by ext; simp]
  simp

lemma le {a : ℝ} (hf : Dom f) (h : ∀ i, f i ≤ a) : m f ≤ a :=
  (m.mono hf (Dom.const a) h).trans_eq (m.const a)

lemma ge {a : ℝ} (hf : Dom f) (h : ∀ i, a ≤ f i) : a ≤ m f :=
  (m.const a).symm.trans_le (m.mono (Dom.const a) hf h)

lemma abs_le_of {a : ℝ} (h : ∀ i, |f i| ≤ a) : |m f| ≤ a :=
  abs_le.mpr ⟨m.ge ⟨_,h⟩ fun i => (abs_le.mp (h i)).1,
    m.le ⟨_,h⟩ fun i => (abs_le.mp (h i)).2⟩

include m in
lemma nonempty : Nonempty Ω := by
  by_contra! hempty
  apply not_le_of_gt (show (0:ℝ)<1 from zero_lt_one)
  simpa using m.le (Dom.const 1) (a := 0) fun i => isEmptyElim i

/-- Push a mean forward. -/
def map {Ω' : Type*} (p : Ω → Ω') : Mean Ω' where
  toFun h := m (h ∘ p)
  one' := m.one
  map_add' f g := map_add m (f ∘ p) (g ∘ p)
  map_smul' c f := map_smul m c (f ∘ p)
  nonneg' hf h := m.nonneg (hf.comp p) (fun _ => h _)

def eval (i : Ω) : Mean Ω where
  toLinearMap := .proj i
  one' := rfl
  nonneg' _ h := h _

private lemma cone_extend (P : (Ω → ℝ) → Prop)
    (zero : P 0)
    (add : ∀ {x y}, P x → P y → P (x+y))
    (smul : ∀ {a : ℝ} {x}, 0 ≤ a → P x → P (a • x))
    (ok : ∀ {x a}, P x → (∀ i, x i ≤ a) → 0 ≤ a) :
    ∃ m : Mean Ω, ∀ x, Dom x → P x → 0 ≤ m x := by
  obtain ⟨i⟩ : Nonempty Ω := by
    by_contra! h
    exact (not_le_of_gt (show (-1:ℝ)<0 by norm_num)) (ok zero fun i => isEmptyElim i)
  let b : bounded Ω := ⟨1, Dom.one⟩
  let l : bounded Ω →ₗ.[ℝ] ℝ :=
    ((LinearMap.proj i).comp (bounded Ω).subtype).toPMap (Submodule.span ℝ {b})
  let s : PointedCone ℝ (bounded Ω) := {
    carrier := {x | ∃ y, P y ∧ y ≤ x.1}
    zero_mem' := ⟨0, zero, le_rfl⟩
    add_mem' := by
      rintro _ _ ⟨_,p,h⟩ ⟨_,q,k⟩
      exact ⟨_, add p q, add_le_add h k⟩
    smul_mem' := by
      rintro a _ ⟨_,p,h⟩
      exact ⟨_, smul a.2 p, fun i => mul_le_mul_of_nonneg_left (h i) a.2⟩
  }
  refine Exists.elim (riesz_extension s l ?_ ?_) (fun g hh => ?_)
  rotate_left 2
  · obtain ⟨hg,pos⟩ := hh
    obtain ⟨G,hG⟩ := g.exists_extend
    have h (x : bounded Ω) : g x = G x.1 := LinearMap.congr_fun hG.symm x
    let m : Mean Ω := {
      toLinearMap := G
      one' := (h b).symm.trans (hg ⟨b, Submodule.mem_span_singleton.mpr ⟨1, one_smul ..⟩⟩)
      nonneg' := fun {x} d hx => (pos ⟨x,d⟩ ⟨0,zero,hx⟩).trans_eq (h _)
    }
    exact ⟨m, fun x d p => (pos ⟨x,d⟩ ⟨x,p,le_rfl⟩).trans_eq (h _)⟩
  · rintro ⟨x,hx⟩ ⟨y,p,h⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ok p fun j => h j
  · rintro ⟨x,d⟩
    obtain ⟨a,ha⟩ := d
    refine ⟨⟨a • b, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩⟩, 0, zero, fun j => ?_⟩
    change 0 ≤ a * 1 + x j
    rw [mul_one]
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (ha j)).1

variable {ι : Type*}

/-- Suppose no nonnegative finite combination of the constraints `f i ≥ c i` is
violated with uniform slack. There is a mean satisfying all the constraints. -/
lemma exists_ge (f : ι → Ω → ℝ) (c : ι → ℝ)
    (bdd : ∀ i, Dom (f i))
    (ok : ∀ (A : Type) [Fintype A] (g : A → ι) (p : A → ℝ), (∀ a, 0 ≤ p a) →
      ∀ x : ℝ, (∀ i, ∑ a, p a * (f (g a) i - c (g a)) ≤ x) → 0 ≤ x) :
    ∃ m : Mean Ω, ∀ i, c i ≤ m (f i) := by
  let h i := f i - fun _ => c i
  let P x := ∃ (A : Type) (_ : Fintype A) (g : A → ι) (p : A → ℝ), (∀ a, 0 ≤ p a) ∧
    x = ∑ a, p a • h (g a)
  refine (cone_extend P ?_ ?_ ?_ ?_).elim ?_
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, (fun a => a.elim), by simp⟩
  · rintro _ _ ⟨A,_,g,p,hp,rfl⟩ ⟨B,_,j,q,hq,rfl⟩
    exact ⟨A ⊕ B, inferInstance, Sum.elim g j, Sum.elim p q, Sum.rec hp hq,
      by rw [Fintype.sum_sum_type]; rfl⟩
  · rintro r _ hr ⟨A,_,g,p,hp,rfl⟩
    exact ⟨A, inferInstance, g, fun a => r * p a, fun a => mul_nonneg hr (hp a),
      by simp [Finset.smul_sum, mul_smul]⟩
  · rintro _ x ⟨A,_,g,p,hp,rfl⟩ hx
    exact ok A g p hp x (by simpa [Finset.sum_apply, h] using hx)
  · intro m hm
    refine ⟨m, fun i => ?_⟩
    have h0 := hm (h i) ((bdd i).sub (Dom.const _))
      ⟨Unit, inferInstance, fun _ => i, fun _ => 1, fun _ => zero_le_one, by simp⟩
    simpa [h] using h0

lemma exists_eq (f : ι → Ω → ℝ) (c : ι → ℝ)
    (bdd : ∀ i, Dom (f i))
    (ok : ∀ (A : Type) [Fintype A] (g : A → ι) (p : A → ℝ)
      (x : ℝ), (∀ i, ∑ a, p a * (f (g a) i - c (g a)) ≤ x) → 0 ≤ x) :
    ∃ m : Mean Ω, ∀ i, m (f i) = c i := by
  refine (exists_ge (fun t : ι × ℝ => t.2 • f t.1) (fun t => t.2 * c t.1)
    (fun t => (bdd t.1).smul _) ?_).elim ?_
  · intro A _ g p _ x hx
    exact ok A (fun a => (g a).1) (fun a => p a * (g a).2) x (by simpa [← mul_sub, mul_assoc] using hx)
  · exact fun m hm => ⟨m, fun i => le_antisymm (by simpa using hm (i,-1)) (by simpa using hm (i,1))⟩

end Mean
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
