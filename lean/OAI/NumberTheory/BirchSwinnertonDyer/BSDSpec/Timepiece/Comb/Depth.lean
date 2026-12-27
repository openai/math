module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Support

/-!
Depth and lower bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

section Cells

variable {I : Type}

/-- Cell lower corner. -/
def start (c : I → ℝ) (m : Cell I) : I → ℝ := fun i => m i * c i

variable {c : I → ℝ}

lemma start_mono (hc : ∀ i, 0 < c i) : Monotone (start c) :=
  fun _ _ h i => mul_le_mul_of_nonneg_right (Int.cast_le.mpr (h i)) (hc i).le

lemma le_address_iff (hc : ∀ i, 0 < c i) {m x} :
    m ≤ address c x ↔ start c m ≤ x := by
  simp [Pi.le_def, address, start, Int.le_floor, le_div_iff₀ (hc _)]

variable [Fintype I]

lemma start_mem (hc : ∀ i, 0 < c i) (m) : start c m ∈ cell c m := by
  rw [mem_cell]
  intro i
  exact ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one _) (hc i)⟩

lemma start_le {m x} (h : x ∈ cell c m) : start c m ≤ x :=
  fun i => (mem_cell.mp h i).1

def cone (b : I → ℝ) : Zone I := Finset.univ.inf fun i => high (ax i) (b i)

@[simp] lemma mem_cone {b x : I → ℝ} : x ∈ cone b ↔ b ≤ x := by simp [cone, Pi.le_def]

lemma total_mono : Monotone (total : Form I) := by
  intro x y h
  rw [total_apply, total_apply]
  exact Finset.sum_le_sum (fun i _ => h i)

lemma bdd_cone (b : I → ℝ) (a : ℝ) : (cone b ⊓ (high total a)ᶜ).Bdd := by
  intro i
  refine ⟨b i, a - total b + b i, fun x hx => ?_⟩
  simp only [Zone.mem_inf, mem_cone, Zone.mem_compl, mem_high, not_le] at hx
  have : x i - b i ≤ total (x - b) := by
    rw [total_apply]
    exact Finset.single_le_sum (f := x - b)
      (fun j _ => sub_nonneg.mpr (hx.1 j)) (Finset.mem_univ i)
  rw [map_sub] at this
  exact ⟨hx.1 i, by linarith [hx.2]⟩

lemma finite_bottom (hc : ∀ i, 0 < c i) (b : Cell I) (a : ℝ) :
    Set.Finite {m | b ≤ m ∧ total (start c m) ≤ a} := by
  apply (finite_cells hc (bdd_cone (start c b) (a+1))).subset
  rintro m ⟨hm, ha⟩
  exact ⟨_, ⟨mem_cone.mpr (start_mono hc hm), not_le.mpr (ha.trans_lt (lt_add_one _))⟩,
    start_mem hc m⟩

end Cells

namespace Geometry
variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype I] (D : Geometry I X)
variable {u v : Series I X} {s t : Zone I} {a b d e : ℝ} {f g : Form I} {M N : LM I (End X)}

lemma above_iff {m} : u.Above m ↔ ∀ᶠ x in D.supp u, start D.c m ≤ x := by
  constructor
  · intro h
    simp only [← mem_cone]
    exact D.zone_of_cell (fun i hi _ hx =>
      mem_cone.mpr ((start_mono D.pos (h i hi)).trans (start_le hx)))
  · intro h i hi
    obtain ⟨x, hx, hx'⟩ := D.point hi h
    rw [← (mem_cell_iff_address D.pos).mp hx, le_address_iff D.pos]
    exact hx'

lemma above_of_lower {b : I → ℝ} (h : ∀ᶠ x in D.supp u, b ≤ x) :
    u.Above (address D.c b) :=
  D.above_iff.mpr (h.mono (fun _ hx => (start_le (mem_cell_address D.pos b)).trans hx))

lemma lower (u : Series I X) : ∃ b, ∀ᶠ x in D.supp u, b ≤ x :=
  let ⟨_, h⟩ := u.exists_above; ⟨_, D.above_iff.mp h⟩

lemma depth_above {m} (h : u.Above m) : D.Depth u (total (start D.c m)) :=
  (D.above_iff.mp h).mono (fun _ hx => total_mono hx)

lemma exists_depth (u : Series I X) : ∃ a, D.Depth u a :=
  let ⟨_, h⟩ := u.exists_above; ⟨_, D.depth_above h⟩

lemma depth_of_cell (h : ∀ m, u m ≠ 0 → a ≤ total (start D.c m)) : D.Depth u a :=
  D.zone_of_cell (s := high total a) (fun m hm _ hx => (h m hm).trans (total_mono (start_le hx)))

lemma finite_depth_test (m : Cell I) (a : ℝ) :
    ∃ T : Finset (Cell I), ∀ u : Series I X, u.Above m → (∀ j ∈ T, u j = 0) → D.Depth u a :=
  ⟨(finite_bottom D.pos m a).toFinset, fun _ hh hv =>
    D.depth_of_cell (fun j hj => le_of_not_gt (fun h =>
      hj (hv j (Set.Finite.mem_toFinset _ |>.mpr ⟨hh _ hj, h.le⟩))))⟩

lemma depth_test (m : Cell I) : ∃ a, ∀ u : Series I X, D.Depth u a → u m = 0 := by
  obtain ⟨_, a, ha⟩ := (bdd_cell D.c m).form total
  refine ⟨a, fun u hu => ?_⟩
  by_contra h
  obtain ⟨x, hx, hx'⟩ := D.point h hu
  exact (ha x hx).2.not_ge hx'

lemma zero_of_depth (h : ∀ a, D.Depth u a) : u = 0 :=
  Series.ext (fun m => let ⟨a, ha⟩ := D.depth_test m; ha u (h a))

lemma bdd_of_low (h : ∀ᶠ x in D.supp u, total x < a) : D.Bdd u :=
  let ⟨b, hb⟩ := D.lower u
  ⟨_, bdd_cone b a, (hb.and h).mono (fun _ hx => ⟨mem_cone.mpr hx.1, hx.2.not_ge⟩)⟩

lemma bdd_low (u a) : D.Bdd ((D.cut (high total a)ᶜ).act u) :=
  D.bdd_of_low (D.cut_low total a u)

lemma bdd_iff_low : D.Bdd u ↔ ∃ a, ∀ᶠ x in D.supp u, total x < a :=
  ⟨fun h => let ⟨_, a, ha⟩ := h.tight total; ⟨a, ha.mono (fun _ => And.right)⟩,
    fun ⟨_, h⟩ => D.bdd_of_low h⟩

@[simp] lemma depth_zero : D.Depth 0 a := D.ev_zero

@[simp] lemma depth_neg : D.Depth (-u) a ↔ D.Depth u a := by simp [Depth]

lemma depth_sum {α : Type*} {s : Finset α} {w : α → Series I X}
    (h : ∀ i ∈ s, D.Depth (w i) a) : D.Depth (∑ i ∈ s, w i) a := D.ev_sum h

lemma depth_cut (u a) : D.Depth ((D.cut (high total a)).act u) a :=
  D.cut_high total a u

variable {D}

lemma Depth.eventually (h : D.Depth u a) : ∀ᶠ x in D.supp u, a ≤ total x := h

lemma Depth.mono (h : D.Depth u a) (hb : b ≤ a) : D.Depth u b :=
  h.eventually.mono (fun _ hx => hb.trans hx)

lemma Depth.neg (h : D.Depth u a) : D.Depth (-u) a := D.depth_neg.mpr h

lemma Depth.add (h : D.Depth u a) (k : D.Depth v a) : D.Depth (u + v) a := D.ev_add h k

lemma Depth.sub (h : D.Depth u a) (k : D.Depth v a) : D.Depth (u - v) a := D.ev_sub h k

lemma Depth.smul (h : D.Depth u a) (r : R C) : D.Depth (r • u) a := D.ev_smul r h

lemma Depth.cut (h : D.Depth u a) (s) : D.Depth ((D.cut s).act u) a := D.ev_cut s h

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
