module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Arena

/-!
# Plot calculus: coordinates

Work in signed, scaled units, such as yᵢ=(r−wᵢ)/ε.
A Ray records such a coordinate and determines all its faces on every page.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

variable {ι : Type}

/-- Fixed reference page for all the frequency calculations. -/
def home : Page ι where
  ray _ s := if s then 1 else 0
  distinct _ := by decide

/-- Positive scale. -/
structure Aspect where
  val : ℝ
  pos : 0 < val

instance : Coe Aspect ℝ := ⟨Aspect.val⟩

instance : One Aspect := ⟨⟨1, one_pos⟩⟩

@[simp] theorem Aspect.coe_one : ((1 : Aspect) : ℝ) = 1 := rfl

structure Ray (ι : Type) where
  dir : Dir ι
  scale : Aspect

namespace Ray

def val (u : Ray ι) (ξ : Mom ι) : ℝ := u.dir.val ξ / u.scale

instance : Neg (Ray ι) := ⟨fun u => ⟨-u.dir, u.scale⟩⟩

theorem dir_op (u : Ray ι) : (-u).dir = -u.dir := rfl
theorem scale_op (u : Ray ι) : (-u).scale = u.scale := rfl

instance : InvolutiveNeg (Ray ι) where
  neg_neg := by rintro ⟨⟨a, _|_⟩, t⟩ <;> rfl

@[simp] theorem val_op (u : Ray ι) (ξ : Mom ι) : (-u).val ξ = -u.val ξ := by
  rw [val, val, scale_op, ← neg_div]
  congr 1
  rcases u with ⟨⟨a, _|_⟩, t⟩
  · exact (neg_neg _).symm
  · rfl

end Ray

def radial : Ray ι := ⟨Axis.vert.upper, 1⟩

@[simp] theorem radial_val (ξ : Mom ι) : radial.val ξ = rad ξ := div_one _

abbrev Side (ι : Type) := ι × Bool

abbrev Face (ι : Type) := Side (Option ι)

/-- Opposite side. -/
def flipSide (j : Side ι) : Side ι := (j.1, !j.2)

@[simp] theorem flipSide_invol (j : Side ι) : flipSide (flipSide j) = j := by
  simp [flipSide]

/-- Transverse coordinate normal. -/
def side (e : Aspect) (j : Side ι) : Ray ι :=
  ⟨⟨.side j.1 true, j.2⟩, e⟩

theorem side_flip (e : Aspect) (j : Side ι) :
    side e (flipSide j) = -side e j := rfl

def normal (e : Aspect) : Face ι → Ray ι
  | (none, true) => radial
  | (none, false) => -radial
  | (some i, s) => side e (i,s)

theorem normal_flip (e : Aspect) (k : Face ι) :
    normal e (flipSide k) = -normal e k := by
  rcases k with ⟨_|_, _|_⟩ <;> rfl

/-- A transverse box. Signed bounds stored as pairs (upper, negative lower). -/
abbrev Band (ι : Type) := ι → ℝ × ℝ

def edge (j : Side ι) : Band ι →+ ℝ where
  toFun w := if j.2 then (w j.1).1 else (w j.1).2
  map_zero' := by split <;> rfl
  map_add' _ _ := by split <;> rfl

@[simp] theorem edge_plus (i : ι) (w : Band ι) :
    edge (i,true) w = (w i).1 := rfl

@[simp] theorem edge_minus (i : ι) (w : Band ι) :
    edge (i,false) w = (w i).2 := rfl

theorem edge_mono (j : Side ι) : Monotone (edge j) := by
  rintro x y h
  rcases j with ⟨i, _|_⟩
  · exact (h i).2
  · exact (h i).1

theorem edge_inf (j : Side ι) (w w' : Band ι) :
    edge j (w ⊓ w') = edge j w ⊓ edge j w' := by
  rcases j with ⟨i, _|_⟩ <;> rfl

/-- A full box, specified by lower and upper radius and the transverse box. -/
def edges (l h : ℝ) (w : Band ι) : Face ι → ℝ
  | (none, true) => h
  | (none, false) => -l
  | (some i, s) => edge (i,s) w

theorem edges_add (l h : ℝ) (w : Band ι) (l' h' : ℝ) (w' : Band ι) :
    edges (l+l') (h+h') (w+w') = edges l h w + edges l' h' w' := by
  ext ⟨_|_, _|_⟩ <;> simp only [edges, Pi.add_apply, map_add, neg_add]

theorem edges_shift (l h : ℝ) (w w' : Band ι) :
    edges l h (w+w') = edges l h w + edges 0 0 w' := by
  simpa only [add_zero] using edges_add l h w 0 0 w'

theorem edges_scale (n : ℕ) (l h : ℝ) (w : Band ι) :
    edges (n*l) (n*h) (n • w) = n • edges l h w := by
  ext ⟨_|_, _|_⟩ <;> simp only [Pi.smul_apply, edges, map_nsmul] <;>
    simp only [nsmul_eq_mul, mul_neg]

def offset (K : ℝ) : Band ι := fun _ => (K,-K)

theorem edge_offset_flip (K : ℝ) (j : Side ι) :
    edge (flipSide j) (offset K) = -edge j (offset K) := by
  rcases j with ⟨i, _|_⟩ <;> simp [flipSide, offset]

theorem edges_offset_flip (K : ℝ) (k : Face ι) :
    edges 0 0 (offset K) (flipSide k) = -edges 0 0 (offset K) k := by
  rcases k with ⟨_|_, _|_⟩ <;> simp [flipSide, edges, offset]

/-! ## Tests -/

abbrev Cuts (ι : Type) := List (Ray ι × ℝ)

def plot (p : Page ι) (L : Cuts ι) : Plot ι :=
  ⟨p, L.map (fun (u,b) => (u.dir, b * u.scale))⟩

theorem plot_iff (p : Page ι) (L : Cuts ι) (P : Dir ι → ℝ → Prop) :
    (∀ d b, (d,b) ∈ (plot p L).tests → P d b) ↔
    ∀ u b, (u,b) ∈ L → P u.dir (b * u.scale) := by
  constructor
  · intro h u b hb
    apply h
    exact List.mem_map.mpr ⟨_, hb, rfl⟩
  · intro h d c hc
    obtain ⟨⟨u,b⟩, hb, h_eq⟩ := List.mem_map.mp hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h_eq
    exact h _ _ hb

theorem inside_plot (p : Page ι) (L : Cuts ι) (ξ : Mom ι) :
    ξ ∈ (plot p L).inside ↔ ∀ u b, (u,b) ∈ L → u.val ξ < b := by
  simp only [Ray.val, div_lt_iff₀ (Aspect.pos _)]
  exact plot_iff p L (fun d b => d.val ξ < b)

/-- Convenience: plots built from one simultaneous test in each of a
finite list of coordinates. -/
def tests {J : Type*} [Fintype J] (u : J → Ray ι) (b : J → ℝ) : Cuts ι :=
  Finset.univ.toList.map fun j => (u j, b j)

theorem tests_iff {J : Type*} [Fintype J] (u : J → Ray ι) (b : J → ℝ)
    (P : Ray ι → ℝ → Prop) :
    (∀ v d, (v,d) ∈ tests u b → P v d) ↔ ∀ j, P (u j) (b j) := by
  constructor
  · intro h j
    apply h
    exact List.mem_map.mpr ⟨j, by simp, rfl⟩
  · intro h v d hm
    obtain ⟨j, -, hj⟩ := List.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
    exact h j

theorem inside_tests {J : Type*} [Fintype J] (p : Page ι) (u : J → Ray ι) (b : J → ℝ)
    (ξ : Mom ι) :
    ξ ∈ (plot p (tests u b)).inside ↔ ∀ j, (u j).val ξ < b j := by
  rw [inside_plot]
  exact tests_iff u b (fun v d => v.val ξ < d)

/-- Box in all coordinates. -/
def block [Fintype ι] (e : Aspect) (b : Face ι → ℝ) : Plot ι :=
  plot home (tests (normal e) b)

theorem inside_block [Fintype ι] (e : Aspect) (b : Face ι → ℝ) (ξ : Mom ι) :
    ξ ∈ (block e b).inside ↔ ∀ k, (normal e k).val ξ < b k :=
  inside_tests ..

theorem capped_block [Fintype ι] (e : Aspect) (b : Face ι → ℝ) (a : ℝ) :
    (block e b).capped a := by
  refine ⟨b (none,true), fun ξ h => ?_⟩
  simpa [normal] using ((inside_block ..).mp h.2 (none,true)).le

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
