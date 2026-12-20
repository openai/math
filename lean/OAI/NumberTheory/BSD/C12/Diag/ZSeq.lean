module
public import OAI.NumberTheory.BSD.C09.Wave.Phase

/-!
# Compact sequences for translations

The horizontal interval diagrams will not need rotation (the permitted
parameter group is trivial); the vertical diagrams allow the full label
group. `Facet` switches between these two modes. `ZSeq` is the vertical
special case of `Facet.Zs`.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD

inductive Facet
  | hor
  | ver
  deriving DecidableEq

namespace Facet

abbrev Param : Facet → PhaseGroup → Type
  | hor, _ => Unit
  | ver, G => Z G

variable {G : PhaseGroup}

instance : ∀ {f}, Group (Param f G)
  | .hor => inferInstanceAs (Group Unit)
  | .ver => inferInstanceAs (Group (Z G))

def label : (f : Facet) → Param f G → Z G
  | .hor, _ => 1
  | .ver, z => z

variable (f : Facet)

@[simp] theorem hor_label (x : Unit) : hor.label x = (1 : Z G) := rfl
@[simp] theorem ver_label (x : Z G) : ver.label x = x := rfl
@[simp] theorem label_one : f.label 1 = (1 : Z G) := by cases f <;> rfl
@[simp] theorem label_mul (x y : Param f G) : f.label (x*y) = f.label x * f.label y := by
  cases f <;> simp
@[simp] theorem label_inv (x : Param f G) : f.label (x⁻¹) = (f.label x)⁻¹ := by
  cases f <;> simp
@[simp] theorem label_div (x y : Param f G) : f.label (x/y) = f.label x / f.label y := by
  cases f <;> simp

/-- Family of parameters, the sequence ranging in a compact set. No
conditions on how the family depends on the index. -/
structure Zs (f : Facet) (I : Type) (G : PhaseGroup) where
  val : I → Param f G
  compact : ∃ K, IsCompact K ∧ ∀ i, f.label (val i) ∈ K

namespace Zs

variable {f} {I J : Type}

instance : CoeFun (f.Zs I G) (fun _ => I → Param f G) := ⟨val⟩

@[ext] theorem ext {x y : f.Zs I G} (h : ∀ i, x i = y i) : x = y :=
  match x,y,funext h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[simp] theorem mk_apply (x : I → Param f G) (h) (i : I) :
    (Zs.mk x h) i = x i := rfl

def const (x : Param f G) : f.Zs I G :=
  ⟨fun _ => x, {f.label x}, isCompact_singleton, by simp⟩

@[simp] theorem const_apply (x : Param f G) (i : I) : const x i = x := rfl

def comp (x : f.Zs I G) (e : J → I) : f.Zs J G :=
  ⟨fun i => x (e i), by
    obtain ⟨K, hk, hx⟩ := x.compact
    exact ⟨K, hk, fun _ => hx _⟩⟩

@[simp] theorem comp_apply (x : f.Zs I G) (e : J → I) (i : J) : x.comp e i = x (e i) := rfl

instance : Subsingleton (hor.Zs I G) :=
  ⟨fun _ _ => ext fun _ => Subsingleton.elim _ _⟩

instance : One (f.Zs I G) := ⟨const 1⟩

instance : Inv (f.Zs I G) := ⟨fun x => ⟨fun i => (x i)⁻¹, by
    obtain ⟨K, hk, hx⟩ := x.compact
    refine ⟨_, hk.image continuous_inv, fun i => ?_⟩
    rw [label_inv]
    exact ⟨_, hx i, rfl⟩⟩⟩

instance : Mul (f.Zs I G) := ⟨fun x y => ⟨fun i => x i * y i, by
    obtain ⟨K, hk, hx⟩ := x.compact
    obtain ⟨L, hl, hy⟩ := y.compact
    refine ⟨_, (hk.prod hl).image continuous_mul, fun i => ?_⟩
    rw [label_mul]
    exact ⟨(_, _), ⟨hx i, hy i⟩, rfl⟩⟩⟩

@[simp] theorem one_apply (i : I) : (1 : f.Zs I G) i = 1 := rfl
@[simp] theorem mul_apply (x y : f.Zs I G) (i) : (x*y) i = x i * y i := rfl
@[simp] theorem inv_apply (x : f.Zs I G) (i) : (x⁻¹) i = (x i)⁻¹ := rfl

instance : Group (f.Zs I G) where
  mul_assoc x y z := ext fun _ => by simp [mul_assoc]
  one_mul x := ext fun _ => by simp
  mul_one x := ext fun _ => by simp
  inv_mul_cancel x := ext fun _ => by simp

@[simp] theorem div_apply (x y : f.Zs I G) (i) : (x/y) i = x i / y i := by
  simp [div_eq_mul_inv]

def lim (x : f.Zs I G) (u : Ultrafilter I) : Z G :=
  limUnder (u : Filter I) fun i => f.label (x i)

variable (x y : f.Zs I G) (u : Ultrafilter I)

theorem tendsto : Tendsto (fun i => f.label (x i)) (u : Filter I) (𝓝 (x.lim u)) := by
  obtain ⟨K, hk, hx⟩ := x.compact
  obtain ⟨a, _, ha⟩ := hk.ultrafilter_le_nhds' (u.map fun i => f.label (x i))
    (show ∀ᶠ i in u, f.label (x i) ∈ K from Eventually.of_forall hx)
  change Tendsto _ (u : Filter I) _ at ha
  rw [lim, ha.limUnder_eq]
  exact ha

@[simp] theorem lim_const (z : Param f G) : (const z).lim u = f.label z :=
  tendsto_nhds_unique ((const z).tendsto u) tendsto_const_nhds

@[simp] theorem lim_one : (1 : f.Zs I G).lim u = 1 :=
  (lim_const ..).trans (f.label_one)

@[simp] theorem lim_mul : (x*y).lim u = x.lim u * y.lim u :=
  tendsto_nhds_unique ((x*y).tendsto u) (by
    simpa using (x.tendsto u).mul (y.tendsto u))

@[simp] theorem lim_inv : (x⁻¹).lim u = (x.lim u)⁻¹ :=
  tendsto_nhds_unique ((x⁻¹).tendsto u) (by simpa using (x.tendsto u).inv)

@[simp] theorem lim_div : (x/y).lim u = x.lim u / y.lim u := by
  simp [div_eq_mul_inv]

/-- Pointwise multiplier by the translation frequency, for shift sequences. -/
def scale (x : f.Zs I G) (b : I → ℝ) : I → ℝ :=
  fun i => b i * (f.label (x i)).freq

@[simp] theorem scale_apply (b : I → ℝ) (i : I) :
    x.scale b i = b i * (f.label (x i)).freq := rfl

@[simp] theorem scale_one (b : I → ℝ) : (1 : f.Zs I G).scale b = b := by ext; simp

@[simp] theorem scale_zero : x.scale 0 = 0 := by ext; simp

theorem scale_add (b c : I → ℝ) : x.scale (b+c) = x.scale b + x.scale c := by
  ext; simp [add_mul]

theorem scale_mul (b : I → ℝ) : (x*y).scale b = y.scale (x.scale b) := by
  ext; simp [mul_assoc]

end Zs
end Facet

abbrev ZSeq (I : Type) (G : PhaseGroup) := Facet.ver.Zs I G

namespace ZSeq

variable {I : Type} {G : PhaseGroup}

/-- Constructor specialized to the vertical mode. -/
def mk (x : I → Z G) (compact : ∃ K, IsCompact K ∧ ∀ i, x i ∈ K) :
    ZSeq I G := ⟨x, compact⟩

def const (z : Z G) : ZSeq I G := Facet.Zs.const z

@[simp] theorem const_apply (z : Z G) (i : I) : const z i = z := rfl

@[simp] theorem lim_const (z : Z G) (u : Ultrafilter I) :
    (const z).lim u = z := Facet.Zs.lim_const ..

theorem tendsto_lim (x : ZSeq I G) (u : Ultrafilter I) :
    Tendsto x u (𝓝 (x.lim u)) := x.tendsto u

end ZSeq
end OAI.NumberTheory.BSD
