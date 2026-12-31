module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fills.Match
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Detector matching
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function
open scoped ENNReal

variable {E : Point} {X Y : Type}
 [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]

open Filter Topology

/-- Complexity of imposing nullity of an individual element. -/
def cut (E : Point) {X : Type} [AddCommGroup X] [Module E.R X] (a : X) : ℝ≥0∞ :=
  E.length (E.R ∙ a)

lemma cut.zero (x : E.Stone X) (a : X) (h : cut E a = 0) : a = 0 := by
  rw [cut,E.length_submodule] at h
  exact x.reflect E.compact_zero h (Submodule.mem_span_singleton_self a)

lemma cut.map (f : X →ₗ[E.R] Y) (a : X) : cut E (f a) ≤ cut E a := by
  unfold cut
  rw [← Set.image_singleton, ← Submodule.map_span]
  exact E.length_map_le _ _

lemma cut.read (f : X →ₗ[E.R] Y) (a : X) : cut E a ≤ cut E (f a) + E.length f.ker := by
  unfold cut
  rw [← E.length_map_add_length _ f, Submodule.map_span, Set.image_singleton]
  exact add_le_add le_rfl (E.length_mono inf_le_right)

/-- A matched detector test: two readings, accepted if they come from one common scalar
module. Readings and comparison arrows may have small kernels. -/
structure Badge (E : Point) (X Y : Type) [AddCommGroup X] [Module E.R X]
    [AddCommGroup Y] [Module E.R Y] where
  proof : Ob E.R
  left : Ob E.R
  right : Ob E.R
  x : X →ₗ[E.R] left
  y : Y →ₗ[E.R] right
  l : proof →ₗ[E.R] left
  r : proof →ₗ[E.R] right

namespace Badge

def Match (b : Badge E X Y) (a : X) (d : Y) : Prop :=
  ∃ z, b.x a = b.l z ∧ b.y d = b.r z

variable {I : Type} (w : Filter I) (b : I → Badge E X Y)

def matchManifold : Submodule E.R (X × Y) where
  carrier := {p | ∀ᶠ i in w, (b i).Match p.1 p.2}
  zero_mem' := Eventually.of_forall fun i => ⟨0,by simp⟩
  add_mem' := by
    intro p q h k
    filter_upwards [h,k] with i m n
    obtain ⟨z,e,f⟩ := m
    obtain ⟨t,g,h⟩ := n
    exact ⟨z+t,by simp [e,f,g,h]⟩
  smul_mem' := by
    intro s p h
    filter_upwards [h] with i m
    obtain ⟨z,e,f⟩ := m
    exact ⟨s • z,by simp [e,f]⟩

structure Cheap : Prop where
  x : Tendsto (fun i => E.length (b i).x.ker) w (𝓝 0)
  y : Tendsto (fun i => E.length (b i).y.ker) w (𝓝 0)
  l : Tendsto (fun i => E.length (b i).l.ker) w (𝓝 0)
  r : Tendsto (fun i => E.length (b i).r.ker) w (𝓝 0)

variable [w.NeBot] {w b}

lemma Cheap.rate (c : Cheap w b) {a : X} {d : Y} (h : (a,d) ∈ matchManifold w b) :
    cut E a = cut E d := by
  apply le_antisymm
  · have lim := ((tendsto_const_nhds (x:=cut E d)).add c.r).add c.x
    rw [add_zero,add_zero] at lim
    refine ge_of_tendsto lim ?_
    change ∀ᶠ i in w, (b i).Match a d at h
    filter_upwards [h] with i m
    obtain ⟨z,e,f⟩ := m
    refine (cut.read (b i).x a).trans (add_le_add ?_ le_rfl)
    rw [e]
    refine (cut.map _ _).trans ((cut.read (b i).r z).trans ?_)
    rw [← f]
    exact add_le_add (cut.map _ _) le_rfl
  · have lim := ((tendsto_const_nhds (x:=cut E a)).add c.l).add c.y
    rw [add_zero,add_zero] at lim
    refine ge_of_tendsto lim ?_
    change ∀ᶠ i in w, (b i).Match a d at h
    filter_upwards [h] with i m
    obtain ⟨z,e,f⟩ := m
    refine (cut.read (b i).y d).trans (add_le_add ?_ le_rfl)
    rw [f]
    refine (cut.map _ _).trans ((cut.read (b i).l z).trans ?_)
    rw [← e]
    exact add_le_add (cut.map _ _) le_rfl

lemma Cheap.adapt (c : Cheap w b) (x : E.Stone X) (y : E.Stone Y)
    (fx : E.length X ≠ ⊤) (fy : E.length Y ≠ ⊤)
    (l : Fills E fun a => ∃ d, ∀ᶠ i in w, (b i).Match a d)
    (r : Fills E fun d => ∃ a, ∀ᶠ i in w, (b i).Match a d) :
    ∃ e : X ≃ₗ[E.R] Y, ∀ a d, (∀ᶠ i in w, (b i).Match a d) → e a = d := by
  refine Fills.relate x y fx fy (matchManifold w b) l r fun a d h =>
    ⟨fun ha => cut.zero y d ?_, fun hd => cut.zero x a ?_⟩
  · rw [← c.rate h,ha]; rw [cut, Submodule.span_zero_singleton, Point.length_bot]
  · rw [c.rate h,hd]; rw [cut, Submodule.span_zero_singleton, Point.length_bot]

end Badge

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
