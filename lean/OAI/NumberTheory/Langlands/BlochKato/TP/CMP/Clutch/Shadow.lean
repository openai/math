module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Whole
import Mathlib.Logic.Equiv.List

/-! # Detecting cube acyclicity via depth readings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open DC Function
open scoped Cell
variable {E : Point} {T : Type} [Preorder T]

variable {X : Type} [AddCommGroup X] [Module E.R X]

/-- A compact separating family of shadows (kernels or upper bounds on them). -/
structure Shadow (v : T → Submodule E.R X) : Prop where
  stone : E.Stone X
  compact (t) : E.Compact (v t : Set X)
  anti : Antitone v
  sep (x) : (∀ t, x ∈ v t) → x = 0

namespace Shadow

lemma pi {ι : Type} [Countable ι] {Y : ι → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
    {v : ∀ i, T → Submodule E.R (Y i)} (h : ∀ i, Shadow (v i)) :
    Shadow (fun t => ⨅ i, (v i t).comap (LinearMap.proj i :
      (∀ j, Y j) →ₗ[E.R] _)) := by
  have s := Point.Stone.pi fun i => (h i).stone
  refine ⟨s, fun t => s.iInf fun i => s.comap (h i).stone ((h i).compact _) _,
    fun a b hab => iInf_mono fun i => Submodule.comap_mono ((h i).anti hab), ?_⟩
  intro x hx
  exact funext fun i => (h i).sep (x i) fun t => (Submodule.mem_iInf _).mp (hx t) i

variable [Nonempty T] [IsDirectedOrder T]

lemma exact {v : T → Submodule E.R X} (h : Shadow v) (d : X →ₗ[E.R] X) (x : X)
    (hx : ∀ t, ∃ y, x - d y ∈ v t) :
    ∃ y, d y = x := by
  let p := LinearMap.fst E.R X X
  let q := p - d ∘ₗ LinearMap.snd E.R X X
  let A (t) : Set (X × X) := (v t).comap q
  have s := h.stone.prod h.stone
  have u : Antitone A := fun _ _ hle => Submodule.comap_mono (h.anti hle)
  have : x ∈ p '' (⋂ t, A t) := by
    rw [s.image_iInter h.stone (E.equivar_linearMap p) u.directed_ge
      (fun t => s.comap h.stone (h.compact t) _)]
    refine Set.mem_iInter.mpr fun t => ?_
    obtain ⟨y,hy⟩ := hx t
    exact ⟨(x,y),hy,rfl⟩
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := this
  have hxy' := Set.mem_iInter.mp hxy
  exact ⟨y, (sub_eq_zero.mp (h.sep (x - d y) hxy')).symm⟩

/-- Detect a degree of acyclicity from vanishing approximations. Kernels of the
readings need only be small; no compatibility between levels is required. -/
lemma detect (C : Cell E.R ℕ) (n : ℤ)
    (v : ∀ s h, T → Submodule E.R (C.X s h)) (sh : ∀ s h, Shadow (v s h))
    (approx : ∀ t, ∃ (D : Cell E.R ℕ) (f : C ⟶c D),
      (∀ s, C.live s ↔ D.live s) ∧
      (∀ s a b, Surjective (f.app s a b).f) ∧
      (∀ s a b, (f.app s a b).f.ker ≤ v s a t) ∧ D.total.Van n) :
    C.total.Van n := by
  rw [DC.van_iff]
  intro x px dx
  have u := pi fun s => pi fun h : PLift (C.live s) => sh s h.down
  refine u.exact C.total.d x fun t => ?_
  obtain ⟨D,f,e,s,k,h⟩ := approx t
  obtain ⟨y,hy⟩ := (D.total.van_iff _).mp h (f.total.f x)
    (f.total.homog px) (f.total.cycle dx)
  obtain ⟨y,rfl⟩ := total_surj f e s y
  have eq : f.total.f (x - C.total.d y) = 0 := by
    rw [map_sub, ← Hom.d_f, hy, sub_self]
  refine ⟨y,(Submodule.mem_iInf _).mpr fun i =>
    Submodule.mem_comap.mpr ((Submodule.mem_iInf _).mpr fun a => ?_)⟩
  rcases a with ⟨a⟩
  apply k i a ((e i).mp a)
  have hc := congrFun (congrFun eq i) ⟨(e i).mp a⟩
  rw [f.total_live _ i a] at hc
  exact hc

end Shadow
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
