module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Cell
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Transfer

/-!
# Literal subspaces satisfy Win on arbitrary intervals

For subspaces M ≤ N use the genuine quotient N / M.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell
open OAI.NumberTheory.HeckeWeil.G SlotsLA

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

@[expose] public section

/-- Concrete cell of subspaces. -/
def concrete : Cell (fun I => Submodule ℚ (I → V)) where
  stack _ _ := striped V
  perm _ _ p x := x.map (relabel V p).toLinearMap
  mix _ g x := x.map (expand V g.toLinearMap)

variable {V}

/-- Repeat a subspace on all copies. -/
def boxed (I : Slots) (M : Submodule ℚ V) : Submodule ℚ (I → V) :=
  Submodule.pi Set.univ fun _ => M

@[simp]
theorem mem_boxed {I : Slots} {M : Submodule ℚ V} {x : I → V} :
    x ∈ boxed I M ↔ ∀ i, x i ∈ M := by simp [boxed, Submodule.mem_pi]

end

variable {V}
variable {M N : Submodule ℚ V}
  {W : Type*} [AddCommGroup W] [Module ℚ W]

private theorem preimage_sup (f : V →ₗ[ℚ] W) (hf : Function.Surjective f)
    (x y : Submodule ℚ W) :
    (x ⊔ y).comap f = x.comap f ⊔ y.comap f := by
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_sup]
  constructor
  · rintro ⟨x', hx, y', hy, h⟩
    obtain ⟨a, rfl⟩ := hf x'
    refine ⟨a, hx, v - a, ?_, by abel⟩
    rwa [map_sub, ← h, add_sub_cancel_left]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ha, _, hb, (map_add f a b).symm⟩

private def cols (I : Slots) (f : V →ₗ[ℚ] W) : (I → V) →ₗ[ℚ] (I → W) where
  toFun x i := f (x i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_smul ..

private theorem cols_expand (I J : Slots) (f : V →ₗ[ℚ] W)
    (g : (I → ℚ) →ₗ[ℚ] J → ℚ) (x : I → V) :
    cols J f (expand V g x) = expand W g (cols I f x) :=
  funext fun j => map_expand f g x j

variable (q : N →ₗ[ℚ] W)

private def window (I : Slots) (x : Submodule ℚ (I → W)) : Submodule ℚ (I → V) :=
  (x.comap (cols I q)).map (cols I N.subtype)

private theorem mem_window (I : Slots) (x : Submodule ℚ (I → W)) (v : I → V) :
    v ∈ window q I x ↔ ∃ y, cols I q y ∈ x ∧ cols I N.subtype y = v := by
  rw [window, Submodule.mem_map]
  simp only [Submodule.mem_comap]

private theorem window_stack (K I : Slots) (x : K → Submodule ℚ (I → W)) :
    striped _ (fun k => window q I (x k)) = window q (K.prod I) (striped _ x) := by
  ext v
  rw [mem_window]
  simp only [mem_striped, mem_window]
  constructor
  · intro h
    choose y hy hv using h
    refine ⟨fun p => y p.1 p.2, hy, ?_⟩
    funext p
    exact congrFun (hv p.1) p.2
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k,i), hy k, rfl⟩

private theorem window_map (I J : Slots) (g : (I → ℚ) ≃ₗ[ℚ] J → ℚ)
    (x : Submodule ℚ (I → W)) :
    (window q I x).map (expand V g.toLinearMap) =
      window q J (x.map (expand W g.toLinearMap)) := by
  ext v
  simp only [Submodule.mem_map, mem_window]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hy, (cols_expand _ _ q _ y).symm⟩, cols_expand ..⟩
  · rintro ⟨y, ⟨z, hz, eq⟩, rfl⟩
    obtain ⟨y, rfl⟩ := (expand_bijective g).2 y
    rw [cols_expand] at eq
    have := (expand_bijective g).1 eq
    subst z
    exact ⟨_, ⟨_, hz, rfl⟩, (cols_expand ..).symm⟩

private theorem concrete_via [Small.{1} W] (mn : M ≤ N)
    (hq : Function.Surjective q) (ker : ∀ v, q v = 0 ↔ (v : V) ∈ M) :
    (concrete V).Win (boxed · M) (boxed · N) := by
  have test (I : Slots) (y : I → N) :
      cols I q y = 0 ↔ cols I N.subtype y ∈ boxed I M := by
    rw [funext_iff, mem_boxed]
    exact forall_congr' fun i => ker (y i)
  refine Cover.win (W := W) {
    rel := fun x u => x = window q _ u
    total := ?_
    uniq := fun h g => h.trans g.symm
    bot := ?_
    top := ?_
    inf := ?_
    sup := ?_
    stack := ?_
    perm := ?_
    mix := ?_
  }
  · intro I x hx hx'
    refine ⟨(x.comap (cols I N.subtype)).map (cols I q), ?_⟩
    unfold window
    rw [Submodule.comap_map_eq, sup_eq_left.mpr _, Submodule.map_comap_eq_self]
    · intro v hv
      have := mem_boxed.mp (hx' hv)
      exact ⟨fun i => ⟨_, this i⟩, rfl⟩
    · intro y hy
      exact Submodule.mem_comap.mpr (hx ((test I y).mp hy))
  · intro I
    ext v
    rw [mem_window]
    simp only [Submodule.mem_bot, test]
    constructor
    · intro hv
      exact ⟨fun i => ⟨_, mn (mem_boxed.mp hv i)⟩, hv, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  · intro I
    ext v
    rw [mem_window, mem_boxed]
    constructor
    · intro hv
      exact ⟨fun i => ⟨_, hv i⟩, Submodule.mem_top, rfl⟩
    · rintro ⟨y, -, rfl⟩ i
      exact (y i).property
  · rintro I _ _ x y rfl rfl
    unfold window
    rw [Submodule.comap_inf, Submodule.map_inf]
    exact fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  · rintro I _ _ x y rfl rfl
    unfold window
    rw [preimage_sup, Submodule.map_sup]
    intro v
    choose y hy using fun i => hq (v i)
    exact ⟨y, funext hy⟩
  · intro K I x u hx
    rw [funext hx]
    exact window_stack ..
  · rintro I J p _ u rfl
    have := window_map q I J (relabel ℚ p) u
    rw [expand_relabel, expand_relabel] at this
    exact this
  · rintro I g _ u rfl
    exact window_map ..

/-- Literal subspace windows have the weak window property. -/
public theorem concrete_win [Small.{1} V] (mn : M ≤ N) :
    (concrete V).Win (boxed · M) (boxed · N) := by
  let K := M.comap N.subtype
  have : Small.{1} (N ⧸ K) := small_of_surjective K.mkQ_surjective
  exact concrete_via _ mn K.mkQ_surjective fun _ => Submodule.Quotient.mk_eq_zero K

end OAI.NumberTheory.BSD.RADCOM.C02.Cell
