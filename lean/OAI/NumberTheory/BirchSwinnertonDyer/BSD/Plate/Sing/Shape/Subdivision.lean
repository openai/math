module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Acyclic
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Regular subdivision and the small chains theorem. -/

open scoped unitInterval
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y} {g : Y → Z}

open Grid

namespace Subdivision

def sd (N : ℕ) : S.ch →+ S.ch :=
  chainLift fun n c => ∑ i : Fin n → Fin (N+1), (c.pre (blends_tile i)).gen

theorem sd_gen (N) (c : S.Cube n) :
    sd N c.gen = ∑ i : Fin n → Fin (N+1), (c.pre (blends_tile i)).gen :=
  chainLift_gen _ _ fun h => Finset.sum_eq_zero fun i _ =>
    Cube.gen_zero _ (degen_tile h i)

theorem sd_point (N) (c : S.Cube 0) : sd N c.gen = c.gen := by
  rw [sd_gen, Fintype.sum_unique]
  congr 1
  exact Cube.ext fun x => congrArg c (Subsingleton.elim ..)

theorem sd_graded (N) : DG.Graded S.ch S.ch (sd N) := by
  intro i x hx
  induction x,hx using chain_ind_deg with
  | zero => simp
  | neg => simp [*]
  | add _ _ _ _ a b => simpa using a.add b
  | gen n c e =>
    rw [sd_gen]
    exact DG.deg_sum (fun _ _ => (Cube.deg_gen _).cast e)

theorem sd_natural (N) (hf : S.Map T f) (x) :
    sd N (mapCh hf x) = mapCh hf (sd N x) := by
  induction x using chain_ind with
  | gen =>
    simp only [mapCh_gen, sd_gen, map_sum]
    rfl
  | _ => simp [*]

theorem sd_P (N) (x : S.path.ch) :
    sd N (P x) = ∑ i : Fin (N+1), P (mapCh (edge_path i) (sd N x)) := by
  induction x using chain_ind with
  | gen n c =>
    rw [P_gen, sd_gen, sd_gen,
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Fin (N+1)),
      Fintype.sum_prod_type]
    simp [P_gen]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg Cube.gen (prism_tile c i j)
  | _ => simp [Finset.sum_add_distrib, *]

theorem eval_edge {N} (t) (i : Fin (N+1)) (x : S.path.ch) :
    mapCh (.eval t) (mapCh (edge_path i) x) = mapCh (.eval (Grid.edge i t)) x :=
  mapCh_mapCh (.eval t) (edge_path i) x

theorem endpoint_sum (N) (x : S.path.ch) :
    (∑ i : Fin (N+1), mapCh (.eval (mark i.succ)) x) -
    ∑ i : Fin (N+1), mapCh (.eval (mark i.castSucc)) x =
      mapCh (.eval 1) x - mapCh (.eval 0) x := by
  let a (i : Fin ((N+1)+1)) := mapCh (.eval (mark i)) x
  have e := (Fin.sum_univ_succ a).symm.trans (Fin.sum_univ_castSucc a)
  simp only [a, mark_zero, mark_last] at e
  rw [sub_eq_sub_iff_add_eq_add, add_comm, e, add_comm]

theorem d_sd (N) (x : S.ch) : S.ch.d (sd N x) = sd N (S.ch.d x) := by
  induction X,S,x using prism_ind with
  | gen => simp [sd_point]
  | prism X S x ih =>
    simp only [sd_P, map_sum, d_P, eval_edge, edge_one, edge_zero,
      DG.Hom.d_apply₀, ih, map_sub, Finset.sum_sub_distrib, endpoint_sum, sd_natural]
  | _ => simp [*]

def chainMap (N : ℕ) : S.ch.Hom S.ch :=
  .mkZero (sd N) (sd_graded N) (d_sd N)

/-- Subdivision is naturally homotopic to the identity. -/
def input (N : ℕ) : Acyclic.Input where
  f {X S} := (mapCh .diag).comp (S.ch.id - chainMap N)
  natural hf x := by
    simp only [chainMap, DG.Hom.comp_apply, DG.Hom.sub_apply, DG.id_apply,
      DG.Hom.mkZero_apply, sd_natural, map_sub, mapCh_mapCh]
  kills _ := by simp [chainMap, sd_point]

def K (N : ℕ) : S.ch →+ S.ch :=
  (mapCh .fst).toAddMonoidHom.comp (input N).K

theorem K_natural (N) (hf : S.Map T f) (x) :
    K N (mapCh hf x) = mapCh hf (K N x) := by
  simp only [K, AddMonoidHom.comp_apply, DG.Hom.coe_toAddMonoidHom, (input N).K_natural,
    mapCh_mapCh]

theorem homotopy (N) (x : S.ch) :
    S.ch.d (K N x) = x - sd N x - K N (S.ch.d x) := by
  simp only [K, AddMonoidHom.comp_apply, DG.Hom.coe_toAddMonoidHom, DG.Hom.d_apply₀,
    (input N).homotopy, map_sub]
  congr 1
  simp only [input, DG.Hom.comp_apply, mapCh_mapCh]
  exact (congrArg (· (x - sd N x)) (mapCh_id S))

end Subdivision

open Filter Subdivision

theorem eventually_sd_mem [TopologicalSpace X] (hS : S.Map (space X) id)
    (A : AddSubgroup S.ch)
    (h : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ n (c : S.Cube n), Set.range c ⊆ U → c.gen ∈ A)
    (z : S.ch) : ∀ᶠ N in atTop, sd N z ∈ A := by
  induction z using chain_ind with
  | zero => simp
  | neg _ ih => simpa using ih
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with N a b
    rw [map_add]
    exact A.add_mem a b
  | gen n c =>
    choose U ho hu hg using h
    have clim : Continuous c := hS c.good
    have cover : Set.univ ⊆ ⋃ x, c ⁻¹' U x :=
      fun y _ => Set.mem_iUnion.mpr ⟨c y, hu _⟩
    filter_upwards [eventually_small (fun x => (ho x).preimage clim) cover] with N hN
    rw [sd_gen]
    refine A.sum_mem fun i _ => ?_
    obtain ⟨x,hx⟩ := hN i
    apply hg x
    rintro _ ⟨y,rfl⟩
    exact hx ⟨y,rfl⟩

/-- Small chains theorem, quotient-acyclicity formulation. -/
theorem small_resolve [TopologicalSpace Y] (hT : T.Map (space Y) id)
    (hf : S.Map T f)
    (h : ∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∀ n (c : T.Cube n), Set.range c ⊆ U → ∃ x, mapCh hf x = c.gen)
    {z : T.ch} {b} (hb : mapCh hf b = T.ch.d z) :
    ∃ w x, mapCh hf x = z - T.ch.d w := by
  obtain ⟨N,a,ha⟩ := (eventually_sd_mem hT
    (mapCh hf).toAddMonoidHom.range h z).exists
  change mapCh hf a = _ at ha
  refine ⟨K N z, a + K N b, ?_⟩
  rw [map_add, ha, homotopy, ← K_natural, hb]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
