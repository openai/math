module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.TLocal
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Low-degree cochains -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.T

open EtaleTheory Filter Topology
open Function hiding const
open Germ (const)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A B D A' B' D' : Ab} {m n : ℕ} {f : Y → X} {g : Z → Y}

def fn : (X → A) →+ (T X A).X 0 :=
  (q 0).comp ⟨⟨fun u t => u (t 0),rfl⟩,fun _ _ => rfl⟩

lemma fn_apply (u : X → A) : fn u = q 0 (fun t => u (t 0)) := rfl

lemma fn_bijective : Bijective (fn (X := X) (A := A)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u
    rw [fn_apply,zero,Often.cons]
    exact fun h => funext fun x => Near.nil.mp (h x)
  · intro v
    obtain ⟨v,rfl⟩ := surj v
    refine ⟨fun x => v (fun _ => x), ?_⟩
    rw [fn_apply]
    exact congrArg (q 0) (funext fun t => congrArg v (funext fun i => by fin_cases i; rfl))

lemma peek_fn (u v : X → A) (x : X) :
    peek x 0 (fn u) = peek x 0 (fn v) ↔ u x = v x := by
  change (const X A).cst {x} 0 (u x) = (const X A).cst {x} 0 (v x) ↔ _
  rw [← sub_eq_zero, ← map_sub,Germ.cst_nil_zero]
  simp [const, sub_eq_zero]

lemma pull_fn (cf : Continuous f) (u) :
    (pull A cf).f 0 (fn u) = fn (u ∘ f) := rfl

lemma coeff_fn (a : A →+ B) (u) :
    (coeff X a).f 0 (fn u) = fn (a ∘ u) := rfl

lemma d_fn (u) :
    (T X A).d 0 (fn u) = q 1 (fun t => u (t 1) - u (t 0)) := by
  change ((const X A).co Set.univ).alt 1 _ =
    q 1 ((fun t => u (t 1)) - (fun t => u (t 0)))
  rw [CoAb.alt_apply, Finset.sum_range_succ, Finset.sum_range_one,
    sgn_zero, show sgn 1 = -1 by rw [sgn_succ 0,sgn_zero], neg_smul,
    one_smul,one_smul,map_sub,sub_eq_add_neg]
  rfl

lemma d_fn_zero (u) : (T X A).d 0 (fn u) = 0 ↔ IsLocallyConstant u := by
  rw [d_fn, zero, Often.cons, IsLocallyConstant.iff_eventually_eq]
  simp only [Near.cons, Near.nil, sub_eq_zero]
  rfl

lemma unit_cls (a) :
    unit X A a = (T X A).cls (fn (fun _ => a)) ((const X A).d_cst ..) := rfl

lemma unit_surj [PreconnectedSpace X] : Surjective (unit X A) := by
  intro u
  induction u using Cx.induction with
  | cls u hu =>
    obtain ⟨u,rfl⟩ := fn_bijective.2 u
    have : ∃ a, (fun _ => a) = u := by
      cases isEmpty_or_nonempty X
      · exact ⟨0,funext fun x => isEmptyElim x⟩
      · obtain ⟨x⟩ := ‹Nonempty X›
        exact ⟨u x,funext (((d_fn_zero _).mp hu).apply_eq_of_preconnectedSpace x)⟩
    obtain ⟨a,rfl⟩ := this
    exact ⟨a,rfl⟩

lemma unit_bijective [ConnectedSpace X] : Bijective (unit X A) :=
  ⟨unit_inj X,unit_surj⟩

lemma unique_fn [PreconnectedSpace X] {u v}
    (e : (T X A).d 0 (fn u) = (T X A).d 0 (fn v))
    (x) (h : u x = v x) : u = v := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, d_fn_zero] at e
  exact funext fun y => sub_eq_zero.mp ((e.apply_eq_of_preconnectedSpace y x).trans
    (sub_eq_zero.mpr h))

lemma primitive {u} {hu} (h : (T X A).cls (i := 1) u hu = 0) (x : X) :
    ∃ v, (T X A).d 0 (fn v) = u ∧ v x = 0 := by
  obtain ⟨v,rfl⟩ := (T X A).exact_of_cls h
  obtain ⟨v,rfl⟩ := fn_bijective.2 v
  exact ⟨v - (fun _ => v x), by rw [map_sub,map_sub]; simp [d_fn]; exact map_zero _, sub_self _⟩

/-- H¹ is detected on a directed connected open cover. -/
lemma directed_open {ι : Type*} (s : ι → Set X) (o : ∀ i, IsOpen (s i))
    (dir : Directed (· ⊆ ·) s) (cover : ∀ y, ∃ i, y ∈ s i)
    (conn : ∀ i, PreconnectedSpace (s i)) (x) (hx : ∀ i, x ∈ s i)
    (u : (T X A).H 1)
    (h : ∀ i, (pull A (show Continuous ((↑) : s i → X) from continuous_subtype_val)).H 1 u = 0) :
    u = 0 := by
  induction u using Cx.induction with
  | cls u hu =>
    simp only [Cx.Hom.H_cls] at h
    choose v e z using fun i => primitive (h i) ⟨x,hx i⟩
    have mono {i j} (r : s i ⊆ s j) : v i = v j ∘ Set.inclusion r := by
      have : PreconnectedSpace (s i) := conn i
      refine unique_fn ?_ ⟨x,hx i⟩ ((z i).trans (z j).symm)
      rw [e, ← pull_fn (continuous_inclusion r), Cx.Hom.comm, e, pull_pull_f]
    choose I hI using fun y => cover y
    let w y := v (I y) ⟨y,hI y⟩
    have hw i : w ∘ ((↑) : s i → X) = v i := by
      funext y
      obtain ⟨_,a,b⟩ := dir (I y) i
      dsimp [w]
      rw [mono a,mono b]
      rfl
    rw [← (T X A).cls_d (fn w)]
    refine (T X A).cls_congr (ext fun y => ?_)
    obtain ⟨i,yi⟩ := cover y
    refine (pull_eq (o i).isOpenEmbedding_subtypeVal.isLocalHomeomorph).mp ?_
      y ⟨⟨y,yi⟩,rfl⟩
    rw [← Cx.Hom.comm,pull_fn,hw,e]

lemma coeff_inj_succ {a : A →+ B} (ha : Injective a)
    (h : ∀ D, ∀ u : (T X D).H n, u = 0) :
    Injective ((coeff X a).H (n+1)) := by
  let D := Ab.of (B ⧸ a.range)
  let b : B →+ D := QuotientAddGroup.mk' _
  have s := ses (X := X) (a := a) (b := b)
    ⟨ha,fun _ => QuotientAddGroup.eq_zero_iff _, QuotientAddGroup.mk'_surjective _⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro u e
  obtain ⟨v,rfl⟩ := (s.exact_left n u).mp e
  rw [h D v,map_zero]

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.T
