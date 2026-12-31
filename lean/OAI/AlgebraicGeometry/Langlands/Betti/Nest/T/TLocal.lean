module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T
public import Mathlib.Topology.IsLocalHomeomorph

/-! # Nested cochains on open covers -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.T

open EtaleTheory Filter Topology
open Function hiding const
open Germ (const)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A B D A' B' D' : Ab} {m n : ℕ} {f : Y → X} {g : Z → Y}

abbrev coord (X : Type) [TopologicalSpace X] (A) (n) (x : X) := (const X A).row {x} n

def peek (x : X) (n) : (T X A).X n →+ coord X A n x :=
  (const X A).peek (Set.mem_univ _) _

lemma peek_bijective : Bijective (fun u (x : X) => peek (A := A) x n u) :=
  (const X A).peek_bijective

lemma ext {u v : (T X A).X n} (e : ∀ x, peek x n u = peek x n v) : u = v :=
  peek_bijective.1 (funext e)

def coordPull (A) (cf : Continuous f) (y) (n) : coord X A n (f y) →+ coord Y A n y :=
  (arrow cf (.id A)).at y n

lemma peek_pull (cf : Continuous f) (y u) :
    peek y n ((pull A cf).f n u) = coordPull A cf y n (peek (f y) n u) :=
  (arrow cf (.id A)).peek_map (by simp) (Set.mem_univ _) u

lemma coord_bijective (lf : IsLocalHomeomorph f) (y) :
    Bijective (coordPull A lf.continuous y n) := by
  let a := arrow lf.continuous (.id A)
  have h : Set.MapsTo f {y} {f y} := by simp
  refine ⟨a.injective h lf.map_nhds_eq (fun _ _ => id) (by simp), ?_⟩
  have l (y) (b : A) : ∃ c, a.a c - b ∈ (const Y A).ker y := ⟨b, sub_self b⟩
  cases n with
  | zero => exact a.surjective_nil h y rfl (l _)
  | succ n =>
    obtain ⟨u,o,yu,i⟩ := lf.isLocallyInjective y
    exact a.surjective_pos h u (by simpa using o.mem_nhds yu) i l

lemma pull_surj (cf : Continuous f) (i : Injective f) : Surjective ((pull A cf).f n) :=
  (arrow cf (.id A)).surjective_pos (by simp) Set.univ (fun _ _ => univ_mem)
    i.injOn (fun _ a => ⟨a, sub_self a⟩)

lemma pull_eq (lf : IsLocalHomeomorph f) {u v : (T X A).X n} :
    (pull A lf.continuous).f n u = (pull A lf.continuous).f n v ↔
    ∀ x ∈ Set.range f, peek x n u = peek x n v := by
  constructor
  · rintro h _ ⟨y,rfl⟩
    apply (coord_bijective (A := A) lf y).1
    rw [← peek_pull, ← peek_pull,h]
  · intro h
    exact ext fun y => by rw [peek_pull,peek_pull,h _ ⟨_,rfl⟩]

lemma pull_bijective (e : Y ≃ₜ X) : Bijective ((pull A e.continuous).f n) := by
  refine ⟨fun _ _ h => ext (fun x => ?_), pull_surj _ e.injective⟩
  exact (pull_eq e.isLocalHomeomorph).mp h x (e.surjective x)

lemma pull_qi (e : Y ≃ₜ X) : (pull A e.continuous).QI :=
  Cx.Hom.qi_of_bijective _ fun _ => pull_bijective e

lemma pull_pull_f (cf : Continuous f) (cg : Continuous g) (u) :
    (pull A cg).f n ((pull A cf).f n u) = (pull A (cf.comp cg)).f n u := by
  rw [pull_comp cf cg]; rfl

theorem mv {W : Type} [TopologicalSpace W] {i : Y → X} {j : Z → X}
    {a : W → Y} {b : W → Z}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (ha : IsOpenEmbedding a) (cb : Continuous b)
    (comm : i ∘ a = j ∘ b)
    (cover : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j)
    (inter : Set.range i ∩ Set.range j ⊆ Set.range (i ∘ a)) :
    Cx.MV (pull A hi.continuous) (pull A hj.continuous)
      (pull A ha.continuous) (pull A cb) := by
  classical
  have h := pull_congr (A := A) (cf := hi.continuous.comp ha.continuous)
    (cf' := hj.continuous.comp cb) (congrFun comm)
  intro n
  constructor
  · intro u v e
    refine ext fun x => ?_
    rcases cover x with h|h
    · exact (pull_eq hi.isLocalHomeomorph).mp (congrArg Prod.fst e) x h
    · exact (pull_eq hj.isLocalHomeomorph).mp (congrArg Prod.snd e) x h
  · rintro ⟨u,v⟩
    change (pull A _).f _ u - (pull A _).f _ v = 0 ↔
      ∃ w, ((pull A _).f n w, (pull A _).f n w) = (u,v)
    simp only [sub_eq_zero,Prod.mk.injEq]
    constructor
    · obtain ⟨u,rfl⟩ := pull_surj hi.continuous hi.injective u
      obtain ⟨v,rfl⟩ := pull_surj hj.continuous hj.injective v
      rw [pull_pull_f,pull_pull_f,← h]
      intro e
      obtain ⟨w,ew⟩ := peek_bijective.2 (fun x => if x ∈ Set.range i then peek x n u else peek x n v)
      replace ew := congrFun ew
      dsimp only at ew
      refine ⟨w,(pull_eq hi.isLocalHomeomorph).mpr (fun x hx => ?_),
        (pull_eq hj.isLocalHomeomorph).mpr (fun x hx => ?_)⟩
      · rw [ew,ite_eq_left hx]
      · rw [ew]
        split
        · rename_i k
          exact (pull_eq (hi.comp ha).isLocalHomeomorph).mp e x (inter ⟨k,hx⟩)
        · rfl
    · rintro ⟨w,rfl,rfl⟩
      rw [pull_pull_f,pull_pull_f,h]
  · intro u
    obtain ⟨v,e⟩ := pull_surj ha.continuous ha.injective u
    exact ⟨(v,0), show (pull A ha.continuous).f n v - (pull A cb).f n 0 = u by rw [e,map_zero,sub_zero]⟩

lemma via_res {s : Set X} (cf : Continuous f) (h : Set.MapsTo f Set.univ s) :
    pull A cf = ((arrow cf (.id A)).chain h).comp ((const X A).res (Set.subset_univ s)) := by
  ext n u; obtain ⟨_,rfl⟩ := surj u; rfl

lemma local_zero (u : (T X A).H 0) (x : X) :
    ∃ a, ∃ s ∈ 𝓝 x, ∀ {Y : Type} [TopologicalSpace Y] {f : Y → X} (cf : Continuous f),
      (∀ y, f y ∈ s) → (pull A cf).H 0 u = unit Y A a := by
  obtain ⟨a,s,o,hx,h,e⟩ := (const X A).local_zero Set.univ (x := x) univ_mem u
  refine ⟨a,s,o.mem_nhds hx, fun {_ _ f} cf k => ?_⟩
  rw [via_res cf (fun y _ => k y), Cx.Hom.comp_H,AddMonoidHom.comp_apply,e]
  rfl

lemma local_pos (u : (T X A).H (n+1)) (x : X) :
    ∃ s ∈ 𝓝 x, ∀ {Y : Type} [TopologicalSpace Y] {f : Y → X} (cf : Continuous f),
      (∀ y, f y ∈ s) → (pull A cf).H (n+1) u = 0 := by
  obtain ⟨s,o,hx,h,e⟩ := (const X A).local_pos Set.univ (x := x) univ_mem u
  refine ⟨s,o.mem_nhds hx, fun {_ _ f} c k => ?_⟩
  rw [via_res c (fun y _ => k y), Cx.Hom.comp_H,AddMonoidHom.comp_apply,e,map_zero]

lemma sub_empty [IsEmpty X] : Subsingleton ((T X A).X n) :=
  ⟨fun _ _ => ext (fun x => isEmptyElim x)⟩

lemma pos_pt [Unique X] (u : (T X A).H (n+1)) : u = 0 := by
  obtain ⟨s,h,e⟩ := local_pos u default
  have z := e continuous_id (fun y => by rw [Unique.eq_default y]; exact mem_of_mem_nhds h)
  rw [pull_id,Cx.Hom.id_H] at z; exact z

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.T
