module

public import OAI.NumberTheory.BSD.C11.D.Random.Core
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

/-!
# Row calculus

The passage from a test (choice of one cut at each site) to a
section cut is a right adjoint. In particular it preserves meets, so
the resulting rank is supermodular. We also give bounds for its
variation when the tests change at finitely many sites. Finally
we record functoriality under row embeddings.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

namespace Row

variable {T : Type} {C : Stage} {V : C.Obj}

section Sec
variable [C.Full] (A : Row T V) {Z : A.W.Cut} {U U' : T → V.Cut}

theorem le_sec : Z ≤ A.sec U ↔ ∀ t, (A.eval t).map Z ≤ U t := by
  rw [sec, le_iInf_iff]
  exact forall_congr' fun t => ((A.eval t).gc _ _).symm

theorem gc : GaloisConnection (fun Z t => (A.eval t).map Z) A.sec :=
  fun _ _ => A.le_sec.symm

@[gcongr] theorem sec_mono : Monotone A.sec := A.gc.monotone_u

@[gcongr] theorem image_mono (h : U ≤ U') : A.image U ≤ A.image U' :=
  fun t => (A.eval t).map_mono (A.sec_mono h)

theorem sec_inf (U U' : T → V.Cut) :
    A.sec (U ⊓ U') = A.sec U ⊓ A.sec U' := A.gc.u_inf

theorem sec_iInf {ι : Sort*} (U : ι → T → V.Cut) :
    A.sec (⨅ i, U i) = ⨅ i, A.sec (U i) := A.gc.u_iInf

@[simp] theorem sec_top : A.sec ⊤ = ⊤ := A.gc.u_top

theorem image_le (U : T → V.Cut) : A.image U ≤ U :=
  A.le_sec.mp le_rfl

@[simp] theorem sec_image (U : T → V.Cut) :
    A.sec (A.image U) = A.sec U :=
  le_antisymm (A.sec_mono (A.image_le U)) ((A.gc _ _).mp le_rfl)

theorem sec_le_sec : A.sec U ≤ A.sec U' ↔ A.image U ≤ U' :=
  A.le_sec

theorem len_sec_super (U U' : T → V.Cut) :
    len (A.sec U) + len (A.sec U') ≤ len (A.sec (U ⊓ U')) + len (A.sec (U ⊔ U')) := by
  rw [← len_val, sec_inf]
  exact add_le_add le_rfl (len_mono (sup_le (A.sec_mono le_sup_left)
    (A.sec_mono le_sup_right)))

theorem gap_map_eval_le (Z : A.W.Cut) (U : T → V.Cut) (t : T) :
    gap ((A.eval t).map Z) (U t) ≤ gap Z (A.sec U) := by
  rw [Stage.Obj.Hom.gap_map]
  exact gap_anti_right _ (iInf_le _ t)

theorem gap_image_le (U U' : T → V.Cut) (t : T) :
    gap (A.image U t) (U' t) ≤ gap (A.sec U) (A.sec U') :=
  A.gap_map_eval_le _ _ _

end Sec

section Thru
variable [C.Full] (A : Row T V) {Z : A.W.Cut} {Y : V.Cut}

theorem le_thru : Z ≤ A.thru Y ↔ ∀ t, (A.eval t).map Z ≤ Y :=
  A.le_sec

theorem map_eval_thru_le (Y : V.Cut) (t : T) :
    (A.eval t).map (A.thru Y) ≤ Y :=
  A.le_thru.mp le_rfl t

@[gcongr] theorem thru_mono : Monotone A.thru :=
  fun _ _ h => A.sec_mono (fun _ => h)

theorem thru_inf (Y Y' : V.Cut) :
    A.thru (Y ⊓ Y') = A.thru Y ⊓ A.thru Y' := A.sec_inf _ _

@[simp] theorem thru_top : A.thru ⊤ = ⊤ := A.sec_top

theorem len_thru_super (Y Y' : V.Cut) :
    len (A.thru Y) + len (A.thru Y') ≤
      len (A.thru (Y ⊓ Y')) + len (A.thru (Y ⊔ Y')) :=
  A.len_sec_super _ _

end Thru

section Test
variable [C.Full] (A : Row T V) {Z : A.W.Cut} {Y : V.Cut} {J : Finset T}

theorem le_test : Z ≤ A.test J Y ↔ ∀ t ∈ J, (A.eval t).map Z ≤ Y := by
  classical
  rw [test, A.le_sec]
  exact forall_congr' fun t => by by_cases h : t ∈ J <;> simp [h]

theorem map_eval_test_le (Y : V.Cut) (t : T) (ht : t ∈ J) :
    (A.eval t).map (A.test J Y) ≤ Y :=
  A.le_test.mp le_rfl t ht

@[gcongr] theorem test_mono (J : Finset T) : Monotone (A.test J) :=
  fun _ _ h => A.le_test.mpr fun _ ht => (A.map_eval_test_le _ _ ht).trans h

theorem test_anti {K : Finset T} (h : J ⊆ K) (Y : V.Cut) :
    A.test K Y ≤ A.test J Y :=
  A.le_test.mpr fun _ ht => A.map_eval_test_le _ _ (h ht)

theorem thru_le_test (J : Finset T) (Y : V.Cut) :
    A.thru Y ≤ A.test J Y :=
  A.le_test.mpr fun _ _ => A.map_eval_thru_le _ _

theorem test_inf (J : Finset T) (Y Y' : V.Cut) :
    A.test J (Y ⊓ Y') = A.test J Y ⊓ A.test J Y' := by
  apply le_antisymm (le_inf (A.test_mono J inf_le_left) (A.test_mono J inf_le_right))
  exact A.le_test.mpr fun t ht => le_inf
    (((A.eval t).map_mono inf_le_left).trans (A.map_eval_test_le _ _ ht))
    (((A.eval t).map_mono inf_le_right).trans (A.map_eval_test_le _ _ ht))

@[simp] theorem test_top (J : Finset T) : A.test J ⊤ = ⊤ :=
  top_le_iff.mp (A.le_test.mpr fun _ _ => le_top)

theorem len_test_super (J : Finset T) (Y Y' : V.Cut) :
    len (A.test J Y) + len (A.test J Y') ≤
      len (A.test J (Y ⊓ Y')) + len (A.test J (Y ⊔ Y')) := by
  rw [← len_val, test_inf]
  exact add_le_add le_rfl (len_mono (sup_le (A.test_mono _ le_sup_left)
    (A.test_mono _ le_sup_right)))

@[simp] theorem test_empty (Y : V.Cut) : A.test ∅ Y = ⊤ := by
  simp only [← top_le_iff, le_test, Finset.notMem_empty, IsEmpty.forall_iff, implies_true]

theorem test_singleton (t : T) (Y : V.Cut) :
    A.test {t} Y = (A.eval t).comap Y := by
  apply eq_of_forall_le_iff
  intro Z
  rw [le_test, ← (A.eval t).gc]
  simp

theorem test_union [DecidableEq T] (J K : Finset T) (Y : V.Cut) :
    A.test (J ∪ K) Y = A.test J Y ⊓ A.test K Y := by
  apply eq_of_forall_le_iff
  intro Z
  simp only [le_inf_iff, le_test, Finset.mem_union, or_imp, forall_and]

theorem test_insert [DecidableEq T] (J : Finset T) (t : T) (Y : V.Cut) :
    A.test (insert t J) Y = (A.eval t).comap Y ⊓ A.test J Y := by
  simpa only [Finset.singleton_union, test_singleton] using A.test_union {t} J Y

theorem mem_test {x : A.W} : x ∈ A.test J Y ↔ ∀ t ∈ J, A.eval t x ∈ Y := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert t J _ ih => simp [test_insert, ih]

theorem iInf_test (Y : V.Cut) : (⨅ J, A.test J Y) = A.thru Y := by
  apply le_antisymm ?_ (le_iInf fun J => A.thru_le_test J Y)
  refine A.le_thru.mpr fun t => ?_
  exact A.le_test.mp (iInf_le (fun J => A.test J Y) {t}) t (Finset.mem_singleton_self t)

theorem tendsto_test (Y : V.Cut) :
    Tendsto (fun J => A.test J Y) atTop (𝓝 (A.thru Y)) := by
  rw [← iInf_test]
  exact tendsto_atTop_iInf (fun _ _ h => A.test_anti h Y)

end Test

theorem gap_biInf_le {ι L : Type*} [RankLat L]
    (x : L) (s : Finset ι) (y : ι → L) :
    gap x (⨅ i ∈ s, y i) ≤ ∑ i ∈ s, gap x (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_of_le le_top]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.iInf_insert]
    refine le_trans ?_ (add_le_add le_rfl ih)
    simpa only [inf_idem] using gap_inf_le x x (y i) (⨅ j ∈ s, y j)

theorem gap_iInf_le {ι L : Type*} [Fintype ι] [RankLat L] (x : L) (y : ι → L) :
    gap x (⨅ i, y i) ≤ ∑ i, gap x (y i) := by
  simpa using gap_biInf_le x Finset.univ y

section Gap
variable [C.Full] (A : Row T V) {Z : A.W.Cut} {U U' : T → V.Cut}

/-- Cost of finitely many constraints. -/
theorem gap_sec_le (J : Finset T) (h : ∀ t ∉ J, (A.eval t).map Z ≤ U t) :
    gap Z (A.sec U) ≤ ∑ t ∈ J, gap ((A.eval t).map Z) (U t) := by
  suffices hle : Z ⊓ (⨅ t ∈ J, (A.eval t).comap (U t)) ≤ A.sec U by
    apply (gap_anti_right Z hle).trans
    rw [gap_inf]
    simp only [Stage.Obj.Hom.gap_map]
    exact gap_biInf_le Z J _
  apply le_iInf
  intro t
  by_cases ht : t ∈ J
  · exact inf_le_right.trans (iInf₂_le t ht)
  · exact inf_le_left.trans (((A.eval t).gc _ _).mp (h t ht))

theorem gap_sec_le_sum_image (J : Finset T) (h : ∀ t ∉ J, U t ≤ U' t) :
    gap (A.sec U) (A.sec U') ≤ ∑ t ∈ J, gap (A.image U t) (U' t) :=
  A.gap_sec_le J fun t ht => (A.image_le U t).trans (h t ht)

theorem gap_sec_le_sum (J : Finset T) (h : ∀ t ∉ J, U t ≤ U' t) :
    gap (A.sec U) (A.sec U') ≤ ∑ t ∈ J, gap (U t) (U' t) :=
  (A.gap_sec_le_sum_image J h).trans
    (Finset.sum_le_sum fun t _ => gap_mono_left (A.image_le U t) _)

/-- Exact cost of a single constraint (in gap form). -/
theorem gap_sec_single (t : T) (h : ∀ t' ≠ t, U t' ≤ U' t') :
    gap (A.sec U) (A.sec U') = gap (A.image U t) (U' t) := by
  refine le_antisymm ?_ (A.gap_image_le U U' t)
  simpa using A.gap_sec_le_sum_image {t}
    (show ∀ t' ∉ ({t} : Finset T), U t' ≤ U' t' from by simpa using h)

theorem gap_test_le_sum (Z : A.W.Cut) (J : Finset T) (Y : V.Cut) :
    gap Z (A.test J Y) ≤ ∑ t ∈ J, gap ((A.eval t).map Z) Y := by
  classical
  rw [test]
  refine (A.gap_sec_le J (by intro t ht; simp [ht])).trans ?_
  exact Finset.sum_le_sum fun t ht => by simp [ht]

theorem gap_test_le (J : Finset T) (Y Y' : V.Cut) :
    gap (A.test J Y) (A.test J Y') ≤ J.card * gap Y Y' := by
  refine (A.gap_test_le_sum _ _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun t ht => gap_mono_left (A.map_eval_test_le _ _ ht) _

theorem dist_test_le (J : Finset T) (Y Y' : V.Cut) :
    dist (A.test J Y) (A.test J Y') ≤ J.card * dist Y Y' := by
  simp only [dist_eq_d1, d1_eq, mul_add]
  exact add_le_add (A.gap_test_le ..) (A.gap_test_le ..)

theorem lipschitz_test (J : Finset T) : LipschitzWith J.card (A.test J) :=
  .of_dist_le_mul fun Y Y' => by simpa using A.dist_test_le J Y Y'

@[fun_prop] theorem continuous_test (J : Finset T) : Continuous (A.test J) :=
  (A.lipschitz_test J).continuous

end Gap

namespace IsEmbedding

variable {A B : Row T V} {ρ : T → T} {S : Set T} {f : A.W ⟶ₒ B.W}
variable (e : IsEmbedding A B ρ S f)
include e

theorem len_map (Z : A.W.Cut) : len (f.map Z) = len Z :=
  Stage.Obj.Hom.len_map_of_injective e.inj Z

/-- At a site preserved by the embedding, the evaluation image is unchanged. -/
theorem map_eval_map (t : T) (ht : t ∈ S) (Z : A.W.Cut) :
    (B.eval t).map (f.map Z) = (A.eval (ρ t)).map Z := by
  apply eq_of_forall_ge_iff
  intro Y
  rw [(B.eval t).gc, f.gc, (A.eval (ρ t)).gc, e.onArg t ht]

theorem map_eval_map_off (t : T) (ht : t ∉ S) (Z : A.W.Cut) :
    (B.eval t).map (f.map Z) = ⊥ := by
  apply le_bot_iff.mp
  rw [(B.eval t).gc, f.gc]
  exact fun x _ => e.offArg t ht x

theorem lift_zero (t : T) (x : A.W)
    (h : t ∈ S → A.eval (ρ t) x = 0) :
    B.eval t (f x) = 0 := by
  by_cases ht : t ∈ S
  · change x ∈ f.comap ((B.eval t).comap ⊥)
    rw [e.onArg t ht]
    exact h ht
  · exact e.offArg t ht x

theorem trans {D : Row T V} {ρ' : T → T} {S' : Set T} {g : B.W ⟶ₒ D.W}
    (e' : IsEmbedding B D ρ' S' g) :
    IsEmbedding A D (ρ ∘ ρ') (S' ∩ ρ' ⁻¹' S) (g.comp f) where
  inj := e'.inj.comp e.inj
  onArg t ht Y := by
    rw [Stage.Obj.Hom.comp_comap, e'.onArg t ht.1]
    exact e.onArg _ ht.2 Y
  offArg t ht x := e'.lift_zero t _ fun ht' =>
    e.offArg (ρ' t) (fun h => ht ⟨ht', h⟩) x

omit e in
theorem refl (A : Row T V) :
    IsEmbedding A A id Set.univ A.W.id where
  inj := Function.injective_id
  onArg _ _ _ := rfl
  offArg _ h := False.elim (h (Set.mem_univ _))

variable [C.Full] {U U' : T → V.Cut}

theorem map_le_sec {Z : A.W.Cut} :
    f.map Z ≤ B.sec U' ↔ ∀ t ∈ S, (A.eval (ρ t)).map Z ≤ U' t := by
  rw [B.le_sec]
  constructor
  · intro h t ht
    rw [← e.map_eval_map t ht]
    exact h t
  · intro h t
    by_cases ht : t ∈ S
    · rw [e.map_eval_map t ht]
      exact h t ht
    · rw [e.map_eval_map_off t ht]; exact bot_le

theorem map_sec_le (h : ∀ t ∈ S, U (ρ t) ≤ U' t) :
    f.map (A.sec U) ≤ B.sec U' :=
  e.map_le_sec.mpr fun t ht => (A.image_le U (ρ t)).trans (h t ht)

theorem len_sec_le (h : ∀ t ∈ S, U (ρ t) ≤ U' t) :
    len (A.sec U) ≤ len (B.sec U') := by
  rw [← e.len_map]
  exact len_mono (e.map_sec_le h)

theorem image_le (h : ∀ t ∈ S, U (ρ t) ≤ U' t) (t : T) (ht : t ∈ S) :
    A.image U (ρ t) ≤ B.image U' t := by
  rw [image, image, ← e.map_eval_map t ht]
  exact (B.eval t).map_mono (e.map_sec_le h)

omit [C.Full] in
theorem map_eval_comap_le (t : T) (ht : t ∈ S) (Z : B.W.Cut) :
    (A.eval (ρ t)).map (f.comap Z) ≤ (B.eval t).map Z := by
  rw [← e.map_eval_map t ht]
  exact (B.eval t).map_mono (f.gc.l_u_le Z)

theorem map_thru_le (Y : V.Cut) :
    f.map (A.thru Y) ≤ B.thru Y :=
  e.map_sec_le (U := fun _ => Y) (U' := fun _ => Y) fun _ _ => le_rfl

end IsEmbedding

namespace IsEmbedding

variable [C.Full] {A B : Row T V} {S : Set T} {f : A.W ⟶ₒ B.W}
variable (e : IsEmbedding A B id S f)
include e

theorem len_sec_le_id (U : T → V.Cut) :
    len (A.sec U) ≤ len (B.sec U) :=
  e.len_sec_le fun _ _ => le_rfl

theorem image_le_id (U : T → V.Cut) (t : T) (ht : t ∈ S) :
    A.image U t ≤ B.image U t :=
  e.image_le (U := U) (U' := U) (fun _ _ => le_rfl) t ht

theorem map_test_le (J : Finset T) (Y : V.Cut) :
    f.map (A.test J Y) ≤ B.test J Y := by
  rw [test, test]
  exact e.map_sec_le fun _ _ => le_rfl

/-- Pull back a finite test along an embedding preserving all test sites. -/
theorem comap_test {J : Finset T} (h : ∀ t ∈ J, t ∈ S) (Y : V.Cut) :
    f.comap (B.test J Y) = A.test J Y :=
  le_antisymm
    (A.le_test.mpr fun t ht =>
      (e.map_eval_comap_le t (h t ht) _).trans (B.map_eval_test_le _ _ ht))
    ((f.gc _ _).mp (e.map_test_le _ _))

end IsEmbedding

end Row
end OAI.NumberTheory.BSD.C11.D
