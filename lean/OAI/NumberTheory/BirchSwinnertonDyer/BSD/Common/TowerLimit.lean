module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Towers and inverse limits

Concrete countable inverse limits. Includes the difference operator
surjectivity arguments needed for passage to cohomology.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Function

variable {X Y : ℕ → Type*} {A B : Type*}

/-- `A` identifies via `f` with the inverse limit of the tower with transitions `t`. -/
structure IsTowerLimit (t : ∀ n, X (n+1) → X n) (f : ∀ n, A → X n) : Prop where
  comm (n) (a : A) : t n (f (n+1) a) = f n a
  ext {a b : A} (h : ∀ n, f n a = f n b) : a = b
  exists_lift (x : ∀ n, X n) (h : ∀ n, t n (x (n+1)) = x n) :
    ∃ a, ∀ n, f n a = x n

namespace IsTowerLimit

variable {t : ∀ n, X (n+1) → X n} {f : ∀ n, A → X n}
  {s : ∀ n, Y (n+1) → Y n} {g : ∀ n, B → Y n}
  (h : IsTowerLimit t f)

include h in
lemma injective : Injective (fun a n ↦ f n a) :=
  fun _ _ e ↦ h.ext (congrFun e)

include h in
lemma transfer (e : B → A) (d : ∀ n, Y n → X n)
    (he : Bijective e) (hd : ∀ n, Injective (d n))
    (hg : ∀ n b, d n (g n b) = f n (e b))
    (hs : ∀ n y, d n (s n y) = t n (d (n+1) y)) :
    IsTowerLimit s g where
  comm n b := hd n (by rw [hs, hg, hg, h.comm])
  ext hb := he.1 (h.ext fun n ↦ by rw [← hg, ← hg, hb n])
  exists_lift y hy := by
    obtain ⟨a, ha⟩ := h.exists_lift (fun n ↦ d n (y n)) (fun n ↦ by rw [← hs, hy])
    obtain ⟨b, rfl⟩ := he.2 a
    exact ⟨b, fun n ↦ hd n (by rw [hg, ha])⟩

include h in
lemma of_equiv (e : B ≃ A) (d : ∀ n, Y n ≃ X n)
    (hg : ∀ n b, d n (g n b) = f n (e b))
    (hs : ∀ n y, d n (s n y) = t n (d (n+1) y)) :
    IsTowerLimit s g :=
  h.transfer e _ e.bijective (fun n ↦ (d n).injective) hg hs

lemma of_subsingleton [Subsingleton A] [Nonempty A] [∀ n, Subsingleton (X n)] :
    IsTowerLimit t f where
  comm _ _ := Subsingleton.elim ..
  ext _ := Subsingleton.elim ..
  exists_lift _ _ := ⟨Classical.ofNonempty, fun _ ↦ Subsingleton.elim ..⟩

include h in
lemma prod (h' : IsTowerLimit s g) :
    IsTowerLimit (fun n ↦ Prod.map (t n) (s n)) (fun n ↦ Prod.map (f n) (g n)) where
  comm n x := Prod.ext (h.comm n x.1) (h'.comm n x.2)
  ext hx := Prod.ext (h.ext fun n ↦ congrArg Prod.fst (hx n)) (h'.ext fun n ↦ congrArg Prod.snd (hx n))
  exists_lift x hx := by
    obtain ⟨a, ha⟩ := h.exists_lift (fun n ↦ (x n).1) (fun n ↦ congrArg Prod.fst (hx n))
    obtain ⟨b, hb⟩ := h'.exists_lift (fun n ↦ (x n).2) (fun n ↦ congrArg Prod.snd (hx n))
    exact ⟨(a,b), fun n ↦ Prod.ext (ha n) (hb n)⟩

lemma pi {ι : Type*} {X : ι → ℕ → Type*} {A : ι → Type*}
    {t : ∀ i n, X i (n+1) → X i n} {f : ∀ i n, A i → X i n}
    (h : ∀ i, IsTowerLimit (t i) (f i)) :
    IsTowerLimit (fun n ↦ Pi.map fun i ↦ t i n) (fun n ↦ Pi.map fun i ↦ f i n) where
  comm n x := funext fun i ↦ (h i).comm n (x i)
  ext hx := funext fun i ↦ (h i).ext fun n ↦ congrFun (hx n) i
  exists_lift x hx := by
    choose a ha using fun i ↦ (h i).exists_lift (fun n ↦ x n i) (fun n ↦ congrFun (hx n) i)
    exact ⟨a, fun n ↦ funext fun i ↦ ha i n⟩

variable [TopologicalSpace A] [CompactSpace A]
  [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]

lemma of_compact
    (hw : ∀ n a, t n (f (n+1) a) = f n a)
    (he : ∀ {a b}, (∀ n, f n a = f n b) → a = b)
    (hs : ∀ n, Surjective (f n)) (hc : ∀ n, Continuous (f n)) :
    IsTowerLimit t f where
  comm := hw
  ext := he
  exists_lift x hx := by
    let s (n) := {a | f n a = x n}
    have hd (n) : s (n+1) ⊆ s n := by
      intro a ha
      change f (n+1) a = x (n+1) at ha
      change f n a = x n
      rw [← hw, ha, hx]
    have hcl (n) : IsClosed (s n) := isClosed_eq (hc n) continuous_const
    obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      s hd (fun n ↦ hs n (x n)) (hcl 0).isCompact hcl
    exact ⟨a, Set.mem_iInter.mp ha⟩

variable [TopologicalSpace B]

include h in
lemma continuous_iff (hc : ∀ n, Continuous (f n)) (u : B → A) :
    Continuous u ↔ ∀ n, Continuous (f n ∘ u) :=
  let he := (continuous_pi hc).isClosedEmbedding h.injective
  he.isEmbedding.continuous_iff.trans continuous_pi_iff

include h in
lemma continuousMap (hc : ∀ n, Continuous (f n)) (ht : ∀ n, Continuous (t n)) :
    IsTowerLimit
      (fun n (x : C(B, X (n+1))) ↦ (⟨t n ∘ x, (ht n).comp x.continuous⟩ : C(B, X n)))
      (fun n (a : C(B, A)) ↦ (⟨f n ∘ a, (hc n).comp a.continuous⟩ : C(B, X n))) where
  comm n a := ContinuousMap.ext fun b ↦ h.comm n (a b)
  ext ha := ContinuousMap.ext fun b ↦ h.ext fun n ↦ DFunLike.congr_fun (ha n) b
  exists_lift x hx := by
    choose a ha using fun b ↦ h.exists_lift (fun n ↦ x n b)
      (fun n ↦ DFunLike.congr_fun (hx n) b)
    have ca : Continuous a := by
      rw [h.continuous_iff hc]
      intro n
      rw [show f n ∘ a = x n from funext fun b ↦ ha b n]
      exact (x n).continuous
    exact ⟨⟨a,ca⟩, fun n ↦ ContinuousMap.ext fun b ↦ ha b n⟩

end IsTowerLimit

/-- Compactness threading lemma: finite segments solved backwards. -/
lemma exists_thread [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, T2Space (X n)] [∀ n, Nonempty (X n)]
    (t : ∀ n, X (n+1) → X n) (ht : ∀ n, Continuous (t n)) :
    ∃ x : ∀ n, X n, ∀ n, t n (x (n+1)) = x n := by
  let s (m : ℕ) := {x : ∀ n, X n | ∀ n < m, t n (x (n+1)) = x n}
  have hd (m) : s (m+1) ⊆ s m := fun _ h n hn ↦ h n (Nat.lt_succ_of_lt hn)
  have hc (m) : IsClosed (s m) := by
    simp only [s, _root_.Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((ht n).comp (continuous_apply _)) (continuous_apply _)
  have hex (m) (a : X m) : ∃ x ∈ s m, x m = a := by
    induction m with
    | zero =>
      exact ⟨update (fun _ ↦ Classical.ofNonempty) 0 a, fun n hn ↦ by omega, update_self ..⟩
    | succ m ih =>
      obtain ⟨x, hx, ha⟩ := ih (t m a)
      refine ⟨update x (m+1) a, fun n hn ↦ ?_, update_self ..⟩
      rw [update_of_ne (show n ≠ m+1 by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h|rfl
      · rw [update_of_ne (show n+1 ≠ m+1 by omega)]
        exact hx n h
      · rw [update_self, ha]
  have hne (m) : (s m).Nonempty := by
    obtain ⟨x,hx,_⟩ := hex m Classical.ofNonempty
    exact ⟨x,hx⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hd hne (hc 0).isCompact hc
  exact ⟨x, fun n ↦ Set.mem_iInter.mp hx (n+1) n (Nat.lt_succ_self n)⟩

lemma exists_thread_finite [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (t : ∀ n, X (n+1) → X n) :
    ∃ x : ∀ n, X n, ∀ n, t n (x (n+1)) = x n := by
  let inst (n) : TopologicalSpace (X n) := ⊥
  have disc (n) : DiscreteTopology (X n) := ⟨rfl⟩
  exact exists_thread t fun _ ↦ continuous_of_discreteTopology

variable [∀ n, AddCommGroup (X n)] (t : ∀ n, X (n+1) → X n)

lemma exists_solution_finite [∀ n, Finite (X n)] (y : ∀ n, X n) :
    ∃ x : ∀ n, X n, ∀ n, x n - t n (x (n+1)) = y n := by
  obtain ⟨x,hx⟩ := exists_thread_finite (fun n a ↦ y n + t n a)
  exact ⟨x, fun n ↦ sub_eq_iff_eq_add.mpr (hx n).symm⟩

lemma exists_solution_surjective (h : ∀ n, Surjective (t n)) (y : ∀ n, X n) :
    ∃ x : ∀ n, X n, ∀ n, x n - t n (x (n+1)) = y n := by
  choose s hs using h
  let x : ∀ n, X n := Nat.rec 0 (fun n a ↦ s n (a - y n))
  refine ⟨x, fun n ↦ ?_⟩
  change x n - t n (s n (x n - y n)) = y n
  rw [hs, sub_sub_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
