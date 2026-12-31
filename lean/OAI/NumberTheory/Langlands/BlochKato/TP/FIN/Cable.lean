module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob

/-!
# Assembling local differential solutions

Ambient principal parts P,Q (vertex products and edge products respectively).
At each place a valid subspace of Q is defined using globally liftable
tuples in the sum of unobservable pieces. This basic wrapper lets us
handle each place separately, including the differentiated period at p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function
open scoped Classical

variable {R M V : Type} [Ring R]

def pile [AddCommGroup M] [Module R M] [Fintype V]
    (m : V → Submodule R M) : Submodule R M where
  carrier := {x | ∃ z : V → M, (∀ v, z v ∈ m v) ∧ ∑ v, z v = x}
  add_mem' := by
    rintro x y ⟨a,h,rfl⟩ ⟨b,k,rfl⟩
    exact ⟨a+b,fun i => (m i).add_mem (h i) (k i),by simp [Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩
  smul_mem' := by
    rintro c x ⟨a,h,rfl⟩
    exact ⟨c • a,fun i => (m i).smul_mem _ (h i),by simp [Finset.smul_sum]⟩

lemma mem_pile [AddCommGroup M] [Module R M] [Fintype V]
    (m : V → Submodule R M) (x) :
    x ∈ pile m ↔ ∃ z : V → M, (∀ v, z v ∈ m v) ∧ ∑ v, z v = x := Iff.rfl

lemma single_pile [AddCommGroup M] [Module R M] [Fintype V]
    (m : V → Submodule R M) (i) : m i ≤ pile m := by
  intro x hx
  refine ⟨fun v => if v=i then x else 0,?_, by simp⟩
  intro v
  dsimp
  split
  · subst v
    exact hx
  · exact Submodule.zero_mem _

lemma pile_pi {ι : Type} {P : ι → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [Fintype V]
    (m : ∀ i, V → Submodule R (P i)) :
    pile (fun v => Submodule.pi Set.univ fun i => m i v) =
      Submodule.pi Set.univ (fun i => pile (m i)) := by
  apply le_antisymm
  · rintro _ ⟨a,h,rfl⟩ i _
    exact ⟨fun v => a v i,fun v => h v i trivial, by simp⟩
  · intro x hx
    have h (i) := (mem_pile ..).mp (hx i trivial)
    choose a k e using h
    exact ⟨fun v i => a i v, fun v i _ => k i v, by ext i; simp [e]⟩

/-- Trunk data at fixed depth. -/
structure Cable (P Q : Ob R) (V : Type) where
  d : P →ₗ[R] Q
  port : V → Submodule R P
  wire : V → Submodule R Q

namespace Cable

variable {P Q : Ob R} [Fintype V] (C : Cable P Q V)

def read := pile C.port
def obs := pile C.wire

def Valid (v : V) (y : Q) : Prop :=
  ∃ z : V → Q, (∀ i, z i ∈ C.wire i) ∧ (∑ i, z i) ∈ LinearMap.range C.d ∧ z v = y


def valid (v : V) : Submodule R Q where
  carrier := {y | C.Valid v y}
  add_mem' := by
    rintro _ _ ⟨a,h,g,rfl⟩ ⟨b,k,w,rfl⟩
    refine ⟨a+b,fun i => (C.wire i).add_mem (h i) (k i),?_,rfl⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact add_mem g w
  zero_mem' := ⟨0,fun _ => Submodule.zero_mem _,by simp,rfl⟩
  smul_mem' := by
    rintro c _ ⟨a,h,g,rfl⟩
    refine ⟨c • a,fun i => (C.wire i).smul_mem _ (h i),?_,rfl⟩
    simp only [Pi.smul_apply, ←Finset.smul_sum]
    exact Submodule.smul_mem _ _ g

lemma valid_le (v) : C.valid v ≤ C.wire v := by
  rintro _ ⟨_,h,_,rfl⟩
  exact h v

lemma valid_d {v x} (h : C.d x ∈ C.wire v) : C.d x ∈ C.valid v := by
  refine ⟨fun i => if i=v then C.d x else 0,?_, by simp,by simp⟩
  intro i
  dsimp
  split
  · subst i
    exact h
  · exact Submodule.zero_mem _

structure Live (v : V) : Prop where
  send (x) : x ∈ C.port v → C.d x ∈ C.wire v
  rigid (x) : x ∈ C.port v → C.d x = 0 → x=0

structure Exact (v : V) : Prop extends C.Live v where
  solve : C.valid v ≤ (C.port v).map C.d


variable {T : Type}

structure Twist (v : V) (β : T → Q) : Prop extends C.Live v where
  period (t) : β t ∈ C.wire v
  solve (y) (hy : y ∈ C.valid v) :
    ∃! t, y - β t ∈ (C.port v).map C.d

structure Settled (β : T → Q) : Prop where
  send (x) : x ∈ C.read → C.d x ∈ C.obs
  period (t) : β t ∈ C.obs
  solve (y) : y ∈ C.obs → y ∈ LinearMap.range C.d →
    ∃! t, y - β t ∈ C.read.map C.d
  rigid (x) : x ∈ C.read → C.d x = 0 → x = 0

theorem settled {v : V} {β : T → Q} (here : C.Twist v β)
    (rest : ∀ i, i ≠ v → C.Exact i)
    (indep : ∀ z : V → Q, (∀ i, z i ∈ C.wire i) → (∑ i, z i) = 0 → ∀ i, z i = 0) :
    C.Settled β := by
  have g (i) : C.Live i := by
    rcases eq_or_ne i v with rfl|h
    · exact here.toLive
    · exact (rest i h).toLive
  refine ⟨?_,fun t => single_pile _ _ (here.period t),?_,?_⟩
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨fun i => C.d (x i),fun i => (g i).send _ (h i),by rw [map_sum]⟩
  · rintro _ ⟨z,h,rfl⟩ hr
    have hv (i) : z i ∈ C.valid i := ⟨_,h,hr,rfl⟩

    let y (t) (i) := z i - (if i=v then β t else 0)
    have atv (t) : y t v = z v - β t := by simp [y]
    have sum (t) : (∑ i, z i) - β t = ∑ i, y t i := by simp [y,Finset.sum_sub_distrib]
    obtain ⟨t,a,u⟩ := here.solve _ (hv v)
    refine ⟨t,?_,fun t' m => u _ ?_⟩
    · dsimp only
      rw [sum]
      refine sum_mem fun i _ => ?_
      apply Submodule.map_mono (single_pile _ i)
      by_cases n : i=v
      · rw [n,atv]
        exact a
      · simpa [y,n] using (rest i n).solve (hv i)
    · obtain ⟨_,⟨x,k,rfl⟩,e⟩ := m
      rw [map_sum,sum] at e
      have ok (i) : y t' i ∈ C.wire i :=
        sub_mem (h i) (by
          split
          · subst i; exact here.period t'
          · exact zero_mem _)
      have eq := indep (fun i => C.d (x i) - y t' i)
        (fun i => sub_mem ((g i).send _ (k i)) (ok i))
        (by rw [Finset.sum_sub_distrib,e,sub_self]) v
      exact ⟨x v,k v,(sub_eq_zero.mp eq).trans (atv t')⟩
  · rintro _ ⟨x,h,rfl⟩ e
    rw [map_sum] at e
    exact Finset.sum_eq_zero fun i _ => (g i).rigid _ (h i)
      (indep _ (fun j => (g j).send _ (h j)) e i)

end Cable

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
