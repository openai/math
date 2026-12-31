module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Fixed

/-! # Grid interpolation and bound -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Grid

variable {T G : Type} [Field T] [CommRing G] [Algebra T G]
  {n d : ℕ}

def mon (X : G) (B : Fin d → G) (i : Fin n × Fin d) : G :=
  X^(i.1:ℕ) * B i.2

def dot (X : G) (B : Fin d → G) (q : Fin n × Fin d → G) : G :=
  ∑ i, q i * mon X B i

variable (T) (X : G) (B : Fin d → G)

def sp (n : ℕ) : Submodule T G := Submodule.span T (Set.range (mon (n := n) X B))

lemma mem_sp (m) (hm : m < n) (i) : X^m * B i ∈ sp T X B n :=
  Submodule.subset_span ⟨(⟨_,hm⟩,i),rfl⟩

variable {T X B}

lemma sp_le {S : Submodule T G} (h : ∀ m < n, ∀ i, X^m * B i ∈ S) :
    sp T X B n ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h _ i.1.isLt _)

lemma mono {m} (hm : m ≤ n) : sp T X B m ≤ sp T X B n :=
  sp_le fun _ l _ => mem_sp _ _ _ _ (l.trans_le hm) _

lemma mul {S : Submodule T G} (y : G) (h : ∀ m < n, ∀ i, y * (X^m * B i) ∈ S) :
    ∀ z ∈ sp T X B n, y * z ∈ S := by
  have l : sp T X B n ≤ S.comap (LinearMap.mulLeft T y) := sp_le h
  exact fun _ a => l a

lemma times {z} (h : z ∈ sp T X B n) (m : ℕ) : X^m * z ∈ sp T X B (m+n) := by
  refine mul _ ?_ _ h
  intro k hk i
  rw [← mul_assoc, ← pow_add]
  exact mem_sp _ _ _ _ (by omega) _

variable {r N : ℕ} {J : Type}

lemma remove (c : J → T) (s : Finset J) (i) :
    X^s.card * B i - (∏ j ∈ s, (X-algebraMap T G (c j))) * B i ∈ sp T X B s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.card_insert_of_notMem h,Finset.prod_insert h,pow_succ']
    let z := (∏ j ∈ s, (X-algebraMap T G (c j))) * B i
    let p := sp T X B (s.card+1)
    have hx : X^s.card * B i ∈ p := mem_sp _ _ _ _ (by omega) _
    have hz : z ∈ p := by simpa using p.sub_mem hx (mono (Nat.le_succ _) ih)
    have step := times ih 1
    rw [pow_one, add_comm] at step
    rw [mul_assoc,mul_assoc,sub_mul,
      ← sub_add, ← mul_sub, ← Algebra.smul_def]
    exact p.add_mem step (p.smul_mem _ hz)

lemma step (top : ∀ i, X^N * B i ∈ sp T X B N) :
    ∀ z ∈ sp T X B N, X * z ∈ sp T X B N := by
  refine mul _ ?_
  intro m hm i
  rw [← mul_assoc, ← pow_succ']
  rcases lt_or_eq_of_le (show m+1 ≤ N from hm) with h|h
  · exact mem_sp _ _ _ _ h _
  · rw [h]; exact top i

lemma times_b (small : ∀ i j, B i * B j ∈ sp T X B r) (i) :
    ∀ z ∈ sp T X B n, B i * z ∈ sp T X B (n+r) := by
  refine mul _ ?_
  intro m hm j
  rw [mul_left_comm]
  exact mono (by omega : m+r ≤ _) (times (small i j) m)

lemma full (pos : 0 < N) (top : ∀ i, X^N * B i ∈ sp T X B N) :
    sp T X B n ≤ sp T X B N := by
  suffices ∀ i k, X^k * B i ∈ sp T X B N from sp_le fun k _ i => this i k
  intro i k
  induction k with
  | zero => exact mem_sp _ _ _ _ pos _
  | succ k ih => rw [pow_succ',mul_assoc]; exact step top _ ih

variable {I : Type} [Fintype I]

lemma saturate (S : Submodule T (I → T))
    (nz : ∀ i, ∃ z ∈ S, z i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∃ y, y i ≠ y j ∧ ∀ z ∈ S, y * z ∈ S) :
    S = ⊤ := by
  classical
  have loc (i : I) (s : Finset I) (h : i ∉ s) : ∃ z ∈ S, z i ≠ 0 ∧ ∀ j ∈ s, z j = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using nz i
    | @insert j s _ ih =>
      rw [Finset.mem_insert,not_or] at h
      obtain ⟨z,m,n,e⟩ := ih h.2
      obtain ⟨y,d,u⟩ := sep i j h.1
      refine ⟨_,S.sub_mem (u _ m) (S.smul_mem (y j) m), ?_, ?_⟩
      · exact sub_ne_zero.mpr (fun g => d (mul_right_cancel₀ n g))
      · simpa +contextual using fun k hk => show y k * z k - y j * z k = 0 by rw [e k hk]; simp
  choose z m d u using fun i => loc i _ (Finset.notMem_erase i Finset.univ)
  refine top_unique (fun f _ => ?_)
  have : f = ∑ i, (f i / z i i) • z i := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · exact (div_mul_cancel₀ _ (d i)).symm
    · intro j _ ne
      simp [u j i (by simp [Ne.symm ne])]
    · simp
  exact this.symm ▸ S.sum_mem fun i _ => S.smul_mem _ (m i)

variable {x : I → T} {b : Fin d → I → T}
  (nz : ∀ i, ∃ j, b j i ≠ 0)
  (sep : Function.Injective (fun i => (x i,fun j => b j i)))
  (small : ∀ i j, b i * b j ∈ sp T x b r)
  [Fintype J]

include nz sep small

lemma generate (c : J → T) (pos : 0 < Fintype.card J)
    (h : ∀ i, b i * ∏ j, (x - algebraMap T (I → T) (c j)) ∈ sp T x b (Fintype.card J)) :
    sp T x b (Fintype.card J) = ⊤ := by
  have top (i) : x^(Fintype.card J) * b i ∈ sp T x b (Fintype.card J) := by
    have u := remove (X := x) (B := b) c Finset.univ i
    rw [Finset.card_univ,mul_comm (∏ _, _) (b i)] at u
    simpa using (sp ..).add_mem u (h i)
  apply saturate
  · intro i
    obtain ⟨j,p⟩ := nz i
    exact ⟨b j, by simpa using mem_sp T x b _ pos j,p⟩
  · intro i j ne
    by_cases e : x i = x j
    · have : ¬ ∀ k, b k i = b k j := fun u => ne (sep (Prod.ext e (funext u)))
      obtain ⟨k,d⟩ := not_forall.mp this
      exact ⟨b k,d, fun z m => full pos top (times_b small k z m)⟩
    · exact ⟨x,e,step top⟩

lemma interpolate (c : J → T) (pos : 0 < Fintype.card J) (hn : Fintype.card J ≤ n)
    (roots : ∀ i, x i ∈ Set.range c)
    (y : I → T) : ∃ q : Fin n × Fin d → T, ∀ i, dot (x i) (fun j => b j i) q = y i := by
  have g := generate nz sep small c pos
  have z : ∏ j, (x - algebraMap T (I → T) (c j)) = 0 := by
    ext i
    obtain ⟨j,e⟩ := roots i
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.mpr e.symm)
  specialize g (by simp [z])
  obtain ⟨q,e⟩ := (Submodule.mem_span_range_iff_exists_fun T).mp
    (mono (X := x) (B := b) hn (by rw [g]; trivial : y ∈ _))
  exact ⟨q,fun i => by rw [← e, Finset.sum_apply]; rfl⟩

omit nz sep small in
def sectionEqn (X : G) (B : Fin d → G) (c : J → G) (q : Fin n × Fin d → G) : G :=
  (∏ j, (X - c j)) + dot X B q

lemma bound (c : J → T) (pos : 0 < Fintype.card J) (hn : n+r ≤ Fintype.card J)
    (q : Fin n × Fin d → T)
    (eqn : ∀ i, sectionEqn (x i) (fun j => b j i) c q = 0) :
    Fintype.card I ≤ Fintype.card J * d := by
  suffices g : sp T x b (Fintype.card J) = ⊤ by
    have : Module.finrank T (sp T x b (Fintype.card J)) ≤ _ := finrank_range_le_card _
    rw [g] at this
    simpa using this

  have z : ∏ j, (x - algebraMap T (I → T) (c j)) ∈ sp T x b n := by
    rw [show ∏ j, (x - algebraMap T (I → T) (c j)) = -(∑ i, q i • mon x b i) by
      ext i; rw [Finset.prod_apply,Pi.neg_apply, Finset.sum_apply]
      exact eq_neg_of_add_eq_zero_left (eqn i)]
    exact (sp T x b n).neg_mem ((Submodule.mem_span_range_iff_exists_fun T).mpr ⟨q,rfl⟩)
  exact generate nz sep small c pos fun i => mono hn (times_b small i _ z)

end Grid
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

