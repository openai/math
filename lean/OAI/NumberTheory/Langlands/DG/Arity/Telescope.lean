module

public import OAI.NumberTheory.Langlands.DG.Arity.Lift
public import OAI.NumberTheory.Langlands.DG.Arity.Equiv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {C : DGCat}


namespace Telescope

variable {x : ℕ → C.Obj} {S : C.Obj} {j : ∀ n, x n ⟶ S}
    {f : ∀ n, x n ⟶ x (n+1)} {d : S ⟶ S}

/-- Telescope differential has a local retraction on any initial segment. -/
private theorem local_inv (s : Sums j) (h : ∀ n, j n ≫ d = j n - f n ≫ j (n+1)) (N : ℕ) :
    ∃ l : S ⟶ S, ∀ n, n < N → j n ≫ d ≫ l = j n := by
  let a : ℕ → ∀ n, x n ⟶ S := Nat.rec (fun _ => 0)
    (fun _ r n => j n + f n ≫ r (n+1))
  obtain ⟨l,e⟩ := s.desc (fun n => a (N-n) n)
  refine ⟨l,fun n hn => ?_⟩
  rw [← Category.assoc,h,Preadditive.sub_comp,Category.assoc,e,e,
    show N-n = (N-(n+1))+1 by omega]
  exact add_sub_cancel_right ..

private def Bound (j : ∀ n, x n ⟶ S) {W} (p : W ⟶ S) : Prop :=
  ∃ N, ∀ u : S ⟶ S, (∀ n, n < N → j n ≫ u = j n) → p ≫ u = p

theorem inj (s : Sums j) (h : ∀ n, j n ≫ d = j n - f n ≫ j (n+1))
    {W} (k : FinSupp W) (p : W ⟶ S) (z : p ≫ d = 0) : p = 0 := by
  have b : Bound j p := by
    refine k s (Bound j) ⟨0,fun _ _ => zero_comp ..⟩ ?_ ?_ p
    · rintro _ _ ⟨n,a⟩ ⟨m,b⟩
      exact ⟨max n m,fun u e => by
        rw [Preadditive.add_comp,a u (fun _ _ => e _ (by omega)),b u (fun _ _ => e _ (by omega))]⟩
    · exact fun i _ => ⟨i+1,fun u e => by rw [Category.assoc,e i (by omega)]⟩
  obtain ⟨N,r⟩ := b
  obtain ⟨l,e⟩ := local_inv s h N
  rw [← r _ e,← Category.assoc,z,zero_comp]

private def Factor {T W} (i : ∀ n, x n ⟶ T) (p : W ⟶ T) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ a, a ≫ i n = p

private theorem one {T W} (i : ∀ n, x n ⟶ T)
    (e : ∀ n, f n ≫ i (n+1) = i n) (n) (p : W ⟶ x n) :
    Factor i (p ≫ i n) := by
  refine ⟨n,?_⟩
  intro m h
  induction m, h using Nat.le_induction with
  | base => exact ⟨_,rfl⟩
  | succ m _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a ≫ f m,by rw [Category.assoc,e,ha]⟩

variable [Stable C] {T : C.Obj} {q : S ⟶ T}
variable (s : Sums j) (h : ∀ n, j n ≫ d = j n - f n ≫ j (n+1)) (t : C.triCat.tri d q)

include h t
theorem cocone (n) : f n ≫ j (n+1) ≫ q = j n ≫ q := by
  symm; apply sub_eq_zero.mp
  rw [← Category.assoc,← Preadditive.sub_comp,← h,Category.assoc,t.comp,comp_zero]

include s
theorem factor {W : C.Obj} (k : FinSupp W) (p : W ⟶ T) :
    ∃ n a, a ≫ j n ≫ q = p := by
  obtain ⟨r,rfl⟩ := lift t (C.triCat.shift_neg_one W) (inj s h (k.shift _)) p
  let i n := j n ≫ q
  suffices a : Factor i (r ≫ q) by
    obtain ⟨n,u⟩ := a; exact ⟨n,u n le_rfl⟩
  refine k s (fun r => Factor i (r ≫ q)) ?_ ?_ ?_ r
  · exact ⟨0,fun _ _ => ⟨0,by simp⟩⟩
  · rintro _ _ ⟨n,a⟩ ⟨m,b⟩
    refine ⟨max n m,fun l hl => ?_⟩
    obtain ⟨u,e⟩ := a l (by omega)
    obtain ⟨v,g⟩ := b l (by omega)
    exact ⟨u+v,by rw [Preadditive.add_comp,e,g,Preadditive.add_comp]⟩
  · intro n a
    rw [Category.assoc]
    exact one i (cocone h t) n a

end Telescope

end Arity
end OAI.NumberTheory.Langlands.DG
