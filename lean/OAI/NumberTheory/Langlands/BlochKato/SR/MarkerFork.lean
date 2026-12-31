module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tack.Fork
public import OAI.NumberTheory.Langlands.BlochKato.SR.Edit

/-!
# Forks among marker registers

We allow arbitrary splitting of marker coordinates. Usually we use
rack joins (respect marker blocks), since these give split covariance
charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal Lab EN

variable {α β γ : Type}
    [Finite α] [Finite β] [Finite γ]
    (W : Type) [Finite W] [AddCommGroup W]

abbrev vector (α : Type) [Finite α] :=
  ALab.ofFinite (α → W)

/-- Split marker arrays, taking values along the coordinate embeddings. -/
@[instance_reducible] def fork (e : α ⊕ β ≃ γ) :
    Tack (vector W α).lab (vector W β).lab (vector W γ).lab where
  gate := ⟨(Equiv.arrowCongr e.symm (Equiv.refl W)).trans (Equiv.sumArrowEquivProdArrow ..),
    trivial⟩

theorem fork_l (e : α ⊕ β ≃ γ) (x : γ → W) (i) :
    (fork W e).l x i = x (e (.inl i)) := rfl

theorem fork_r (e : α ⊕ β ≃ γ) (x : γ → W) (i) :
    (fork W e).r x i = x (e (.inr i)) := rfl

variable {κ : Type} {E : κ → Type} {a b c ab ac bc t : Rack E}

/-- Split within a larger register y+markers. -/
abbrev mount (y : Lab finiteKit) (j : Join a b c) :=
  (fork W j.equiv).tack y


theorem fork_assoc {j : Join a b ab} {k : Join ab c t} {g : Join b c bc}
    {h : Join a bc t} (he : j.Assoc k g h) :
    Tack.Assoc (fork W j.equiv) (fork W k.equiv) (fork W g.equiv) (fork W h.equiv) :=
  ⟨fun x => funext fun i => congrArg x (he.one i),
    fun x => funext fun i => congrArg x (he.two i),
    fun x => funext fun i => congrArg x (he.three i)⟩

theorem fork_square {j : Join a b ab} {k : Join ab c t} {l : Join a c ac}
    {m : Join ac b t} (he : j.Square k l m) :
    Tack.Square (fork W j.equiv) (fork W k.equiv) (fork W l.equiv) (fork W m.equiv) :=
  ⟨fun x => funext fun i => congrArg x (he.one i),
    fun x => funext fun i => congrArg x (he.two i),
    fun x => funext fun i => congrArg x (he.three i)⟩

lemma tile_unit {G : Geo finiteKit} {A : Lab finiteKit} [Subsingleton A]
    {I} (f : I → A) (x : State G A) : tile f x = 1 := by
  let e : Gate A finiteKit.unit :=
    ⟨⟨fun _ => (), fun _ => Classical.ofNonempty, fun _ => Subsingleton.elim ..,
      fun _ => rfl⟩, trivial⟩
  rw [tile_gen f e]
  rw [Subsingleton.elim (push e x) 0]
  rfl

lemma split_unit {G : Geo finiteKit} {A B : Lab finiteKit} [Subsingleton B]
    (m : State G B) (p : State G (A.prod B)) : ∃ x, p = x ⊗ₑ m := by
  let e : Gate (A.prod B) A :=
    ⟨⟨Prod.fst, fun x => (x, Classical.ofNonempty), fun _ => Prod.ext rfl (Subsingleton.elim ..),
      fun _ => rfl⟩, trivial⟩
  refine ⟨push e p, tile_id_eq.mp ?_⟩
  rw [tile_tens, tile_unit (x := m), mul_one]
  exact tile_gen _ e _

namespace Batch

variable {top n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Meter top)

/-- Remaining meters, removing one. -/
abbrev rem (i : ι) := fun j : {j // j ≠ i} => M j.1

def popEq (n) (i : ι) :
    (({j // j ≠ i} × Entries n) ⊕ Entries n) ≃ (ι × Entries n) where
  toFun := Sum.elim (fun x => (x.1,x.2)) (i, ·)
  invFun x := if h : x.1 = i then .inr x.2 else .inl (⟨x.1,h⟩,x.2)
  left_inv := by rintro (⟨⟨_,h⟩,_⟩|_) <;> simp_all
  right_inv := by rintro ⟨j,x⟩; by_cases h : j = i <;> simp [h]


/-- Split off a meter. -/
def pop (i : ι) :
    Join (meterKit n (rem M i)) ((M i).kit n) (meterKit n M) where
  equiv := popEq n i
  left_mem := by
    rintro _ ⟨_, ⟨j, a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨j.1, a, ha, rfl⟩, rfl⟩
  right_mem := by
    rintro a ha
    exact ⟨_, ⟨i, a, ha, rfl⟩, rfl⟩

lemma pop_left (i : ι) (j : {j // j ≠ i}) (x : Entries n) :
    (pop M i).left (j,x) = (j.1,x) := rfl

lemma pop_right (i : ι) (x : Entries n) :
    (pop M i).right x = (i,x) := rfl

variable (n)

/-- Coherent initial states for each meter and each family of meters. -/
structure Pattern (top : ℕ) (G : Geo finiteKit) where
  piece : Meter top → State G (vector W (Entries n)).lab
  list : {ι : Type} → [Fintype ι] → [DecidableEq ι] → (ι → Meter top) →
    State G (vector W (ι × Entries n)).lab
  split {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → Meter top) (i : ι) :
    (fork W (pop M i).equiv).merge (list (rem M i)) (piece (M i)) = list M

variable {W n} {G : Geo finiteKit} {Y : Lab finiteKit}

section

variable (P : Pattern W n top G)
    (D : Set (State G (Y.prod (vector W (ι × Entries n)).lab)))
    (F : State G (Y.prod (vector W (ι × Entries n)).lab) → ℝ)
    (cost : ι → ℝ)

/-- For any way to split a single meter off, one can lock it paying `cost i`. -/
def Locks : Prop :=
  ∀ i (r : Kit n top) (j : Join r ((M i).kit n) (meterKit n M)),
    (∀ x, j.right x = (i,x)) →
      ∀ x ∈ D,
        let y := (mount W Y j).lock (P.piece (M i)) x
        y ∈ D ∧ F x ≤ F y + cost i

/-- If each individual lock can be paid for, all can.
We don't claim the locks commute; instead, split off the meters one at a
time, accumulating a spectator. -/
private theorem locks_aux [Split G] (h : Locks M P D F cost)
    {τ : Type} [Fintype τ] [DecidableEq τ] (s : τ → ι)
    (b : Kit n top)
    (j : Join (meterKit n (M ∘ s)) b (meterKit n M))
    (hj : ∀ i x, j.left (i,x) = (s i,x))
    (z : State G (vector W b.ι).lab)
    (hz : (fork W j.equiv).merge (P.list (M ∘ s)) z = P.list M)
    (y : State G (Y.prod (vector W (τ × Entries n)).lab))
    (hy : (mount W Y j).merge y z ∈ D) :
    ∃ x : State G Y, x ⊗ₑ P.list M ∈ D ∧
      F ((mount W Y j).merge y z) ≤ F (x ⊗ₑ P.list M) + ∑ i, cost (s i) := by
  induction nτ : Fintype.card τ using Nat.strong_induction_on generalizing τ b with
  | h _ ih =>
    cases isEmpty_or_nonempty τ
    · let : Subsingleton ((vector W (τ × Entries n)).lab).carrier :=
        inferInstanceAs (Subsingleton (τ × Entries n → W))
      obtain ⟨x,rfl⟩ := split_unit (P.list (M ∘ s)) y
      have hsplit := (Tack.tack_assoc (fork W j.equiv) Y).merge x (P.list (M ∘ s)) z
      rw [hz, Tack.merge_prod, Tack.merge_prod] at hsplit
      exact ⟨x, hsplit ▸ hy, by rw [← hsplit]; simp⟩
    · let i := Classical.ofNonempty (α := τ)
      let σ := {k // k ≠ i}
      let s' : σ → ι := s ∘ Subtype.val
      let k : Join (meterKit n (M ∘ s')) ((M (s i)).kit n) (meterKit n (M ∘ s)) :=
        pop (M ∘ s) i
      let l := k.exchange j
      have hl (x) : l.right x = (s i, x) := hj i x
      obtain ⟨hy',hb⟩ := h _ _ l hl _ hy
      let ui := P.piece (M (s i))
      have hlock :
          (mount W Y l).lock ui ((mount W Y j).merge y z) =
          (mount W Y j).merge ((mount W Y k).lock ui y) z :=
        ((fork_square W (k.square_exchange j)).tack Y).lock y z ui
      let j' := k.group j
      have hj' (i x) : j'.left (i,x) = (s' i,x) := hj i.val x
      let z' := (fork W (Join.plain ((M (s i)).kit n) b).equiv).merge ui z
      let y' := ((mount W Y k).project y).1
      have ha := fork_assoc W (k.assoc_group j)
      have hz' : (fork W j'.equiv).merge (P.list (M ∘ s')) z' = P.list M := by
        refine (ha.merge ..).symm.trans ?_
        have he :
            (fork W k.equiv).merge (P.list (M ∘ s')) ui = P.list (M ∘ s) :=
          P.split (M ∘ s) i
        rw [he,hz]
      have h2 :
          (mount W Y j).merge ((mount W Y k).lock ui y) z =
            (mount W Y j').merge y' z' := (ha.tack Y).merge ..
      rw [hlock,h2] at hy' hb
      have hcard : Fintype.card σ < Fintype.card τ :=
        Fintype.card_subtype_lt (x := i) (by simp)
      obtain ⟨x,hx,hb'⟩ :=
        ih _ (hcard.trans_eq nτ) s' _ j' hj' z' hz' y' hy' rfl
      refine ⟨x,hx,hb.trans ((add_le_add_left hb' _).trans_eq ?_)⟩
      rw [add_assoc]
      congr 1
      rw [add_comm]
      simpa [(default : {j // j = i}).prop] using! (Fintype.sum_subtype_add_sum_subtype (fun j => j = i) (fun j => cost (s j)))

theorem Locks.all [Split G] (h : Locks M P D F cost) (y) (hy : y ∈ D) :
    ∃ x : State G Y, x ⊗ₑ P.list M ∈ D ∧ F y ≤ F (x ⊗ₑ P.list M) + ∑ i, cost i := by
  let j := Join.nil (meterKit n M)
  let B := (vector W Empty).lab
  let : Subsingleton B.carrier := inferInstanceAs (Subsingleton (Empty → W))
  have h1 : (fork W j.equiv).merge (P.list M) 0 = P.list M := by
    rw [← tile_id_eq, Tack.tile_merge, tile_unit (A := B), mul_one]
    rfl
  have h2 : (mount W Y j).merge y 0 = y := by
    rw [← tile_id_eq, Tack.tile_merge, tile_unit (A := B), mul_one]
    rfl
  exact h2 ▸ locks_aux M P D F cost h id _ j (fun _ _ => rfl) 0 h1 y (h2.symm ▸ hy)

end
end Batch
end OAI.NumberTheory.Langlands.BlochKato.SR
