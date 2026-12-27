module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term

/-!
# Passing scores through limit homomorphisms

Uniqueness of the limit and score operations. We assume convergence
("tracks") rather than tightness in this file. The relation is
expressed via a level sandwich; it is suited to ultrafilter limits,
where levels at jump thresholds can both get approximated from the
left.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

variable {I : Type*} {X : I → Type*} {Y : Type*}
  [∀ i, CompleteLattice (X i)] [CompleteLattice Y]

structure Tracks (φ : BoundedLatticeHom (∀ i, X i) Y)
    (f : ∀ i, Score (X i)) (F : Score Y) : Prop where
  le_level : ∀ a, φ (fun i => (f i).level a) ≤ F.level a
  strict_le : ∀ a, F.strict a ≤ φ (fun i => (f i).strict a)

namespace Tracks

variable {φ : BoundedLatticeHom (∀ i, X i) Y} {f g : ∀ i, Score (X i)}
  {F G : Score Y} {a b : ℝ}

lemma level_le (h : Tracks φ f F) (hba : b < a) :
    F.level a ≤ φ (fun i => (f i).level b) :=
  (F.level_le_strict hba).trans ((h.strict_le b).trans
    (OrderHomClass.mono φ (fun i => (f i).strict_le_level b)))


lemma level (h : Tracks φ f F) (a) :
    F.level a = ⨅ b < a, φ (fun i => (f i).level b) := by
  refine le_antisymm (le_iInf₂ fun _ => h.level_le) ?_
  rw [F.left a]
  exact iInf₂_mono fun b _ => h.le_level b

lemma of_level (h : ∀ a, F.level a = ⨅ b < a, φ (fun i => (f i).level b)) :
    Tracks φ f F := by
  constructor
  · intro a; rw [h]
    exact le_iInf₂ fun b hba => OrderHomClass.mono φ fun i => (f i).antitone hba.le
  · intro a
    refine iSup₂_le fun b hab => ?_
    obtain ⟨c,hac,hcb⟩ := exists_between hab
    rw [h]
    exact iInf₂_le_of_le c hcb (OrderHomClass.mono φ fun i => (f i).level_le_strict hac)

lemma unique (h : Tracks φ f F) (h' : Tracks φ f G) : F = G :=
  ext fun a => (h.level a).trans (h'.level a).symm

lemma relabel (h : Tracks φ f F) (e : ℝ ≃o ℝ) :
    Tracks φ (fun i => (f i).relabel e) (F.relabel e) := by
  constructor
  · simp_rw [level_relabel]; exact fun _ => h.le_level _
  · simp_rw [strict_relabel]; exact fun _ => h.strict_le _

lemma shift (h : Tracks φ f F) (c) : Tracks φ (fun i => (f i).shift c) (F.shift c) :=
  h.relabel _

lemma const (c) : Tracks φ (fun _ => Score.const c) (Score.const c) := by
  constructor
  · intro a
    simp_rw [level_const]
    by_cases h : a ≤ c
    · simp only [_root_.ite_eq_left h]; exact le_top
    · simp only [_root_.ite_eq_right h]; exact (map_bot φ).le
  · intro a
    simp_rw [strict_const]
    by_cases h : a < c
    · simp only [_root_.ite_eq_left h]; exact (map_top φ).ge
    · simp only [_root_.ite_eq_right h]; exact bot_le

lemma zero : Tracks φ (fun _ => 0) 0 := .const _

lemma scale (h : Tracks φ f F) (c) :
    Tracks φ (fun i => (f i).scale c) (F.scale c) := by
  rcases lt_or_ge 0 c with hc|hc
  · simp_rw [Score.scale, _root_.dite_eq_left hc]
    exact h.relabel _
  · simp_rw [scale_of_nonpos _ hc]
    exact .zero

lemma op (h : Tracks φ f F) :
    Tracks (X := fun i => (X i)ᵒᵈ) (BoundedLatticeHom.dual φ) (fun i => (f i).op) F.op := by
  constructor
  · intro a
    simp_rw [level_op]
    exact h.strict_le _
  · intro a
    simp_rw [strict_op]
    exact h.le_level _

section
variable [∀ i, HasGap (X i)] [HasGap Y]

lemma inf (hf : Tracks φ f F) (hg : Tracks φ g G) :
    Tracks φ (fun i => f i ⊓ g i) (F ⊓ G) := by
  constructor
  · intro a; simp_rw [level_inf]
    exact (map_inf φ _ _).le.trans (inf_le_inf (hf.le_level _) (hg.le_level _))
  · intro a; simp_rw [strict_inf]
    exact (inf_le_inf (hf.strict_le _) (hg.strict_le _)).trans (map_inf φ _ _).ge

lemma sup (hf : Tracks φ f F) (hg : Tracks φ g G) :
    Tracks φ (fun i => f i ⊔ g i) (F ⊔ G) := by
  constructor
  · intro a; simp_rw [level_sup]
    exact (map_sup φ _ _).le.trans (sup_le_sup (hf.le_level _) (hg.le_level _))
  · intro a; simp_rw [strict_sup]
    exact (sup_le_sup (hf.strict_le _) (hg.strict_le _)).trans (map_sup φ _ _).ge

lemma le_level_add (hf : Tracks φ f F) (hg : Tracks φ g G) (t) :
    φ (fun i => (f i + g i).level t) ≤ (F + G).level t :=
  le_level_add_iff.mpr fun a b h =>
    calc
      _ ≤ φ (fun i => (f i).level a ⊔ (g i).level b) :=
        OrderHomClass.mono φ fun _ => level_add_le_sup h.le
      _ ≤ _ := (map_sup φ _ _).le.trans (sup_le_sup (hf.le_level a) (hg.le_level b))

lemma add (hf : Tracks φ f F) (hg : Tracks φ g G) :
    Tracks φ (fun i => f i + g i) (F + G) where
  le_level := hf.le_level_add hg
  strict_le t := by
    have h := hf.op.le_level_add hg.op (-t)
    simp_rw [← op_add, level_op, neg_neg] at h
    exact h

lemma eval {ι : Type*} {x : ι → ∀ i, Score (X i)} {y : ι → Score Y}
    (h : ∀ j, Tracks φ (x j) (y j)) (e : Term ι) :
    Tracks φ (fun i => e.eval (fun j => x j i)) (e.eval y) := by
  induction e with
  | atom j => exact h j
  | const _ => exact .const _
  | shift _ _ h => exact h.shift _
  | scale _ _ h => exact h.scale _
  | inf _ _ h k => exact h.inf k
  | add _ _ h k => exact h.add k

end

section

variable {U : I → Type*} {V : Type*} [∀ i, CompleteLattice (U i)] [CompleteLattice V]
variable {ψ : BoundedLatticeHom (∀ i, U i) V}

lemma map (h : Tracks φ f F) (s : ∀ i, X i → U i) (t : Y → V)
    (hs : ∀ i, IsMap (s i)) (ht : IsMap t)
    (comm : ∀ x, ψ (fun i => s i (x i)) = t (φ x)) :
    Tracks ψ (fun i => (f i).map _ (hs i)) (F.map _ ht) := by
  constructor
  · intro a; simp_rw [level_map]; rw [comm]; exact ht.mono (h.le_level _)
  · intro a; simp_rw [strict_map]; rw [comm]; exact ht.mono (h.strict_le _)

end

open Set
/-- Restrict a lattice limit to intervals from the bottom. -/
def restrictHom (φ : BoundedLatticeHom (∀ i, X i) Y) (x : ∀ i, X i) :
    BoundedLatticeHom (∀ i, Iic (x i)) (Iic (φ x)) where
  toFun z := ⟨φ (fun i => z i), OrderHomClass.mono φ fun i => (z i).2⟩
  map_sup' _ _ := Subtype.ext (map_sup φ _ _)
  map_inf' _ _ := Subtype.ext (map_inf φ _ _)
  map_top' := rfl
  map_bot' := Subtype.ext (map_bot φ)

lemma restrict [∀ i, HasGap (X i)] [HasGap Y] (h : Tracks φ f F) (x : ∀ i, X i) :
    Tracks (restrictHom φ x) (fun i => (f i).restrict (x i)) (F.restrict (φ x)) :=
  h.map _ _ _ _ fun _ => Subtype.ext (map_inf φ _ _)

end Tracks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
