module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-! Strictly good families of supported arrows. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot

open CategoryTheory

variable {R : Type*} [Ring R] {I J : Type}
variable (L : Plot R) (b : Budget I) {S : I → Subring R}

/-- Supported arrow families whose matrices are good. -/
def GoodOver {X Y : ∀ i, RawOver (S i)} (f : ∀ i, X i ⟶ Y i) : Prop :=
  L.Good b (m := fun i => (Y i).raw.shape) (n := fun i => (X i).raw.shape)
    (fun i => (f i).raw.matrix)

namespace GoodOver

variable {L b} {X Y Z : ∀ i, RawOver (S i)} {f g : ∀ i, X i ⟶ Y i}

lemma src (h : L.GoodOver b f) : b.Fits (fun i => (X i).raw.shape) := h.col

lemma tgt (h : L.GoodOver b f) : b.Fits (fun i => (Y i).raw.shape) := h.row

lemma congr (h : L.GoodOver b f) (eqn : ∀ i, f i = g i) : L.GoodOver b g :=
  funext eqn ▸ h

lemma reindex (h : L.GoodOver b f) (r : J → I) {c} (le : (b.comp r).Le c) :
    L.GoodOver c (fun j => f (r j)) :=
  Good.reindex h r le

lemma pull (h : L.GoodOver b f) (r : J → I) :
    L.GoodOver (b.comp r) (fun j => f (r j)) :=
  h.reindex r .rfl

lemma mono (h : L.GoodOver b f) {b'} (le : b.Le b') : L.GoodOver b' f := Good.mono h le

lemma comp {g : ∀ i, Y i ⟶ Z i} (hf : L.GoodOver b f) (hg : L.GoodOver b g) :
    L.GoodOver b (fun i => f i ≫ g i) :=
  Good.mul hg hf

lemma add (hf : L.GoodOver b f) (hg : L.GoodOver b g) :
    L.GoodOver b (fun i => f i + g i) :=
  Good.add hf hg

lemma neg (hf : L.GoodOver b f) :
    L.GoodOver b (fun i => -f i) :=
  Good.neg hf

lemma sub (hf : L.GoodOver b f) (hg : L.GoodOver b g) :
    L.GoodOver b (fun i => f i - g i) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma zero (hX : b.Fits (fun i => (X i).raw.shape)) (hY : b.Fits (fun i => (Y i).raw.shape)) :
    L.GoodOver b (fun i => (0 : X i ⟶ Y i)) :=
  Good.zero hY hX

lemma cover {κ : Type*} [Finite κ] (A : κ → Set I) (hc : ∀ i, ∃ k, i ∈ A k)
    (h : ∀ k, L.GoodOver (b.comp Subtype.val) (fun i : A k => f i)) : L.GoodOver b f :=
  Good.cover A hc h

lemma cases (p : I → Prop)
    (h : L.GoodOver (b.comp Subtype.val) (fun i : Subtype p => f i))
    (g : L.GoodOver (b.comp Subtype.val) (fun i : {i // ¬ p i} => f i)) :
    L.GoodOver b f := by
  apply cover (fun t : Bool => if t then {i | p i} else {i | ¬p i})
  · intro i; by_cases h : p i
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro (_|_)
    · exact g
    · exact h

lemma enlarge {T : I → Subring R} (h : L.GoodOver b f) (le : ∀ i, S i ≤ T i) :
    L.GoodOver b (fun i => (RawOver.enlarge (le i)).map (f i)) := h

lemma sum {n : I → Shape} (hn : b.Fits n) (F : ∀ i, n i → (X i ⟶ Y i))
    (hX : b.Fits (fun i => (X i).raw.shape)) (hY : b.Fits (fun i => (Y i).raw.shape))
    (hF : L.GoodOver (b.comp Sigma.fst) (fun ij : (Σ i, n i) => F ij.1 ij.2)) :
    L.GoodOver b (fun i => ∑ j, F i j) := by
  apply Good.test hY hX
  intro J r u v
  refine (Tame.sum (hn.comp r)
      (fun j k => (F (r j) k).raw.matrix (u j) (v j)) ?_).congr ?_
  · exact Good.entry_reindex hF (fun jk : (Σ j, n (r j)) => ⟨r jk.1, jk.2⟩) .rfl
      (fun jk => u jk.1) (fun jk => v jk.1)
  · intro j
    let entry : (X (r j) ⟶ Y (r j)) →+ R := {
      toFun := fun x => x.raw.matrix (u j) (v j)
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
    exact (map_sum entry _ _).symm

end GoodOver

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot
