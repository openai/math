module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shows

/-!
# Matrix tests on seats and panels

`Short.Evidence`: certificate for the matrix of an expression in Vote
arrows at one panel. The twists at source and target can differ.
Whenever `Short.Accurate`, matrix identities imply arrow identities.

No regularity, concentration, or station needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4

open P2 SharedCat Log

variable {I : Type} [Finite I] [LinearOrder I] {R : Realization} [R.World]

namespace Sense

variable {p : Nat.Primes} {S : Sense R p I}
variable {ps : List (Cut (STw p I))} {x y z : STw p I}
variable {a b c : Wrd I} {K : WKey I → Prop} {L : (I → GQ) → Prop}

def Speaks (S : Sense R p I) (K : WKey I → Prop)
    (h : (S.slot a ps).obj x ⟶ (S.slot b ps).obj y)
    (M : S.TestMat a b) : Prop :=
  ∃ g : Sat (S.slot a ps) (S.slot b ps) (y-x),
    S.Shows K g M ∧ g.app x y (by simp) = h

variable {h h' : (S.slot a ps).obj x ⟶ (S.slot b ps).obj y} {M M' : S.TestMat a b}

lemma Vote.speaks {f : WOp a b} (hf : S.Vote ps x y f)
    (hk : ∀ k ∈ f.keys, K k) : S.Speaks K hf.hom (f.testMat p S.n) :=
  ⟨_,(hf.heard.shows hk).relax (le_sub_iff_add_le'.mpr hf.cost),rfl⟩

namespace Speaks

lemma eq (hf : S.Speaks K h M) (hg : S.Speaks K h' M')
    (ha : S.Accurate K ps L) (he : ∀ g, L g → M g = M' g) : h = h' := by
  obtain ⟨f,hf,rfl⟩ := hf
  obtain ⟨g,hg,rfl⟩ := hg
  rw [ha.eq hf hg he]

lemma zero : S.Speaks K (0 : (S.slot a ps).obj x ⟶ (S.slot b ps).obj y) 0 :=
  ⟨_,.zero,rfl⟩

lemma id : S.Speaks K (𝟙 ((S.slot a ps).obj x)) 1 :=
  ⟨_,(.relax .id (by simp)), by simp⟩

lemma add (hf : S.Speaks K h M) (hg : S.Speaks K h' M') :
    S.Speaks K (h + h') (M + M') := by
  obtain ⟨f,hf,rfl⟩ := hf
  obtain ⟨g,hg,rfl⟩ := hg
  exact ⟨_,hf.add hg,rfl⟩

lemma neg (hf : S.Speaks K h M) : S.Speaks K (-h) (-M) := by
  obtain ⟨f,hf,rfl⟩ := hf
  exact ⟨_,hf.neg,rfl⟩

lemma comp {h' : (S.slot b ps).obj y ⟶ (S.slot c ps).obj z} {N : S.TestMat b c}
    (hf : S.Speaks K h M) (hg : S.Speaks K h' N) :
    S.Speaks K (h ≫ h') (fun g => N g * M g) := by
  obtain ⟨f,hf,rfl⟩ := hf
  obtain ⟨g,hg,rfl⟩ := hg
  refine ⟨_,(hf.comp hg).relax (by rw [add_comm, sub_add_sub_cancel]),?_⟩
  rw [Sat.relax_app]
  exact Sat.comp_app ..

lemma mono {K'} (hf : S.Speaks K h M) (hk : ∀ k, K k → K' k) :
    S.Speaks K' h M :=
  let ⟨_,hf,he⟩ := hf
  ⟨_,hf.mono hk,he⟩

end Speaks
end Sense

namespace Short

variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ I}
variable {P : Panel b I} {w u v : α → Wrd I} {x y z : OTb b I}

abbrev Ballot (w u : α → Wrd I) :=
  ∀ (i : α) (p : Nat.Primes), (I → GQ) → Matrix (u i).ι (w i).ι ℤ_[p]

variable (s : Sonde R b B)

def Ballot.test (M : Ballot w u) : s.sense.TestMat (w s.i) (u s.i) :=
  fun g => (M s.i s.p g).map (PadicInt.toZModPow _)

def Evidence (K : Sonde R b B → WKey I → Prop)
    (f : seat R B w x P ⟶ seat R B u y P) (M : Ballot w u) : Prop :=
  ∀ s, ∃ g : (s.sense.slot (w s.i) (P.on s)).obj (plate s x) ⟶
      (s.sense.slot (u s.i) (P.on s)).obj (plate s y),
    s.sense.Speaks (K s) g (M.test s) ∧ (sections I _).map g = f s

def Accurate (P : Panel b I) (K : Sonde R b B → WKey I → Prop)
    (L : Sonde R b B → (I → GQ) → Prop) : Prop :=
  ∀ s : Sonde R b B, s.sense.Accurate (K s) (P.on s) (L s)

variable {K : Sonde R b B → WKey I → Prop} {L : Sonde R b B → (I → GQ) → Prop}

lemma Vote.evidence {f : ∀ i, WOp (w i) (u i)} (hf : Vote R B P x y f)
    (hk : ∀ s k, k ∈ (f s.i).keys → K s k) :
    Evidence K hf.arrow (fun i => (f i).mat) :=
  fun s => ⟨_,(hf.on s).speaks (hk s),rfl⟩

namespace Evidence

variable {f f' : seat R B w x P ⟶ seat R B u y P} {M M' : Ballot w u}

lemma eq_test (hf : Evidence K f M) (hf' : Evidence K f' M')
    (ha : Accurate P K L)
    (he : ∀ s g, L s g → M.test s g = M'.test s g) : f = f' := by
  funext s
  obtain ⟨_,hf,h⟩ := hf s
  obtain ⟨_,hf',h'⟩ := hf' s
  rw [← h, ← h', hf.eq hf' (ha s) (he s)]

lemma eq (hf : Evidence K f M) (hf' : Evidence K f' M') (ha : Accurate P K L)
    (he : ∀ s g, L s g → M s.i s.p g = M' s.i s.p g) : f = f' :=
  hf.eq_test hf' ha fun s g hg => by simp [Ballot.test,he s g hg]

lemma zero : Evidence K (0 : seat R B w x P ⟶ seat R B u y P) 0 := by
  intro s
  refine ⟨0,?_,Functor.map_zero ..⟩
  rw [show (0 : Ballot w u).test s = 0 from funext fun _ => by
    apply Matrix.map_zero
    exact (PadicInt.toZModPow s.n).map_zero]
  exact .zero

lemma id : Evidence K (𝟙 (seat R B w x P)) 1 := by
  intro s
  refine ⟨𝟙 _,?_,CategoryTheory.Functor.map_id ..⟩
  rw [show (1 : Ballot w w).test s = 1 from funext fun _ => by
    apply Matrix.map_one
    · exact (PadicInt.toZModPow s.n).map_zero
    · exact (PadicInt.toZModPow s.n).map_one]
  exact .id

lemma mono {K'} (hf : Evidence K f M) (hk : ∀ s k, K s k → K' s k) :
    Evidence K' f M :=
  fun s => let ⟨_,hf,h⟩ := hf s; ⟨_,hf.mono (hk s),h⟩

lemma add (hf : Evidence K f M) (hf' : Evidence K f' M') :
    Evidence K (f + f') (M + M') := by
  intro s
  obtain ⟨g,hf,h⟩ := hf s
  obtain ⟨g',hf',h'⟩ := hf' s
  refine ⟨g + g',?_,?_⟩
  · rw [show (M + M').test s = M.test s + M'.test s from funext fun _ => by
      apply Matrix.map_add
      exact (PadicInt.toZModPow s.n).map_add]
    exact hf.add hf'
  · rw [Functor.map_add, h, h']
    rfl

lemma neg (hf : Evidence K f M) : Evidence K (-f) (-M) := by
  intro s
  obtain ⟨g,hf,h⟩ := hf s
  refine ⟨-g,?_,?_⟩
  · rw [show (-M).test s = -(M.test s) from funext fun _ => by
      apply Matrix.map_neg
      exact _root_.map_neg (PadicInt.toZModPow s.n)]
    exact hf.neg
  · rw [Functor.map_neg, h]
    rfl

lemma sub (hf : Evidence K f M) (hf' : Evidence K f' M') :
    Evidence K (f - f') (M - M') := by simpa [sub_eq_add_neg] using hf.add hf'.neg

lemma nsmul (hf : Evidence K f M) (n : ℕ) : Evidence K (n • f) (n • M) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add hf

lemma zsmul (hf : Evidence K f M) (n : ℤ) : Evidence K (n • f) (n • M) := by
  cases n with
  | ofNat n => simpa using hf.nsmul n
  | negSucc n =>
    rw [negSucc_zsmul,negSucc_zsmul]
    exact (hf.nsmul _).neg

lemma sum {β : Type*} {f : β → (seat R B w x P ⟶ seat R B u y P)}
    {M : β → Ballot w u} (t : Finset β) (h : ∀ j ∈ t, Evidence K (f j) (M j)) :
    Evidence K (∑ j ∈ t, f j) (∑ j ∈ t, M j) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma comp {f' : seat R B u y P ⟶ seat R B v z P} {M' : Ballot u v}
    (hf : Evidence K f M) (hf' : Evidence K f' M') :
    Evidence K (f ≫ f') (fun i p g => M' i p g * M i p g) := by
  intro s
  obtain ⟨g,hf,h⟩ := hf s
  obtain ⟨g',hf',h'⟩ := hf' s
  refine ⟨g ≫ g',?_,?_⟩
  · rw [show Ballot.test s (fun i p g => M' i p g * M i p g) =
        (fun g => M'.test s g * M.test s g)
      from funext fun _ => by simp [Ballot.test,Matrix.map_mul]]
    exact hf.comp hf'
  · rw [CategoryTheory.Functor.map_comp, h, h']
    rfl

lemma eq_zero (hf : Evidence K f M) (ha : Accurate P K L)
    (he : ∀ s g, L s g → M s.i s.p g = 0) : f = 0 :=
  hf.eq .zero ha he

lemma eq_id {f : seat R B w x P ⟶ seat R B w x P} {M : Ballot w w}
    (hf : Evidence K f M) (ha : Accurate P K L)
    (he : ∀ s g, L s g → M s.i s.p g = 1) : f = 𝟙 _ :=
  hf.eq .id ha he

end Evidence

lemma Step.evidence (h : Step R B x P y P) (w : α → Wrd I) :
    Evidence K (h.arrow w) 1 := by
  have hf : Vote R B P x y (fun i => .id (w i)) := .id h.le
  rw [← hf.arrow_id h.le]
  rw [show (1 : Ballot w w) = fun i => (WOp.id (w i)).mat by funext i p g; simp]
  exact hf.evidence (by simp)

end Short
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
