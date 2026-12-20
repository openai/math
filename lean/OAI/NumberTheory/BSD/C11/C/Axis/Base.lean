module

public import OAI.NumberTheory.BSD.C11.Tors
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Axis

open ShaFiniteness ShaFiniteness.Stage

section

variable {W : Type*} [AddCommGroup W]

/-- Code evaluation on any `n` arguments gives arbitrary data uniquely. -/
def MDS (c : AddSubgroup (Tors → W)) (n : ℕ) : Prop :=
  ∀ I : Finset Tors, I.card = n → ∀ v : I → W, ∃! f : Tors → W, f ∈ c ∧ ∀ i : I, f i = v i

variable {c : AddSubgroup (Tors → W)} {n : ℕ}

namespace MDS

lemma unique (h : MDS c n) {I : Finset Tors} (hn : n ≤ I.card)
    {f g : Tors → W} (hf : f ∈ c) (hg : g ∈ c)
    (eq : ∀ i : I, f i = g i) : f = g := by
  obtain ⟨J, sub, card⟩ := Finset.exists_subset_card_eq hn
  exact (h _ card (fun i => g i)).unique
    ⟨hf, fun i => eq ⟨i, sub i.property⟩⟩ ⟨hg, fun _ => rfl⟩

lemma unique_infinite (h : MDS c n) {I : Set Tors} (hn : I.Infinite)
    {f g : Tors → W} (hf : f ∈ c) (hg : g ∈ c)
    (eq : ∀ i ∈ I, f i = g i) : f = g := by
  obtain ⟨J, sub, card⟩ := hn.exists_subset_card_eq n
  exact h.unique card.ge hf hg fun i => eq i (sub i.property)

lemma interpolate (h : MDS c n) {I : Finset Tors} (hn : I.card ≤ n) (v : I → W) :
    ∃ f : Tors → W, f ∈ c ∧ ∀ i : I, f i = v i := by
  obtain ⟨J, sub, card⟩ := Infinite.exists_superset_card_eq I n hn
  obtain ⟨f, hf, he⟩ := (h J card fun i => Function.extend Subtype.val v 0 i).exists
  exact ⟨f, hf, fun i => (he ⟨_, sub i.property⟩).trans
    (Subtype.val_injective.extend_apply v 0 i)⟩

lemma interpolate_one (h : MDS c n) (hn : 1 ≤ n) (i : Tors) (v : W) :
    ∃ f : Tors → W, f ∈ c ∧ f i = v := by
  obtain ⟨f, hf, he⟩ := h.interpolate (I := {i}) (by simpa using hn) (fun _ => v)
  exact ⟨f, hf, he ⟨i, by simp⟩⟩

lemma eq_of_le {d : AddSubgroup (Tors → W)}
    (h : MDS c n) (h' : MDS d n) (le : c ≤ d) : c = d := by
  refine le_antisymm le (fun g hg => ?_)
  obtain ⟨I, card⟩ := Infinite.exists_subset_card_eq Tors n
  obtain ⟨f, hf, he⟩ := h.interpolate card.le (fun i => g i)
  exact h'.unique card.ge (le hf) hg he ▸ hf

end MDS
end

variable {C : Stage} {W : C.Obj}

/-- Finite projections are cuts. -/
def Admissible (c : AddSubgroup (Tors → W)) : Prop :=
  ∀ I : Finset Tors, ∃ u : (C.copies I W).Cut, ∀ v : I → W,
    v ∈ u ↔ ∃ f : Tors → W, f ∈ c ∧ ∀ i : I, f i = v i

/-- For prescribed values on `n` arguments with all but one zero, each endomorphism
giving the tuple value at an argument `r` belongs to `S`.
(When the code is admissible and MDS, the endomorphism exists uniquely.) -/
def CoeffsIn (c : AddSubgroup (Tors → W)) (n : ℕ) (S : Subring W.End) : Prop :=
  ∀ I : Finset Tors, I.card = n → ∀ (i : I) (r : Tors) (e : W.End),
    (∀ x : W, ∃ f ∈ c, f i = x ∧ (∀ j : I, j ≠ i → f j = 0) ∧ f r = e x) → e ∈ S

namespace MDS

open ShaFiniteness.Stage.Obj

variable {c : AddSubgroup (Tors → W)} {n : ℕ}

/-- Reading a tuple at another argument is a stage morphism. -/
lemma reader (h : MDS c n) (ha : Admissible c)
    {I : Finset Tors} (hn : I.card = n) (r : Tors) :
    ∃ read : C.copies I W ⟶ₒ W, ∀ f ∈ c, f r = read (fun i : I => f i) := by
  classical
  let J := insert r I
  let s : J := ⟨r, Finset.mem_insert_self ..⟩
  let j (i : I) : J := ⟨i, Finset.mem_insert_of_mem i.prop⟩
  obtain ⟨u, hu⟩ := ha J
  let lift (f : Tors → W) (hf : f ∈ c) : u.sub :=
    ⟨(fun i : J => f i), (hu _).mpr ⟨f, hf, fun _ => rfl⟩⟩
  let ev (i : J) : u.sub ⟶ₒ W := (eval (fun _ => W) i).comp u.incl
  let p : u.sub ⟶ₒ C.copies I W := Hom.pi fun i => ev (j i)
  have pinj : Function.Injective p := by
    intro x y he
    obtain ⟨f, hf, fx⟩ := (hu _).mp x.property
    obtain ⟨g, hg, gy⟩ := (hu _).mp y.property
    have eq : f = g := h.unique hn.ge hf hg fun i =>
      (fx (j i)).trans ((congrFun he i).trans (gy (j i)).symm)
    apply Subtype.ext
    funext i
    exact (fx i).symm.trans ((congrFun eq _).trans (gy i))
  have psurj : Function.Surjective p := fun x => by
    obtain ⟨f, hf, he⟩ := h.interpolate hn.le x
    exact ⟨lift f hf, funext he⟩
  let iso := Iso.mk p ⟨pinj, psurj⟩
  exact ⟨(ev s).comp iso.symm.hom, fun f hf =>
    congrArg (ev s) (iso.symm_apply_apply (lift f hf)).symm⟩

/-- Interpolate with operator data. -/
lemma operators (h : MDS c n) (ha : Admissible c)
    {U : C.Obj} {I : Finset Tors} (hn : I.card = n) (v : I → (U ⟶ₒ W)) :
    ∃ a : Tors → (U ⟶ₒ W), (∀ x : U, (fun t => a t x) ∈ c) ∧ ∀ i : I, a i = v i := by
  choose read hr using h.reader ha hn
  let a (t : Tors) : U ⟶ₒ W := (read t).comp (Hom.pi v)
  have hh (x : U) : (fun t => a t x) ∈ c ∧ ∀ i : I, a i x = v i x := by
    obtain ⟨f, hf, he⟩ := h.interpolate hn.le fun i => v i x
    have eq : f = fun t => a t x :=
      funext fun t => (hr t f hf).trans (congrArg (read t) (funext he))
    rw [eq] at hf he
    exact ⟨hf, he⟩
  exact ⟨a, fun x => (hh x).1, fun i => DFunLike.ext _ _ fun x => (hh x).2 i⟩

end MDS

open ShaFiniteness.Stage.Obj

/-- Lagrange column for interpolating at a slot in a finite argument set. -/
structure IsColumn (c : AddSubgroup (Tors → W)) {I : Finset Tors} (i : I)
    (a : Tors → W.End) : Prop where
  mem (x : W) : (fun t => a t x) ∈ c
  diag : a i = 1
  off (j : I) : j ≠ i → a j = 0

variable {c : AddSubgroup (Tors → W)} {n : ℕ} {I : Finset Tors}

lemma CoeffsIn.column {S : Subring W.End} (h : CoeffsIn c n S)
    (hn : I.card = n) {i : I} {a : Tors → W.End} (ha : IsColumn c i a) (t : Tors) :
    a t ∈ S :=
  h _ hn i t _ fun x =>
    ⟨_, ha.mem x, by simp [ha.diag], fun j hj => by simp [ha.off j hj], rfl⟩

lemma IsColumn.sum_mem {a : I → Tors → W.End}
    (ha : ∀ i, IsColumn c i (a i)) (x : I → W) :
    (fun t => ∑ i : I, a i t (x i)) ∈ c := by
  have he := c.sum_mem (t := Finset.univ) fun i _ => (ha i).mem (x i)
  convert he using 1
  funext t
  rw [Finset.sum_apply]

lemma IsColumn.sum_eq {a : I → Tors → W.End}
    (ha : ∀ i, IsColumn c i (a i)) (x : I → W) (j : I) :
    ∑ i : I, a i j (x i) = x j := by
  rw [Finset.sum_eq_single j]
  · simp [(ha j).diag]
  · exact fun i _ hij => by simp [(ha i).off j hij.symm]
  · simp

lemma MDS.exists_column (h : MDS c n) (ha : Admissible c)
    (hn : I.card = n) (i : I) : ∃ a, IsColumn c i a := by
  classical
  obtain ⟨a, hm, he⟩ := h.operators ha (U := W) hn (fun j => if j = i then 1 else 0)
  exact ⟨a, hm, by simp [he], fun j hj => by simp [he, hj]⟩

lemma MDS.mem_iff (h : MDS c n) (hn : I.card = n) {a : I → Tors → W.End}
    (ha : ∀ i, IsColumn c i (a i)) (f : Tors → W) :
    f ∈ c ↔ ∀ t, f t = ∑ i : I, a i t (f i) := by
  have hm := IsColumn.sum_mem ha (fun i => f i)
  constructor
  · intro hf
    exact congrFun (h.unique hn.ge hf hm fun j => (IsColumn.sum_eq ha (fun i => f i) j).symm)
  · intro hf
    rw [funext hf]
    exact hm

lemma MDS.operators_mem (h : MDS c n) (ha : Admissible c)
    {S : Subring W.End} (hs : CoeffsIn c n S)
    (hn : I.card = n) {f : Tors → W.End} (hf : ∀ x, (fun t => f t x) ∈ c)
    (hI : ∀ i : I, f i ∈ S) (t : Tors) : f t ∈ S := by
  choose a ca using h.exists_column ha hn
  have : f t = ∑ i : I, a i t * f i := by
    ext x
    rw [Hom.sum_apply]
    exact (h.mem_iff hn ca _).mp (hf x) t
  rw [this]
  exact S.sum_mem fun i _ => S.mul_mem (hs.column hn (ca i) t) (hI i)

end OAI.NumberTheory.BSD.C11.Axis
