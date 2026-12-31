module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Divisor
public import OAI.NumberTheory.Langlands.BlochKato.Section.Paste

/-!
# Pointwise local equality on arbitrary regions

One may prove equality in the twist lattice by finite case splits on scalar positions:
it suffices to have equality locally on each region, meaning changes are supported
on some divisor vanishing identically there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Analysis.Langlands

open Section Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

inductive Spot (B : Surface G)
 | rel (z : TimeGroup G)
 | axis (i : Bool) (p : Nat.Primes) (z : Phase G p)

variable {B : Surface G}

def relEval (z : TimeGroup G) : LHom (Age G) ℝ where
  toLinearMap := Age.eval z
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

def axisEval {α : Type} {m : MeasurableSpace α} (z : α) : LHom (Mask m) ℝ where
  toFun x := x z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

def Spot.r : Spot B → LHom B.D ℝ
 | .rel z => (relEval z).comp B.age
 | .axis i p z => (axisEval z).comp ((B.depth p).comp (B.side i))

lemma spot_le {d e : B.D} (h : ∀ p : Spot B, p.r d ≤ p.r e) : d ≤ e :=
  B.le_iff.mpr ⟨fun z => h (.rel z), fun i => B.axis_le.mpr fun p z => h (.axis i p z)⟩

variable {M : Type} [Lattice M] [Twists M B.D]

def Agrees (s : Set (Spot B)) (x y : M) : Prop :=
  ∃ d : B.D, 0 ≤ d ∧ Near d x y ∧ ∀ p ∈ s, p.r d = 0

namespace Agrees

variable {s t : Set (Spot B)} {x y z w : M}

lemma eq (h : Agrees (univ : Set (Spot B)) x y) : x = y := by
  obtain ⟨d,_,n,r⟩ := h
  exact Near.zero.mp (n.mono (spot_le fun p => by simp [r]))

lemma refl (x : M) : Agrees s x x := ⟨0,le_rfl,.refl _,by simp⟩

lemma mono (h : Agrees s x y) (r : t ⊆ s) : Agrees t x y := by
  obtain ⟨_,p,n,i⟩ := h
  exact ⟨_,p,n,fun a ha => i a (r ha)⟩

lemma symm (h : Agrees s x y) : Agrees s y x := by
  obtain ⟨_,p,n,i⟩ := h
  exact ⟨_,p,n.symm,i⟩

lemma both (h : Agrees s x y) (k : Agrees s z w) :
    ∃ d : B.D, 0 ≤ d ∧ Near d x y ∧ Near d z w ∧ ∀ p ∈ s, p.r d = 0 := by
  obtain ⟨d,pos,n,i⟩ := h
  obtain ⟨e,_,m,j⟩ := k
  exact ⟨d ⊔ e,pos.trans le_sup_left,n.mono le_sup_left,m.mono le_sup_right,
    fun p hp => by rw [map_sup,i p hp,j p hp,sup_idem]⟩

lemma trans (h : Agrees s x y) (k : Agrees s y z) : Agrees s x z := by
  obtain ⟨_,p,n,m,i⟩ := h.both k
  exact ⟨_,p,n.trans m,i⟩

lemma union (h : Agrees s x y) (k : Agrees t x y) : Agrees (s∪t) x y := by
  obtain ⟨d,pos,n,i⟩ := h
  obtain ⟨e,q,m,j⟩ := k
  have a := le_inf pos q
  refine ⟨_,a,n.both m pos q,fun p hp => le_antisymm ?_ (p.r.nonneg a)⟩
  rcases hp with hs|ht
  · exact (p.r.monotone inf_le_left).trans (i p hs).le
  · exact (p.r.monotone inf_le_right).trans (j p ht).le

lemma cases (P : Spot B → Prop)
    (h : ∀ t, t ⊆ s → (∀ p∈t, P p) → Agrees t x y)
    (k : ∀ t, t ⊆ s → (∀ p∈t, ¬ P p) → Agrees t x y) : Agrees s x y :=
  ((h (s∩{p|P p}) inter_subset_left fun _ hp => hp.2).union
    (k (s∩{p|¬P p}) inter_subset_left fun _ hp => hp.2)).mono (by tauto_set)

lemma cases_any {ι : Type} [Fintype ι] (P : ι → Spot B → Prop)
    (h : ∀ i t, t ⊆ s → (∀ p∈t, P i p) → Agrees t x y)
    (k : ∀ t, t ⊆ s → (∀ p∈t, ∀ i, ¬ P i p) → Agrees t x y) :
    Agrees s x y := by
  classical
  replace k : ∀ t, t ⊆ s → (∀ p∈t, ∀ i∈Finset.univ, ¬ P i p) → Agrees t x y := by simpa
  generalize (Finset.univ : Finset ι) = u at k
  induction u using Finset.induction_on generalizing s with
  | empty => exact k s subset_rfl (by simp)
  | @insert i u _ ih =>
    apply cases (P i) (h i)
    intro t ts kt
    refine ih (fun j r rt => h j r (rt.trans ts)) (fun r rt g => k r (rt.trans ts) ?_)
    intro p hp j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact kt p (rt hp)
    · exact g p hp j hj

lemma here {d} (h : Here d x y) (g : ∀ p∈s, 0 < p.r d) : Agrees s x y := by
  obtain ⟨e,k,n⟩ := h
  refine ⟨_,k.right,n,fun p hp => le_antisymm ?_ (p.r.nonneg k.right)⟩
  have z : p.r d ⊓ p.r e ≤ 0 := by rw [←map_inf,k,map_zero]
  exact (inf_le_iff.mp z).resolve_left (g p hp).not_ge

lemma inf (h : Agrees s x y) (k : Agrees s z w) : Agrees s (x ⊓ z) (y ⊓ w) := by
  obtain ⟨_,p,n,m,i⟩ := h.both k
  exact ⟨_,p,n.inf m p,i⟩

lemma sup (h : Agrees s x y) (k : Agrees s z w) : Agrees s (x ⊔ z) (y ⊔ w) := by
  obtain ⟨_,p,n,m,i⟩ := h.both k
  exact ⟨_,p,n.sup m p,i⟩

lemma tw (h : Agrees s x y) (d) : Agrees s (twist d x) (twist d y) := by
  obtain ⟨_,p,n,i⟩ := h
  exact ⟨_,p,n.tw d,i⟩

end Agrees
end Descent
end OAI.NumberTheory.Langlands.BlochKato
