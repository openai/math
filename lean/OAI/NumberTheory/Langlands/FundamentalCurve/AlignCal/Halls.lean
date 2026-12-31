module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ink.InkSum
public import OAI.NumberTheory.Langlands.Recording.Record
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
Oracle room for recording the A successes; playing the grade spans.

A `Hall` marks active keys and fixes values for the rest.
Two modes:
* `Hall.span`, any Hall and in particular all slots active. Used
  to prove continuity using prefix ranks.
* `Hall.printer`, on slots active as determined by a given
  record. Gives grade sectors as albums and labels the graded cuts
  as playable. Used for partial derivatives and A grade.
These make the general Ink (PP-play) machinery accessible via the
standard `Recording.Record` presentation of record grading.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open CategoryTheory.Langlands

open scoped Ac

open Var

variable {N : Ac.{0}} [Tensor N] {K : Type}

variable [Abel N]

variable {M : ModeAlg} {C : Ac.{0}} [Abel C] [Tensor C]
variable {S : Stage M N C} {O : Oracle S}

open Recording

variable {I : Type}

def Oracle.layer (O : Oracle S) (x y : Noise) :
    Layers (O.slot x ⊗ₒ O.slot y) Bool :=
  Layers.two (O.pair x y).incl (O.pair x y).proj

def Oracle.room (O : Oracle S) (x : I ⊕ I → Noise) : Room I N where
  left i := O.slot (x (.inl i))
  right j := O.slot (x (.inr j))

def Oracle.pairs (O : Oracle S) (x : I ⊕ I → Noise) : (O.room x).PairLayers Bool :=
  fun i j => O.layer (x (.inl i)) (x (.inr j))

/-- A noise slot, either active or spectator. -/
inductive Pin (K : Type)
| wet (k : K)
| dry (t : Noise)

namespace Pin

def ctx : Pin K → Ctx K
| wet k => .leaf k
| dry _ => .one

def eval : Pin K → (K → Noise) → Noise
| wet k, x => x k
| dry t, _ => t


def ink (O : Oracle S) (p : Pin K) :
    Ink O.slot p.ctx (fun x => O.slot (p.eval x)) :=
  match p with
  | wet k => Ink.wet _ k
  | dry t => Ink.dry _ (O.slot t)

theorem honest (ho : O.Playbook) (p : Pin K) : (p.ink O).Honest := by
  cases p with
  | wet => exact Ink.Honest.wet ho _
  | dry => exact Ink.Honest.dry ho _

def Aligned : Pin K → Pin K → Bool → Prop
| wet _, wet _, b => b = false
| dry _, dry _, _ => True
| _, _, _ => False

def fee : Pin K → Pin K → Ink.Fee K
| wet k, wet l => Ink.ticket k l
| _, _ => 0

variable [TensorExact N] [TensorRightExact C]

theorem prints (ho : O.Playbook) (p q : Pin K) (b : Bool) (h : p.Aligned q b) :
    ((p.ink O).tensor (q.ink O)).Prints (p.fee q)
      (fun x => (O.layer (p.eval x) (q.eval x)).inc b)
      (fun x => (O.layer (p.eval x) (q.eval x)).read b) := by
  cases p <;> cases q <;> try exact False.elim h
  · rename_i k l
    change b = false at h
    subst b
    exact Ink.Prints.duo ho k l
  · rename_i t u
    exact Ink.Prints.dries ho ((O.layer t u).inc b) ((O.layer t u).read b)

theorem incidence (ho : O.Playbook) (p q : Pin K) (b : Bool) :
    ((p.ink O).tensor (q.ink O)).Can
      (fun x => ((O.layer (p.eval x) (q.eval x)).inc b).range) := by
  cases b with
  | true =>
    change Ink.Can _ (fun _ => (aid _).range)
    simp
    exact ((p.honest ho).tensor ho (q.honest ho)).can
  | false =>
    by_cases h : p.Aligned q false
    · exact (prints ho p q false h).range ho
    change Ink.Can _ (fun x => (O.pair (p.eval x) (q.eval x)).incl.range)
    simp
    cases p <;> cases q
    · exact (h rfl).elim
    · exact Ink.Can.duoL ho _ _
    · exact Ink.Can.duoR ho _ _
    · exact (h trivial).elim

end Pin

namespace Ink

variable [Finite I]

def grid (a : I → Ctx K) : Ctx K := Ink.tags _ (a ∘ tAll.index I)

def tiled {a : I → Ctx K} {Y : I → (K → Noise) → N}
    (A : ∀ i, Ink O.slot (a i) (Y i)) :
    Ink O.slot (grid a) (fun x => tAll fun i => Y i x) :=
  Ink.batch A (tAll.ctx I)

theorem Mirrors.tiledPerm {a : I → Ctx K} {Y : I → (K → Noise) → N}
    (A : ∀ i, Ink O.slot (a i) (Y i)) (e : Equiv.Perm I) :
    (tiled A).Mirrors (tiled fun i => A (e i)) (fun x => tAllPerm (fun i => Y i x) e) :=
  Mirrors.coh A (tAll.perm e)

theorem Mirrors.tiledMul {a b : I → Ctx K} {Y Z : I → (K → Noise) → N}
    (A : ∀ i, Ink O.slot (a i) (Y i)) (B : ∀ i, Ink O.slot (b i) (Z i)) :
    ((tiled A).tensor (tiled B)).Mirrors (tiled fun i => (A i).tensor (B i))
      (fun x => tAllMul (fun i => Y i x) (fun i => Z i x)) :=
  Mirrors.mul _ (fun j => A (tAll.index I j)) (fun j => B (tAll.index I j))

theorem sum_grid [Fintype I] (a : I → Ctx K) {G : Type*} [AddCommMonoid G] (f : K → G) :
    ∑ i, f ((grid a).lab i) = ∑ i, ∑ j, f ((a i).lab j) := by
  rw [grid, sum_tags]
  exact Fintype.sum_equiv (tAll.index I) _ _ (fun _ => rfl)

end Ink

structure Hall (I K : Type) where
  pin : I ⊕ I → Pin K

namespace Hall

variable (H : Hall I K)

def eval (x : K → Noise) (s : I ⊕ I) : Noise := (H.pin s).eval x

abbrev L (i : I) := H.pin (.inl i)
abbrev R (j : I) := H.pin (.inr j)

variable [Finite I]

def slotTags : Ctx K :=
  (Ink.grid fun i => (H.L i).ctx).pair (Ink.grid fun j => (H.R j).ctx)

def tags : Ctx K := Ctx.one.pair H.slotTags

def slotInk (O : Oracle S) :
    Ink O.slot H.slotTags (fun x => (O.room (H.eval x)).slot) :=
  (Ink.tiled fun i => (H.L i).ink O).tensor (Ink.tiled fun j => (H.R j).ink O)

def ink (O : Oracle S) (P : N) :
    Ink O.slot H.tags (fun x => P ⊗ₒ (O.room (H.eval x)).slot) :=
  (Ink.dry _ P).tensor (H.slotInk O)

theorem mirror (O : Oracle S) (p : Equiv.Perm I) :
    (H.slotInk O).Mirrors
      (Ink.tiled fun i => ((H.L i).ink O).tensor ((H.R (p i)).ink O))
      (fun x => (O.room (H.eval x)).pairUp p) :=
  (Ink.Mirrors.tensor (.refl _) (.tiledPerm (fun j => (H.R j).ink O) p)).trans
    (.tiledMul _ _)

variable [TensorExact N]

theorem slotHonest (ho : O.Playbook) : (H.slotInk O).Honest :=
  Ink.Honest.tensor ho
    (.array ho _ (fun i => (H.L (tAll.index I i)).honest ho))
    (.array ho _ (fun i => (H.R (tAll.index I i)).honest ho))

theorem honest (ho : O.Playbook) (P : N) : (H.ink O P).Honest :=
  .tensor ho (.dry ho _) (H.slotHonest ho)

theorem propagate (ho : O.Playbook) {P : N} (U : Sb P) :
    (H.ink O P).Can (fun _ => U.tensor ⊤) :=
  .tensor ho (.dry ho U) (H.slotHonest ho).can

variable [TensorRightExact C]
variable (ho : O.Playbook) {σ : Type} [Finite σ] (X : σ → N)
variable (p : σ → Equiv.Perm I)
include ho

theorem inc (a : σ × (I → Bool)) :
    (H.ink O (bipro X)).Can
      (fun x => (Record.inc X p (O.pairs (H.eval x)) a).range) := by
  have h := Ink.Can.array_range ho (tAll.shape I) (fun j =>
    (H.L (tAll.index I j)).incidence ho (H.R (p a.1 (tAll.index I j)))
      (a.2 (tAll.index I j)))
  simp_rw [Record.inc, Record.source, Mor.range_tensor, Mor.range_seq]
  exact Ink.Can.tensor ho (.dry ho (bipro.incl X a.1).range)
    (h.push ho (H.mirror O (p a.1)).inv)

variable {R : Type} (r : Record.Label σ I Bool R)

theorem span [Finite R] (s : Set R) :
    (H.ink O (bipro X)).Can
      (fun x => (Record.layers X p (O.pairs (H.eval x)) r).span s) :=
  .span ho _ (fun z => .desc_range ho (fun a : Record.Fiber r z =>
    H.inc ho X p a.1)) s

end Hall

namespace Hall

variable (H : Hall I K)

def Aligned (p : Equiv.Perm I) (b : I → Bool) : Prop :=
  ∀ i, (H.L i).Aligned (H.R (p i)) (b i)

variable [Fintype I]

def fee (p : Equiv.Perm I) : Ink.Fee K :=
  ∑ i, (H.L i).fee (H.R (p i))

variable [TensorExact N] [TensorRightExact C]
variable (ho : O.Playbook) {σ : Type} [Finite σ] (X : σ → N)
variable (p : σ → Equiv.Perm I)
include ho

theorem prints (a : σ × (I → Bool)) (ha : H.Aligned (p a.1) a.2) :
    (H.ink O (bipro X)).Prints (H.fee (p a.1))
      (fun x => Record.inc X p (O.pairs (H.eval x)) a)
      (fun x => Record.read X p (O.pairs (H.eval x)) a) := by
  have h := Ink.Prints.array ho (tAll.shape I) (fun j =>
    (H.L (tAll.index I j)).prints ho _ _ (ha (tAll.index I j)))
  rw [fee, ← Equiv.sum_comp (tAll.index I), ← zero_add (∑ j, _)]
  exact (Ink.Prints.dry ho (bipro.incl X a.1) (aid _)).tensor ho <|
    h.move ho (H.mirror O (p a.1)).inv

variable {R : Type} (r : Record.Label σ I Bool R) [Finite R] [LinearOrder R]

theorem printer (hinj : Function.Injective H.tags.lab)
    (z : R) (hz : ∀ a : Record.Fiber r z, H.Aligned (p a.1.1) a.1.2) :
    ∃ ink : ∀ a : Record.Fiber r z, Ink O.slot H.tags (fun x =>
      Record.out X p (O.pairs (H.eval x)) r z a),
      (∀ a, (ink a).Album (H.fee (p a.1.1))) ∧
      ∀ U : Sb (bipro X), (Ink.pile ink).Can
        (fun x => (Record.layers X p (O.pairs (H.eval x)) r).cut z (U.tensor ⊤)) := by
  obtain ⟨T,hT,g⟩ := Ink.Prints.pile ho hinj (H.honest ho _) <|
    fun a : Record.Fiber r z => H.prints ho X p a.1 (hz a)
  exact ⟨T,hT,fun U => g _ (.sup ho (H.propagate ho U) (H.span ho X p r (Set.Iio z)))⟩

end Hall

namespace Hall

def full (I : Type) : Hall I (I ⊕ I) := ⟨.wet⟩

open scoped Classical

variable (W : Finset (I ⊕ I)) (s : I ⊕ I → Noise)

def window : Hall I (I ⊕ I) where
  pin k := if k ∈ W then .wet k else .dry (s k)

lemma eval_window (x : I ⊕ I → Noise) (h : ∀ k, k ∉ W → x k = s k) :
    (window W s).eval x = x := by
  funext k
  by_cases hk : k ∈ W
  · simp [eval, window, hk, Pin.eval]
  · simp [eval, window, hk, Pin.eval, h k hk]

variable [Fintype I]

lemma sum_tags (H : Hall I K) {G : Type*} [AddCommMonoid G] (f : K → G) :
    ∑ i, f (H.tags.lab i) = ∑ k, ∑ i, f ((H.pin k).ctx.lab i) := by
  rw [Fintype.sum_sum_type]
  unfold tags slotTags
  rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Ink.sum_grid _ f) (Ink.sum_grid _ f)

set_option backward.isDefEq.respectTransparency.types false in
lemma window_sum {G : Type*} [AddCommMonoid G] (f : I ⊕ I → G) :
    ∑ i, f ((window W s).tags.lab i) = ∑ k ∈ W, f k := by
  rw [sum_tags, ← Finset.sum_filter_of_ne (p := fun k => k ∈ W)]
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show (window W s).pin k = .wet k by simp [window, hk]]
    change ∑ _ : Unit, f k = _
    simp
  · intro k _ h
    by_contra hk
    rw [show (window W s).pin k = .dry (s k) by simp [window, hk]] at h
    simp [Pin.ctx] at h

lemma window_image : Finset.univ.image (window W s).tags.lab = W := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have h := window_sum W s (fun i => if i = k then (1:ℕ) else 0)
  rw [Finset.sum_ite_eq'] at h
  rw [← not_iff_not]
  simpa [Finset.sum_eq_zero_iff_of_nonneg] using
    (show (∑ i, (if (window W s).tags.lab i = k then (1:ℕ) else 0)) = 0 ↔ k ∉ W by rw [h]; simp)

lemma window_inj : Function.Injective (window W s).tags.lab := by
  have h := window_sum W s (fun _ => (1:ℕ))
  have q : (Finset.univ.image (window W s).tags.lab).card =
      (Finset.univ (α := (window W s).tags.pos)).card := by
    rw [window_image]
    simpa using h.symm
  simpa using Finset.card_image_iff.mp q

end Hall
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
