module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WhiskersAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers.Fold
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import OAI.NumberTheory.Langlands.Tensor.Tariff.Op

/-!
# Pricing scalar sheets from tensor prices

Using finite coordinates on support defines the price. We can read it off
in any compatible coordinates (by padding), e.g. those expressing a
product of sheets, or a site action on a rectangular window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers

open Price Price.Counter
open Tensor
open scoped Classical

variable {X : Type}

abbrev world (X : Type) := (Set.univ : Set X)
abbrev Page (X : Type) := Sheet k (world X)

def here (x : X) : world X := ⟨x, Set.mem_univ _⟩
def narrow (m : Mark X) : Mark (world X) := m.subtypeDomain (· ∈ world X)
lemma narrow_here (m : Mark X) (x : X) : narrow m (here x) = m x := rfl

variable {I J : Type}

def Displays (F : Format X I) (m : I → Mark (world X)) : Prop :=
  ∀ x i j, F.eqAt x i j ↔ m i (here x) = m j (here x)

variable {F : Format X I} {m : I → Mark (world X)}

lemma Displays.injective (r : Displays F m) : Function.Injective m :=
  fun _ _ h => F.sep fun _ => (r _ _ _).mpr (by rw [h])

lemma Displays.prod {G : Format X J} {n : J → Mark (world X)}
    (r : Displays F m) (s : Displays G n) :
    Displays (F.prod G) (fun i => Sheet.zip (m i.1) (n i.2)) := by
  intro x i j
  rw [Format.prod_eqAt, r, s, Sheet.zip_apply, Sheet.zip_apply, Nat.pair_eq_pair]

def pattern (S : Finset (Mark (world X))) : Format X S where
  eqAt x i j := i.val (here x) = j.val (here x)
  equiv _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  sep h := Subtype.ext (Finsupp.ext fun x => h x.val)
  finite := by
    let t := (S.biUnion (·.support)).image Subtype.val
    apply t.finite_toSet.subset
    rintro x ⟨i, j, h⟩
    by_contra hx
    have e (i : S) : i.val (here x) = 0 :=
      Finsupp.notMem_support_iff.mp (fun g => hx (Finset.mem_image_of_mem _
        (Finset.mem_biUnion.mpr ⟨_, i.property, g⟩)))
    exact h ((e i).trans (e j).symm)

lemma displays (S : Finset (Mark (world X))) : Displays (pattern S) Subtype.val :=
  fun _ _ _ => Iff.rfl

def ink (v : Page X) (i : v.support) := v i

variable (p : Tensor.Price X k)

def total (v : Page X) := wexp (p.eval (pattern v.support) (ink v))

lemma total_get [Finite I] (r : Displays F m) (v : Page X)
    (s : (v.support : Set _) ⊆ Set.range m) :
    total p v = wexp (p.eval F (fun i => v (m i))) := by
  choose f hf using show ∀ n : v.support, ∃ i, m i = n.val from fun n => s n.property
  unfold total
  refine congrArg wexp (p.eval_pad f (fun x n l => ?_) (fun n => ?_) (fun i hi => ?_))
  · rw [r, hf, hf]; rfl
  · rw [hf]; rfl
  · exact Finsupp.notMem_support_iff.mp fun h =>
      hi ⟨⟨m i, h⟩, r.injective (hf _)⟩

lemma total_fold [Fintype I] (r : Displays F m) (t : I → k) :
    total p (fold m t) = wexp (p.eval F t) := by
  have s : ((fold m t).support : Set _) ⊆ Set.range m :=
    fun _ h => not_not.mp fun g => Finsupp.mem_support_iff.mp h (fold_zero _ _ g)
  rw [total_get p r _ s]
  simp only [fold_apply r.injective]

lemma fold_ink (v : Page X) : fold Subtype.val (ink v) = v :=
  fold_finset v (Finset.Subset.refl _)

variable {p} (hp : p.Law .trivial)
include hp

lemma total_zero : total p 0 = 0 := by
  rw [total, wexp_eq_zero, hp.bot_iff]
  rfl

lemma total_cell (n) : total p (cell n) = 1 := by
  have r : Displays (.triv (X := X)) (fun _ : Unit => n) :=
    fun _ _ _ => iff_of_true trivial rfl
  simpa [fold, hp.scalar] using total_fold p r (fun _ => 1)

lemma total_smul (c) (v : Page X) : total p (c • v) = ‖(c : k)‖ * total p v := by
  rcases eq_or_ne c 0 with rfl | h
  · simp [total_zero hp]
  rw [← fold_ink v, ← fold_smul, total_fold p (displays _), total_fold p (displays _),
    norm_one_of_ne h, one_mul]
  have e := hp.smul c (pattern v.support) (ink v)
  rw [Tariff.charge_trivial h, zero_add] at e
  exact congrArg wexp e

lemma total_cross (v w) :
    total p (Sheet.cross v w) = total p v * total p w := by
  rw [← fold_ink v, ← fold_ink w, ← fold_cross, total_fold p ((displays _).prod (displays _)),
    hp.prod, wexp_add, fold_ink, fold_ink]
  rfl

omit hp in
private lemma strip (j : world X) (W : Strip j) :
    Displays ((Format.single j.val).prod (pattern W.T)) W.mark := by
  intro x i l
  rw [Format.prod_eqAt, Format.single_eqAt, displays]
  by_cases h : x = j.val
  · subst x
    rw [show here j.val = j from rfl, W.slot, W.slot, W.blank, W.blank]
    simp
  · have e : here x ≠ j := fun g => h (congrArg Subtype.val g)
    rw [W.away _ e, W.away _ e]
    simp [h]

lemma total_turn (j : world X) (a) (v : Page X) :
    total p (Sheet.turn j a v) ≤ total p v := by
  obtain ⟨W, h⟩ := Strip.covering j (v.support ∪ (Sheet.turn j a v).support)
  have hv : (v.support : Set _) ⊆ Set.range W.mark :=
    fun _ h' => h (Finset.mem_union_left _ h')
  rw [total_get p (strip j W) _ (fun _ h' => h (Finset.mem_union_right _ h')),
    total_get p (strip j W) _ hv, wexp_le_wexp]
  let t i := v (W.mark i)
  let M : Matrix W.U W.U k := Matrix.of fun u l => Mat.run a (cell l.val) u.val
  have eqn : (fun i => Sheet.turn j a v (W.mark i)) = Tensor.act M t := by
    funext ⟨u, i⟩
    rw [← fold_get W.inj v hv, W.turn, Tensor.act, finsum_eq_sum_of_fintype]
    rfl
  rw [eqn]
  exact (hp.matrix j.val M (pattern W.T) t).trans
    (add_le_of_nonpos_right (Tariff.op_trivial_le M))

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers
