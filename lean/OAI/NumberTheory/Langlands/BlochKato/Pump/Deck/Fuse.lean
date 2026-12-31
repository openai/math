module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.CoalBill
import Mathlib.Tactic.LinearCombination

/-!
# Positive modifications and band emissions

We realize a band of cut modifications by their lattice join.
The degree increments are sums of `spark` readings, and
we can credit all of the single-cell χ areas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

variable {D} {d e : B.D} {M N : F.Model}

/-! ## Joining positive modifications -/

section
variable [F.Sound] [ChargeAPI]
namespace Filled

lemma mono (h : D.Filled d M) (le : d ≤ e) : D.Filled e M :=
  ⟨h.nonneg.trans le, h.lo, h.hi.trans (D.line_mono le)⟩

omit [F.Sound] [ChargeAPI] in
lemma inf (h : D.Filled d M) (k : D.Filled e N) : D.Filled d (M ⊓ N) :=
  ⟨h.nonneg, le_inf h.lo k.lo, inf_le_left.trans h.hi⟩

omit [F.Sound] [ChargeAPI] in
lemma sup (h : D.Filled d M) (k : D.Filled d N) : D.Filled d (M ⊔ N) :=
  ⟨h.nonneg, h.lo.trans le_sup_left, sup_le h.hi k.hi⟩

variable (h : D.Filled d M) (k : D.Filled e N)
include h k

lemma add : D.Filled (d+e) (M ⊔ N) :=
  (h.mono (le_add_of_nonneg_right k.nonneg)).sup (k.mono (le_add_of_nonneg_left h.nonneg))

lemma meet (a : d ⊓ e = 0) : M ⊓ N = F.free := by
  have l := inf_le_inf h.hi k.hi
  rw [← D.line_inf, a, D.line_zero] at l
  exact le_antisymm l (le_inf h.lo k.lo)

lemma le_lift : M ≤ D.tw d N :=
  h.hi.trans ((D.tw_free d).symm.trans_le ((D.tw d).monotone k.lo))

lemma glue : Glue (D.phys d) (D.phys e) M N (M ⊔ N) := by
  refine ⟨⟨.of_le le_sup_left, 1, zero_le_one, ?_⟩, ⟨.of_le le_sup_right, 1, zero_le_one, ?_⟩⟩
  · rw [one_smul]
    exact sup_le (D.le_tw k.nonneg _) (k.le_lift h)
  · rw [one_smul]
    exact sup_le (h.le_lift k) (D.le_tw h.nonneg _)

lemma join (a : d ⊓ e = 0) : M ⊔ N = D.tw e M ⊓ D.tw d N :=
  le_antisymm
    (le_inf (sup_le (D.le_tw k.nonneg _) (k.le_lift h))
      (sup_le (h.le_lift k) (D.le_tw h.nonneg _)))
    ((inf_le_inf ((D.tw e).monotone le_sup_left) ((D.tw d).monotone le_sup_right)).trans_eq
      (by rw [inf_comm, ← D.tw_inf, a, D.tw_zero]))

lemma g_join (a : d ⊓ e = 0) {i X} (hx : X ∈ (D.g F.free i).dom) :
    D.g (M ⊔ N) i X + D.g F.free i X = D.g M i X + D.g N i X := by
  simp only [g_eq, ← mul_add]
  rw [F.ord.pot_glue (D.apart a) h.near k.near (h.glue k) hx]

lemma pay_join (a : d ⊓ e = 0) (hm : M.FiniteChi) (hn : N.FiniteChi) :
    D.pay M + D.pay N ≤ D.pay (M ⊔ N) := by
  simpa only [h.meet k a, pay_free, add_zero] using D.pay_super hm hn

end Filled
end

/-! ## Activation -/

variable (D)

def embers (b : Band B) (f : b.Cell → F.Generic) (t : Finset b.Cell) : F.Model :=
  t.fold (· ⊔ ·) F.free fun c => D.cup (b.d c) (f c)

def fuse (b : Band B) (f : b.Cell → F.Generic) := D.embers b f Finset.univ

def boost (b : Band B) (f : b.Cell → F.Generic) (i X) :=
  ∑ c, B.D.deg (b.d c) i * D.spark i (b.d c) X (f c)

structure EmbersOK (b : Band B) (f : b.Cell → F.Generic) (t : Finset b.Cell) (M : F.Model) :
    Prop where
  filled : D.Filled (∑ c ∈ t, b.d c) M
  le : ∀ c ∈ t, D.cup (b.d c) (f c) ≤ M
  tame : M.Tame
  pay : (∑ c ∈ t, D.pay (D.cup (b.d c) (f c))) ≤ D.pay M
  g {i X} (hx : X ∈ (D.g F.free i).dom) :
    D.g M i X = D.g F.free i X + ∑ c ∈ t, B.D.deg (b.d c) i * D.spark i (b.d c) X (f c)

variable [F.Sound] [ChargeAPI] {b : Band B} {f : b.Cell → F.Generic}

lemma fuse_free (hf : ∀ c, f c = ⊥) : D.fuse b f = F.free := by
  classical
  rw [fuse, embers]
  generalize (Finset.univ : Finset b.Cell) = t
  induction t using Finset.induction with
  | empty => rw [Finset.fold_empty]
  | @insert c t a ih => rw [Finset.fold_insert a, ih, hf, D.cup_bot, sup_idem]

variable {D} [Scope.SunAPI] [Scope.RoomAPI] {s : Scale}

lemma Valid.embers (h : D.Valid) (g : b.Good) (hf : ∀ c, F.Regular (f c)) (t) :
    D.EmbersOK b f t (D.embers b f t) := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [Deck.embers, Finset.fold_empty]
    exact ⟨by rw [Finset.sum_empty]; exact D.filled_free le_rfl, by simp,
      h.free, by simp [pay_free], by intros; simp⟩
  | @insert c t a ih =>
    rw [Deck.embers, Finset.fold_insert a, ← Deck.embers]
    have nn := g.nn c
    have sep := (g.split.mono (Finset.subset_univ _)).head a
    have tc := h.cup nn (g.compact c) (hf c)
    have fc := D.filled_cup nn (f c)
    refine ⟨?_, ?_, h.sup tc ih.tame, ?_, ?_⟩
    · rw [Finset.sum_insert a]
      exact fc.add ih.filled
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact le_sup_left
      · exact (ih.le i hi).trans le_sup_right
    · rw [Finset.sum_insert a]
      exact (add_le_add le_rfl ih.pay).trans
        (fc.pay_join ih.filled sep tc.adm.finite ih.tame.adm.finite)

    · intro i X hx
      rw [Finset.sum_insert a]
      linear_combination fc.g_join ih.filled sep hx +
        D.g_cup nn (F.rr.regular_good (hf c)).1 hx + ih.g hx

structure Fused (D : Deck F) (b : Band B) (f : b.Cell → F.Generic) : Prop extends
    D.Stores b f (D.fuse b f) where
  pay : D.dues b f ≤ D.pay (D.fuse b f)
  exact_gain {i X} (hx : X ∈ (D.g F.free i).dom) :
    D.g (D.fuse b f) i X = D.g F.free i X + D.boost b f i X

lemma Valid.fused (h : D.Valid) (g : b.Good) {x} (a : D.Coals s x f) :
    D.Fused b f :=
  let e := h.embers g (fun c => (a.each c).regular) Finset.univ
  ⟨⟨e.filled, e.tame, fun c => e.le c (Finset.mem_univ _)⟩, e.pay, e.g⟩

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
