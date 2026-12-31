module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Good
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Heated

/-!
# Completed box spaces

We obtain a common ambient for all good twists and active subsets,
by applying the directed subquotient construction to mer spaces
modulo fog. Thus every effective inclusion *is* a literal inclusion;
we can also compare images from arbitrary submodules of these mer
spaces. Even an arbitrary negative twist can be mapped in as long as
it is below a good twist.

We write box A d for the warmed mer image itself; and nib A d B a
for the pin denominator (B the axes tested by pins).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

variable {F}

theorem grow_induction {α : Type} [DecidableEq α] {s : Finset α}
    {motive : ∀ t, s ⊆ t → Prop}
    (refl : motive s le_rfl)
    (insert : ∀ {t : Finset α} {i} (p : s ⊆ t), i ∉ t → motive t p →
      motive (insert i t) (p.trans (Finset.subset_insert ..)))
    (t) (p : s ⊆ t) : motive t p := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases eq_or_ne s t with rfl | ne
    · exact refl
    obtain ⟨i,hi,hs⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne p ne)
    have h : s ⊆ t.erase i := fun _ h => Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem h hs,p h⟩
    have r := insert h (Finset.notMem_erase i t) (ih _ (Finset.erase_ssubset hi) h)
    simpa only [Finset.insert_erase hi] using r

theorem Good.moves (h : F.Good A d) (p : A ⊆ B) (q : B ⊆ F.I) :
    F.Moves A d B d := by
  induction B, p using grow_induction with
  | refl => exact Reflects.refl ..
  | @insert B i p hi ih =>
    let g := h.widen p ((Finset.subset_insert _ _).trans q)
    exact (ih g.sub).trans (F.moves_activate hi (q (Finset.mem_insert_self ..))
      g.ready (g.bounded hi))

/-- A common full-active upper bound. -/
theorem Good.both (h : F.Good A d) (g : F.Good B e) :
    ∃ x, F.Good F.I x ∧ F.Below d x ∧ F.Below e x ∧
      F.Moves A d F.I x ∧ F.Moves B e F.I x := by
  obtain ⟨d',d'',hd,hd',eqd⟩ := h.paid
  obtain ⟨e',e'',he,he',eqe⟩ := g.paid
  have dtop : d'+e' = d+(d''+e') := by rw [eqd]; abel
  have etop : d'+e' = e+(e''+d') := by rw [eqe]; abel
  refine ⟨_,(hd.add he).paid.good,?_,?_,?_,?_⟩
  · rw [dtop]; exact (hd'.add he).nn.mono fun _ => le_add_of_nonneg_right
  · rw [etop]; exact (he'.add hd).nn.mono fun _ => le_add_of_nonneg_right
  · rw [dtop]; exact (h.moves h.sub le_rfl).trans ((hd'.add he).moves h.full.ready)
  · rw [etop]; exact (g.moves g.sub le_rfl).trans ((he'.add hd).moves g.full.ready)

variable (F)

structure Pad where
  axes : Finset ℕ
  twist : ℕ → Paint K
  good : F.Good axes twist

def steps : Steps F.target F.raw where
  I := F.Pad
  ne := ⟨_,_,good_zero le_rfl⟩
  p i := F.sheet i.axes i.twist
  k i := F.fog i.axes i.twist
  sub _ := F.fog_sub
  both i j := by
    obtain ⟨_,h,-,-,g,g'⟩ := i.good.both j.good
    exact ⟨⟨_,_,h⟩,g,g'⟩
  solid _ := F.batch_solid _
  shut _ := shut_iInf fun _ => (F.batch_solid _).shut

abbrev Y := F.steps.space

def box (A : Finset ℕ) (d : ℕ → Paint K) : Submodule F.target.R F.Y :=
  F.steps.pass (F.sheet A d)

def nib (A : Finset ℕ) (d : ℕ → Paint K) (B : Finset ℕ) (a : ℝ) : Submodule F.target.R F.Y :=
  F.steps.pass (F.pierce A d B a)

theorem box_mono (p : A ⊆ B) (le : F.Below d e) : F.box A d ≤ F.box B e :=
  F.steps.pass_mono (F.sheet_mono p le)

theorem box_plus (nn : F.Below 0 c) : F.box A d ≤ F.box A (d+c) :=
  F.box_mono le_rfl (nn.mono fun _ => le_add_of_nonneg_right)

theorem box_less (nn : F.Below 0 c) : F.box A (d-c) ≤ F.box A d :=
  F.box_mono le_rfl (nn.mono fun _ => sub_le_self _)

theorem box_widen (p : A ⊆ B) : F.box A d ≤ F.box B d :=
  F.box_mono p (EventuallyLE.refl ..)

theorem box_away (h : ∀ᶠ n in F.lateFilter, F.Away A (c n)) :
    F.box A (d+c) = F.box A d :=
  congrArg F.steps.pass (F.batch_congr (h.mono fun _ => F.V_plus))

theorem box_less_away (h : ∀ᶠ n in F.lateFilter, F.Away A (c n)) :
    F.box A (d-c) = F.box A d := by
  rw [← F.box_away (d := d-c) h, sub_add_cancel]

theorem box_air (hi : i ∈ A) (a) :
    F.box A (d + F.air i a) = F.box A d :=
  congrArg F.steps.pass (F.batch_congr (.of_forall fun _ => F.V_off hi a))

theorem cover (x : F.Y) : ∃ d, F.Good F.I d ∧ x ∈ F.box F.I d := by
  obtain ⟨⟨_,_,g⟩,hx⟩ := F.steps.cover x
  exact ⟨_, g.full, F.box_widen g.sub hx⟩

theorem nib_mono {A' B'} (p : A ⊆ A') (de : F.Below d e) (q : B ⊆ B')
    (ab : a ≤ b) : F.nib A d B b ≤ F.nib A' e B' a :=
  F.steps.pass_mono (F.pierce_mono p de q ab)

theorem nib_anti (A d B) : Antitone (F.nib A d B) :=
  fun _ _ => F.nib_mono le_rfl (EventuallyLE.refl ..) le_rfl

theorem nib_more {B'} (q : B ⊆ B') : F.nib A d B a ≤ F.nib A d B' a :=
  F.nib_mono le_rfl (EventuallyLE.refl ..) q le_rfl

theorem nib_le : F.nib A d B a ≤ F.box A d :=
  F.steps.pass_mono F.pierce_le

theorem nib_one (hi : i ∈ B) :
    F.box A (d - F.nail i (F.depth a i)) ≤ F.nib A d B a :=
  F.steps.pass_mono (F.batch_mono (.of_forall fun _ => F.pocket_one hi))

@[simp] theorem nib_empty : F.nib A d ∅ a = ⊥ := by
  have : F.pierce A d ∅ a = ⊥ := by
    simp only [pierce,pocket_empty,batch,F.T.submodule_bot]
  rw [nib,this,Steps.pass_bot]

theorem nib_away (h : ∀ᶠ n in F.lateFilter, F.Away A (c n)) :
    F.nib A (d+c) B a = F.nib A d B a :=
  congrArg F.steps.pass (F.batch_congr (h.mono fun _ => F.den_away))

theorem nib_air (hi : i ∈ A) (x) : F.nib A (d + F.air i x) B a = F.nib A d B a := by
  rcases le_total 0 x with h | h
  · exact F.nib_away (.of_forall fun _ => F.away_off hi h)
  rw [← F.nib_away (d := d+_) (c := F.air i (-x))
    (.of_forall fun _ => F.away_off hi (neg_nonneg.mpr h)), map_neg, add_neg_cancel_right]

namespace Good

variable {F} (h : F.Good A d)
include h

abbrev pad : F.steps.I := ⟨_,_,h⟩

theorem dom : F.sheet A d ≤ F.steps.dom := F.steps.inDom h.pad
theorem solid : Solid (F.box A d) := F.steps.pass_solid h.pad

theorem solid_nib (B a) : Solid (F.nib A d B a) :=
  F.steps.solid_pass (F.batch_solid _) (F.pierce_le.trans h.dom)

theorem nib_insert :
    F.nib A d (insert i B) a = F.box A (d - F.nail i (F.depth a i)) ⊔ F.nib A d B a := by
  have sub : F.pierce A d B a ≤ F.steps.dom := F.pierce_le.trans h.dom
  rw [nib,nib,box,sup_comm, ← F.steps.pass_sup sub,sup_comm]
  congr 1
  simp only [pierce,pocket_insert]
  exact (F.batch_sup _ _).symm

theorem clear : (⨅ a, F.nib A d A a) = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  have all := (Submodule.mem_iInf _).mp hx
  obtain ⟨y,hy,e⟩ := all 0
  have yfog : y.val ∈ F.fog A d :=
    (Submodule.mem_iInf _).mpr fun a =>
      F.steps.pass_back h.pad _ (F.fog_le a) F.pierce_le (F.pierce_le hy) e (all a)
  exact e.symm.trans ((F.steps.pot.zero _).mpr ((F.steps.reflects h.pad).inker yfog))

theorem gone (hz : F.z ∈ A) : F.box A (d-F.nail F.z (F.b F.z)) = ⊥ := by
  apply le_bot_iff.mp
  rw [← h.clear]
  exact le_iInf fun a => by simpa [depth] using F.nib_one (d := d) (a := a) hz

theorem nib_perm (hz : F.z ∈ A) : F.nib A d (insert F.z B) a = F.nib A d B a := by
  rw [h.nib_insert, depth, ite_eq_left rfl, h.gone hz, bot_sup_eq]

theorem approx {p q : Submodule F.target.R F.Y} (hq : Shut q)
    (g : ∀ a, p ≤ q ⊔ F.nib A d A a) : p ≤ q := by
  have e := sup_iInf_of_solid hq (F.nib A d A) (fun a => (h.solid_nib A a).shut)
    ⟨_,h.solid_nib A 0⟩ (F.nib_anti .. |>.directed_ge)
  rw [h.clear,sup_bot_eq] at e
  exact (le_iInf g).trans e.symm.le

theorem shield {g : ℕ → Paint K}
    (k : ∀ᶠ n in F.lateFilter,
      (c n).axes ⊆ A ∧ (e n).axes ⊆ A ∧ F.F.Reg {c n,e n} ∧ F.F.Guard {c n,e n} (g n)) :
    F.box A (d-g) ≤ F.box A (d-c) ⊔ F.box A (d-e) := by
  have sub : F.sheet A (d-c) ≤ F.steps.dom :=
    (F.sheet_mono le_rfl (k.mono fun _ p =>
      sub_le_self _ (p.2.2.1.nonneg (Set.mem_insert ..)))).trans h.dom
  rw [box,box,box,← F.steps.pass_sup sub]
  apply F.steps.pass_mono
  rw [sheet,sheet,sheet,batch_sup]
  exact F.batch_mono ((h.ready.and k).mono fun _ ⟨hv,p,q,r,g⟩ => F.shield hv r p q g)

end Good

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
