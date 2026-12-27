module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Probes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Repeat


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

namespace RTests

/-- Place a test along one axis in an array. -/
abbrev Axis (T : RTests σ) (q : RCell T.d) (l : T.L) (a : Tray C) :=
  a.Repeat (.of (T.tgt l q))

variable {T : RTests σ} {q : RCell T.d} {l k : T.L} {a : Tray C} {m : Mass C}

namespace Axis

variable (r : T.Axis q l a)

def bit (A : Act σ X) : a.obj X ⟶ a.obj X :=
  (r.rows X).diag (r.rows X) (T.proj l q A)

lemma matched (A : Act σ X) :
    (r.rows X).Matches (r.rows X) (r.bit A) (T.proj l q A) :=
  (r.rows X).matches_diag ..

lemma idem (h : A.Valid (T.b l).s) : r.bit A ≫ r.bit A = r.bit A := by
  apply ((r.matched A).comp (r.matched A)).ext
  rw [proj_idem h]
  exact r.matched A

lemma eqv {s} (h : A.Valid ((T.b l).s ∪ s)) (hd : Disjoint (T.b l).s s) :
    (A.array a).Eqv (A.array a) s (r.bit A) := by
  have p := h.eval (T.b l).countable hd ((T.t l).p q)
  constructor
  filter_upwards [p.eqn] with x hx
  have e := r.along (A x)
  apply (e.comp (r.matched A)).ext
  erw [hx]
  exact (r.matched A).comp e

lemma preserves {U} (hu : A.Inv (T.b l).s U) :
    Subobject.MapsTo (r.bit A) ((a.rows X).cut U) ((a.rows X).cut U) := by
  rw [(r.grid X).cut]
  exact (r.matched A).maps (hu.eval _)

lemma square {f : X ⟶ Y} (h : A.Eqv B (T.b l).s f) :
    r.bit A ≫ a.map f = a.map f ≫ r.bit B := by
  apply ((r.matched A).comp (r.along f)).ext
  erw [proj_natural h]
  exact (r.along f).comp (r.matched B)

lemma card_eq : (Fintype.card r.ι : ℝ) * T.width l q = a.n := by
  exact_mod_cast r.card.symm

lemma mean (h : T.PairLaw m q A) {p : ℝ} (e : T.rate l q = T.width l q * p) :
    m.size (imageSubobject (r.bit A)) = m (a.obj X) * p := by
  rw [(r.matched A).image, m.size_cut, ← band, h.mean, e, m.tray, ← r.card_eq]
  ring

lemma read_eq (m : Mass C) (A : Act σ X) (U : Subobject X) :
    m.size (((a.rows X).cut U).push (r.bit A)) =
      Fintype.card r.ι * T.read m l q A U := by
  rw [(r.grid X).cut, (r.matched A).push, m.size_cut]; rfl

variable (a)
abbrev larger (q : RCell T.d) (k : T.L) := a.next (T.tgt k q)

def first (q : RCell T.d) (k : T.L) : T.Axis q k (larger a q k) :=
  a.right _

variable {a}

def later (k : T.L) : T.Axis q l (larger a q k) :=
  (a.left _).comp r

lemma bit_first (a : Tray C) (q : RCell T.d) (k : T.L) (A : Act σ X) :
    (first a q k).bit A = T.proj k q (A.array a) :=
  ((first a q k).matched A).ext ((A.align_array ..).eval _)

lemma bit_later (k : T.L) (A : Act σ X) :
    (r.later k).bit A = amap (T.tgt k q) (r.bit A) :=
  ((r.later k).matched A).ext ((matches_amap ..).prod (r.matched A))

def Pair (m : Mass C) (A : Act σ X) (s : T.Axis q k a) (p p' : ℝ) : Prop :=
  (r.bit A ≫ s.bit A = s.bit A ≫ r.bit A) ∧
    m.size (imageSubobject (r.bit A ≫ s.bit A)) = m (a.obj X) * p * p'

lemma pair_first (h : T.PairLaw m q A) (e : l ≠ k) {p p' : ℝ}
    (el : T.rate l q = T.width l q * p)
    (ek : T.rate k q = T.width k q * p') :
    (r.later k).Pair m A (first a q k) p p' := by
  simp only [Pair, bit_later, bit_first]
  refine ⟨(proj_natural (r.eqv (h.valid _) (T.disjoint e)) q).symm, ?_⟩
  erw [Subobject.image_comp, (matches_amap (T.tgt k q) (r.bit A)).image, ← read,
    (r.matched A).image, read_copy _ _ _ _ (r.align A _)]
  erw [h.pair e]
  rw [el, ek, m.tray, larger, Tray.n_next, Nat.cast_mul, ← r.card_eq]
  unfold width
  ring

variable {r} {s : T.Axis q k a} {p p' : ℝ}

lemma Pair.symm (h : r.Pair m A s p p') : s.Pair m A r p' p := by
  refine ⟨h.1.symm, ?_⟩
  simp only [← h.1, h.2]
  ring

lemma Pair.later (h : r.Pair m A s p p') (j) :
    (r.later j).Pair m A (s.later j) p p' := by
  simp only [Pair, bit_later]
  have L := (matches_amap (T.tgt j q) (r.bit A)).comp (matches_amap _ (s.bit A))
  constructor
  · apply L.ext
    rw [h.1]
    exact (matches_amap ..).comp (matches_amap ..)
  · erw [L.image, m.size_cut, h.2, m.tray, m.tray, larger, Tray.n_next, Nat.cast_mul]
    ring

end Axis

open Axis in
lemma PairLaw.repeatAxes (h : T.PairLaw m q A) {d n : ℕ} (l : Fin n → T.L)
    (inj : Function.Injective l) (w : ∀ i, T.width (l i) q = d)
    (p : Fin n → ℝ) (e : ∀ i, T.rate (l i) q = T.width (l i) q * p i) :
    ∃ (a : Tray C) (_ : a.n = d^n) (r : ∀ i, T.Axis q (l i) a),
      Pairwise fun i j => (r i).Pair m A (r j) (p i) (p j) := by
  induction n with
  | zero => exact ⟨.unit C, by simp, (fun i => Fin.elim0 i), fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,r,g⟩ := ih (fun i => l i.succ) (inj.comp (Fin.succ_injective _))
      (fun i => w i.succ) (fun i => p i.succ) (fun i => e i.succ)
    refine ⟨larger a q (l 0), ?_, Fin.cases (first a q (l 0)) (fun i => (r i).later _), ?_⟩
    · rw [larger, Tray.n_next, ← width, w, ha, pow_succ']
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro ne
    · exact (ne rfl).elim
    · exact ((r _).pair_first h (inj.ne ne.symm) (e _) (e _)).symm
    · exact (r _).pair_first h (inj.ne ne) (e _) (e _)
    · exact (g (ne ∘ congrArg Fin.succ)).later _

end RTests
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
