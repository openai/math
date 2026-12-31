module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Critical unary reading

On a unary critical rectangle, sections identify with the slot by one pin. One can
*fetch* into that rectangle a unique representative of any section after raising by a pin
disjoint from the first.

Includes cast and incidence lemmas on sections.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
open DC Function

section
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
variable (F : Fabric R D) {G : Fabric R D} {K L : Set D} {a c s t u : D}

def Wup (h : s ≤ t) : F.W s →ₗ[R] F.W t :=
  Submodule.inclusion (F.W_mono h)

omit [AddCommGroup D] in
lemma Wup_val (h : s ≤ t) (x : F.W s) : (F.Wup h x).val = x.val := rfl

def castZ (K : Set D) (d : D) : F.W d →ₗ[R] (F.slot K d).cycles 0 :=
  ((F.rf K d).cycles 0).comp (F.Wcycles d).toLinearMap

lemma castZ_val (K d) (x : F.W d) :
    (F.castZ K d x).val = (F.rf K d).f ⟨x.val,x.property.1⟩ := rfl

lemma mkH_castZ (K d) (x : F.W d) :
    (F.slot K d).mkH 0 (F.castZ K d x) = F.castH K d x := rfl

lemma res_castH (h : K ⊆ L) (d) (x : F.W d) :
    (F.res h d).H 0 (F.castH K d x) = F.castH L d x := rfl

lemma up_castH [IsOrderedAddMonoid D] (K) (h : s ≤ t) (x : F.W s) :
    (F.up K h).H 0 (F.castH K s x) = F.castH K t (F.Wup h x) := rfl

lemma Pos.bij_castH_empty {F : Fabric R D} (p : F.Pos) (d) :
    Bijective (F.castH ∅ d) :=
  ((F.rf ∅ d).quasi_of_bijective (F.rf_empty_bij d) 0).comp
    ((p.w d).bij.comp (F.Wcycles d).bijective)

namespace Carries
variable {F} {f : F.A ⟶d G.A}

def Wmap (h : F.Carries G f c) (he : s+c ≤ t) : F.W s →ₗ[R] G.W t :=
  f.f.restrict fun _ hx => ⟨h.w he hx.1,(f.cycles 0 ⟨_,hx.2⟩).property⟩

lemma Wmap_val (h : F.Carries G f c) (he : s+c ≤ t) (x : F.W s) :
    (h.Wmap he x).val = f.f x.val := rfl

lemma map_castH [IsOrderedAddMonoid D] (h : F.Carries G f c) (K)
    (he : s+c ≤ t) (x : F.W s) :
    (h.map K he).H 0 (F.castH K s x) = G.castH K t (h.Wmap he x) := rfl

end Carries

structure Readway (s t a : D) : Prop where
  nn : 0 ≤ a
  le : s ≤ t
  pos : F.Pos
  bij : Bijective ((F.castH {a} t).comp (F.Wup le))

open Classical in
def fetch (s t a : D) : F.W t →ₗ[R] F.W s :=
  if h : F.Readway s t a then
    (LinearEquiv.ofBijective ((F.castH {a} t).comp (F.Wup h.le)) h.bij).symm.toLinearMap.comp
      (F.castH {a} t)
  else 0

variable {F}

namespace Readway
variable (h : F.Readway s t a)

lemma castH_fetch (x : F.W t) :
    F.castH {a} t (F.Wup h.le (F.fetch s t a x)) = F.castH {a} t x := by
  rw [fetch, dite_eq_left h]
  exact (LinearEquiv.ofBijective ((F.castH {a} t).comp (F.Wup h.le)) h.bij).apply_symm_apply _

lemma fetch_eq (x : F.W t) (y : F.W s) :
    F.fetch s t a x = y ↔ F.castH {a} t x = F.castH {a} t (F.Wup h.le y) := by
  rw [← h.castH_fetch]
  exact h.bij.1.eq_iff.symm

lemma fetch_Wup (x : F.W s) :
    F.fetch s t a (F.Wup h.le x) = x := (h.fetch_eq ..).2 rfl

include h

lemma fetch_iff (x : F.W t) (y : F.W s) :
    F.fetch s t a x = y ↔ x.val - y.val ∈ (F.w (t-a)).space := by
  rw [h.fetch_eq, ← sub_eq_zero, ← map_sub, castH_zero h.pos, F.den_singleton h.nn]
  rfl

lemma sub_fetch (x : F.W t) : x.val - (F.fetch s t a x).val ∈ F.W (t-a) :=
  ⟨(h.fetch_iff ..).mp rfl, (F.A.cycles 0).sub_mem x.property.2
    (F.fetch s t a x).property.2⟩

lemma fetch_sub (x : F.W t) : (F.fetch s t a x).val - x.val ∈ F.W (t-a) :=
  by simpa using (F.W _).neg_mem (h.sub_fetch x)

end Readway

variable [IsOrderedAddMonoid D]

lemma bij_castH_read (p : F.Pos) (ha : 0 ≤ a)
    (h : ∀ j, (F.slot ∅ (s-a)).Van j) :
    Bijective (F.castH {a} s) := by
  have se := (F.monic_empty ha).short s
  have b : Bijective ((F.cut ∅ a s).H 0) := by
    refine ⟨?_,fun x => (se.exact_H_δ 0 _ rfl x).mp ((h 1).elim ..)⟩
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z,rfl⟩ := (se.exact_H 0 y).mp hy
    rw [(h 0).elim z 0, map_zero]
  rw [show ({a} : Set D) = insert a ∅ by simp]
  exact b.comp (p.bij_castH_empty _)

lemma readway_of_van (p : F.Pos) (crt : F.CRT (t-s) a)
    (h : ∀ j, (F.slot ∅ (s-a)).Van j) : F.Readway s t a := by
  have le := sub_nonneg.mp crt.left
  refine ⟨crt.right, le, p, ?_⟩
  have b := crt.waive.bij_of le (by simp)
  exact ((F.up {a} le).quasi_of_bijective b 0).comp (bij_castH_read p crt.right h)

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
open DC Function

variable {R : Type} [Ring R]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]
  [AddCommGroup B] [Lattice B]
variable {F : Fabric R (Twist P S)} {b : Bed P S B}
variable {s t : Twist P S} {x : ℕ} {p : P}

structure Bed.Drape (b : Bed P S B) (x : ℕ) (p : P) (s t : Twist P S) : Prop where
  rect : s.2 = 0
  high (i : ℕ) : 0 ≤ b.w s i
  crit : b.w s x = b.pole p
  inc : ∃ q, t = s + mark x q ∧ p ⊓ q = 0

lemma Bed.Drape.nn (h : b.Drape x p s t) : 0 ≤ p := by
  obtain ⟨q,-,e⟩ := h.inc
  exact e ▸ inf_le_left

lemma Bed.Drape.rect' (h : b.Drape x p s t) : t.2 = 0 := by
  obtain ⟨q,rfl,-⟩ := h.inc
  simpa using h.rect

lemma Bed.Drape.le [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] (h : b.Drape x p s t) : s ≤ t := by
  obtain ⟨q,rfl,e⟩ := h.inc
  exact le_add_of_nonneg_right (mark_nonneg.mpr (e ▸ inf_le_right))


namespace Fabric.Aligned

variable (f : F.Aligned b)

include f

lemma rect_upper (rug : b.rug = 0) (rect : s.2 = 0) (high : ∀ i, 0 ≤ b.w s i) :
    (F.slot ∅ s).AtMost 0 := by
  rw [← ((F.rf ∅ s).quasi_of_bijective (F.rf_empty_bij _)).atMost_iff]
  have h : b.Hot (((∅ : Finset ℕ) : Set ℕ)ᶜ) s := by
    refine ⟨0,⟨le_rfl,fun _ _ => ?_⟩,fun i _ => ?_⟩
    · simpa [rect] using f.ok.free
    · simpa [rug] using high i
  simpa using f.upper ∅ h

lemma rect_lower (rug : b.rug = 0) (rect : s.2 = 0) (cold : b.w s x ≤ 0) :
    (F.slot ∅ s).AtLeast 1 := by
  rw [← ((F.rf ∅ s).quasi_of_bijective (F.rf_empty_bij _)).atLeast_iff]
  have h : b.Cold ((({x} : Finset ℕ) : Set ℕ)) s := by
    refine ⟨0,⟨le_rfl,fun _ _ => ?_⟩,fun i hi => ?_⟩
    · simpa [rect] using f.ok.free
    · have : i = x := by simpa using hi
      simpa [this,rug] using cold
  simpa using f.lower {x} h

lemma rect_van (rug : b.rug = 0) (rect : s.2 = 0) (high : ∀ i, 0 ≤ b.w s i)
    (crit : b.w s x = 0) (j : ℤ) :
    (F.slot ∅ s).Van j :=
  if h : 0 < j then f.rect_upper rug rect high j h
  else f.rect_lower rug rect crit.le j (by omega)

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

lemma readway (rug : b.rug = 0) (h : b.Drape x p s t) :
    F.Readway s t (mark x p) := by
  apply readway_of_van f.pos
  · obtain ⟨q,rfl,e⟩ := h.inc
    simpa using (f.covered x e).symm
  · have he : b.w (s - mark x p) x = 0 := by simp [Bed.w_sub,h.crit]
    refine f.rect_van rug (by simp [h.rect]) ?_ he
    intro i
    by_cases hi : i = x
    · simp [hi,he]
    simpa [Bed.w_sub, hi] using h.high i

lemma bij_castH (rug : b.rug = 0) (rect : s.2 = 0) (high : ∀ i, 0 ≤ b.w s i)
    (nn : 0 ≤ p) (crit : b.w s x = b.pole p) :
    Bijective (F.castH {mark x p} s) := by
  have h : b.Drape x p s s := ⟨rect,high,crit, 0, by simp, inf_eq_right.mpr nn⟩
  exact (f.readway rug h).bij

end Fabric.Aligned

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
