module
import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Spectral keys: labeled eigenvalues, with a multiplier slot, and multiplicative relations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open Polynomial Function

namespace Billow

abbrev Key (n : ℕ) := Option (Fin n)
abbrev Bar (n : ℕ) := Multiset (Key n)
abbrev Scale (n : ℕ) := Set (Bar n × Bar n)

variable {n : ℕ}

section Monoid

variable {R S : Type} [CommMonoid R] [CommMonoid S]

def play (t : Key n → R) (x : Bar n) := (x.map t).prod

@[simp]
lemma play_zero (t : Key n → R) : play t 0 = 1 := by simp [play]

@[simp]
lemma play_singleton (t : Key n → R) (i) : play t {i} = t i := by simp [play]

@[simp]
lemma play_add (t : Key n → R) (x y) : play t (x + y) = play t x * play t y := by simp [play]

lemma play_map {F} [FunLike F R S] [MonoidHomClass F R S] (f : F) (t : Key n → R) (x) :
    play (f ∘ t) x = f (play t x) := by simp [play, map_multiset_prod]

def scale (t : Key n → R) : Scale n := {p | play t p.1 = play t p.2}

lemma scale_map {F} [FunLike F R S] [MonoidHomClass F R S] (f : F) (t : Key n → R) :
    scale t ⊆ scale (f ∘ t) := by
  rintro ⟨x, y⟩ (h : play t x = play t y)
  change play _ x = play _ y
  rw [play_map, play_map, h]

end Monoid

def meter : Key n → ℕ
| none => 2
| some _ => 1

def weight (x : Bar n) := (x.map meter).sum

lemma play_meter {R : Type} [CommMonoid R] (z : R) (x : Bar n) :
    play (fun i => z ^ meter i) x = z ^ weight x := by
  induction x using Multiset.induction with
  | empty => simp [weight]
  | cons i x ih =>
    rw [← Multiset.singleton_add, play_add, ih, play_singleton]
    simp [weight, pow_add]

lemma exists_label {ι : Type} (s : Multiset ι) (hs : s.card = n) :
    ∃ u : Fin n → ι, Finset.univ.val.map u = s := by
  induction s using Quotient.ind with
  | _ l =>
    change l.length = n at hs
    subst n
    refine ⟨l.get, ?_⟩
    change Finset.univ.val.map _ = (l : Multiset ι)
    have : Finset.univ.val = (List.finRange l.length : Multiset (Fin l.length)) := by rfl
    rw [this, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

lemma finite_bars (n d : ℕ) : Set.Finite {x : Bar n | x.card ≤ d} := by
  refine ((Set.finite_Iic d).biUnion (fun k _ =>
    Set.finite_range (fun u : Fin k → Key n => Finset.univ.val.map u))).subset ?_
  intro x hx
  exact Set.mem_biUnion hx (exists_label _ rfl)

lemma exists_match {ι κ R : Type} [Fintype ι] [Fintype κ]
    (u : ι → R) (v : κ → R) (h : Finset.univ.val.map u = Finset.univ.val.map v) :
    ∃ e : ι ≃ κ, ∀ i, v (e i) = u i := by
  classical
  have count {ι : Type} [Fintype ι] (u : ι → R) (z : R) :
      Fintype.card {i // u i = z} = (Finset.univ.val.map u).count z := by
    rw [Fintype.card_subtype, Multiset.count_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun i _ => eq_comm))
  exact ⟨_, Equiv.ofFiberEquiv_map (fun z => Fintype.equivOfCardEq
    (by rw [count u, count v, h]))⟩

variable {R S : Type} [CommRing R] [CommRing S]

def form (t : Key n → R) : R[X] := ∏ i : Fin n, (X - C (t (some i)))

def Sounds (l : Scale n) (P : R[X]) (m : R) : Prop :=
  ∃ t, form t = P ∧ t none = m ∧ l ⊆ scale t

lemma form_map (f : R →+* S) (t : Key n → R) :
    form (f ∘ t) = (form t).map f := by
  simp [form, Polynomial.map_prod]

lemma form_relabel (t : Key n → R) (e : Equiv.Perm (Fin n)) :
    form (t ∘ Option.map e) = form t :=
  Equiv.prod_comp e (fun i => X - C (t (some i)))

lemma form_monic (t : Key n → R) : (form t).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma form_root (t : Key n → R) (i : Fin n) : (form t).IsRoot (t (some i)) := by
  rw [form, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

variable [IsDomain R]

lemma form_roots (t : Key n → R) :
    (form t).roots = Finset.univ.val.map (t ∘ some) := by
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map (t ∘ some)), Multiset.map_map]
  rfl

lemma form_root_iff (t : Key n → R) (z : R) :
    (form t).IsRoot z ↔ ∃ i : Fin n, t (some i) = z := by
  rw [← mem_roots (form_monic t).ne_zero, form_roots, Multiset.mem_map]
  simp

lemma form_eq (t s : Key n → R) (hp : form s = form t) (hm : s none = t none) :
    ∃ e : Equiv.Perm (Fin n), t ∘ Option.map e = s := by
  obtain ⟨e, h⟩ := exists_match (s ∘ some) (t ∘ some) (by rw [← form_roots, ← form_roots, hp])
  exact ⟨e, funext (Option.rec hm.symm h)⟩

lemma exists_form {P : R[X]} (h : P.Splits) (hm : P.Monic) (hd : P.natDegree = n)
    (m : R) : ∃ t : Key n → R, form t = P ∧ t none = m := by
  obtain ⟨t, ht⟩ := exists_label P.roots (h.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨Option.rec m t, ?_, rfl⟩
  rw [h.eq_prod_roots_of_monic hm, ← ht, Multiset.map_map]
  rfl

section Sharp
variable {K : Type} [CommMonoid K] {l : Scale n} {d : ℕ}

/-- A point on the diagonalizable group cut out by l, with all short
multiplicative relations given by l. (Definitions also allow non-units.) -/
def Sharp (l : Scale n) (d : ℕ) (t : Key n → K) : Prop :=
  l ⊆ scale t ∧
  ∀ (x y : Bar n), x.card ≤ d → y.card ≤ d → play t x = play t y → (x, y) ∈ l

def mute (l : Scale n) (i j : Fin n) : Scale n :=
  insert ({some i}, {some j}) l

def diff (l : Scale n) (i j : Fin n) : Prop :=
  ({some i}, {some j}) ∉ l

lemma Sharp.separates {t : Key n → K} (h : Sharp l d t) (hd : 1 ≤ d) (i j : Fin n)
    (e : t (some i) = t (some j)) : ({some i}, {some j}) ∈ l :=
  h.2 _ _ (by simpa) (by simpa) (by simp [e])

lemma sounds_mute {t : Key n → S} (ht : l ⊆ scale t) {i j : Fin n}
    (e : t (some i) = t (some j)) : Sounds (mute l i j) (form t) (t none) :=
  ⟨t, rfl, rfl, Set.insert_subset_iff.mpr ⟨by simp [scale, e], ht⟩⟩

lemma Sharp.unmuted {t : Key n → R} (h : Sharp l d t) (hd : 1 ≤ d)
    {i j : Fin n} (ne : diff l i j) : ¬ Sounds (mute l i j) (form t) (t none) := by
  rintro ⟨s, hp, hm, hs⟩
  obtain ⟨e, rfl⟩ := form_eq t s hp hm
  obtain ⟨eq, le⟩ := Set.insert_subset_iff.mp hs
  simp only [scale, _root_.Set.mem_ofPred_eq, play_singleton, comp_apply, Option.map_some] at eq
  let T := {p : Fin n × Fin n | t (some p.1) = t (some p.2)}
  have map : Set.MapsTo (e.prodCongr e) T T := by
    rintro ⟨u, v⟩ huv
    have := le (h.separates hd u v huv)
    change t (some (e u)) = t (some (e v))
    simpa only [scale, _root_.Set.mem_ofPred_eq, play_singleton, comp_apply, Option.map_some] using this
  obtain ⟨⟨p, hp⟩, eqp⟩ := Finite.surjective_of_injective (α := T) (f := map.restrict _ _ _)
    (fun _ _ he => Subtype.ext ((e.prodCongr e).injective (congrArg Subtype.val he)))
    ⟨(e i, e j), eq⟩
  have : p = (i, j) := (e.prodCongr e).injective (congrArg Subtype.val eqp)
  subst p
  exact ne (h.separates hd _ _ hp)

end Sharp

end Billow

namespace Billow

/-- Extend a character along an integral map. -/
lemma extend {R S k : Type} [CommRing R] [CommRing S] [Field k]
    [IsAlgClosed k] [Algebra R S] [Algebra.IsIntegral R S]
    (g : R →+* k) (hg : RingHom.ker (algebraMap R S) ≤ RingHom.ker g) :
    ∃ h : S →+* k, h.comp (algebraMap R S) = g := by
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  obtain ⟨I, -, hI, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker g) (⊥ : Ideal S) hg
  have hi : I.under R = RingHom.ker g := e
  let := (Ideal.Quotient.lift _ g (fun _ hx => hi.le hx)).toAlgebra
  have : Module.IsTorsionFree (R ⧸ I.under R) k := by
    refine Module.isTorsionFree_iff_algebraMap_injective.mpr
      ((injective_iff_map_eq_zero _).mpr ?_)
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr (hi.ge h)
  let f : (S ⧸ I) →ₐ[R ⧸ I.under R] k := IsAlgClosed.lift
  exact ⟨f.toRingHom.comp (Ideal.Quotient.mk I), RingHom.ext fun x =>
    f.commutes (Ideal.Quotient.mk _ x)⟩

end Billow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
