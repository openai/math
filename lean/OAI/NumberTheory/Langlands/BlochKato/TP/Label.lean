module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Finite idempotent partitions and lookup

Used for sensors/pulses in TP. A label with alphabet `α` on a ring `R` is a
finite idempotent partition of unity indexed by `α`. We realize this as a
locally constant function Spec(R) → α, giving pointwise ops and automatically
finite range by quasi-compactness.

* `Label.cell x a` is the corresponding idempotent.
* `lookup R : Label R R →+* R` returns piecewise the indicated element.
* `push` transports labels along a ring map.

To check identities use `Label.germ_ext` and `Label.germ_lookup`.
No reducedness needed.

The basic API is Mathlib's: `LocallyConstant.map`,
`LocallyConstant.range_finite`, `LocallyConstant.ext`, pointwise algebra.
After these ops `Label`-specific functions may need explicitly qualifying
rather than using dot notation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- A finite-valued label on the idempotent spectrum of a ring. -/
abbrev Label (R : Type*) [CommRing R] (α : Type*) :=
  LocallyConstant (PrimeSpectrum R) α

namespace Label

open PrimeSpectrum

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {α β γ : Type*}

/-- Constant label. -/
@[expose] def const (R : Type*) [CommRing R] (a : α) : Label R α :=
  LocallyConstant.const _ a

@[simp] theorem const_apply (a : α) (p : PrimeSpectrum R) : const R a p = a := rfl

/-- Apply a binary operation pointwise. -/
@[expose] def map₂ (f : α → β → γ) (x : Label R α) (y : Label R β) : Label R γ :=
  ⟨_, x.isLocallyConstant.comp₂ y.isLocallyConstant f⟩

@[simp] theorem map₂_apply (f : α → β → γ) (x : Label R α) (y : Label R β)
    (p : PrimeSpectrum R) : map₂ f x y p = f (x p) (y p) := rfl

theorem map_apply (f : α → β) (x : Label R α) (p : PrimeSpectrum R) :
    x.map f p = f (x p) := rfl

/-- Transport along a ring map. -/
@[expose] def push (f : R →+* S) (x : Label R α) : Label S α :=
  x.comap ⟨_, continuous_comap f⟩

@[simp] theorem push_apply (f : R →+* S) (x : Label R α) (q : PrimeSpectrum S) :
    push f x q = x (comap f q) := rfl

@[simp] theorem push_id (x : Label R α) : push (.id R) x = x := rfl

theorem push_comp (f : R →+* S) (g : S →+* T) (x : Label R α) :
    push (g.comp f) x = push g (push f x) := rfl

theorem push_map (f : R →+* S) (x : Label R α) (g : α → β) :
    push f (x.map g) = (push f x).map g := rfl

theorem push_map₂ (f : R →+* S) (x : Label R α) (y : Label R β) (g : α → β → γ) :
    push f (map₂ g x y) = map₂ g (push f x) (push f y) := rfl

@[simp] theorem push_const (f : R →+* S) (a : α) : push f (const R a) = const S a := rfl

/-- Localization at a prime. -/
@[expose] def germ (p : PrimeSpectrum R) : R →+* Localization.AtPrime p.asIdeal :=
  algebraMap _ _

theorem germ_ext {x y : R} (h : ∀ p, germ p x = germ p y) : x = y := by
  let I := (⊥ : Ideal R).colon {x-y}
  have hi (r : R) : r ∈ I ↔ r*x = r*y := by
    simp only [I, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_sub,
      sub_eq_zero]
  by_contra hne
  obtain ⟨P,hP,hle⟩ := I.exists_le_maximal fun h => hne <| by
    simpa using (hi 1).mp ((I.eq_top_iff_one).mp h)
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl
    (Localization.AtPrime P)).mp (h ⟨P,inferInstance⟩)
  exact c.2 (hle ((hi _).mpr hc))

set_option backward.isDefEq.respectTransparency.types false in
theorem germ_eq_map (f : R →+* S) (q : PrimeSpectrum S) {x y : R}
    (h : germ (comap f q) x = germ (comap f q) y) : germ q (f x) = germ q (f y) := by
  unfold germ at h ⊢
  simpa only [Localization.localRingHom_to_map] using
    congrArg (Localization.localRingHom (comap f q).asIdeal q.asIdeal f rfl) h

theorem germ_isUnit (p : PrimeSpectrum R) (x : R) :
    IsUnit (germ p x) ↔ p ∈ basicOpen x :=
  IsLocalization.AtPrime.isUnit_to_map_iff _ _ _

theorem germ_idem (p : PrimeSpectrum R) {e : R} (he : IsIdempotentElem e)
    [Decidable (p ∈ basicOpen e)] : germ p e = if p ∈ basicOpen e then 1 else 0 := by
  have h := (he.map (germ p)).eq
  split
  next hm => exact ((germ_isUnit p e).mpr hm).mul_left_cancel (h.trans (mul_one _).symm)
  next hm =>
    have hu := (IsLocalRing.isUnit_or_isUnit_one_sub_self (germ p e)).resolve_left
      (fun hu => hm ((germ_isUnit p e).mp hu))
    apply hu.mul_left_cancel
    rw [sub_mul, one_mul, h, sub_self, mul_zero]

private theorem exists_cell (x : Label R α) (a : α) :
    ∃ e : R, IsIdempotentElem e ∧ {p | x p = a} = basicOpen e :=
  exists_idempotent_basicOpen_eq_of_isClopen (x.isLocallyConstant.isClopen_fiber a)

/-- The idempotent of a label value. -/
def cell (x : Label R α) (a : α) : R :=
  (exists_cell x a).choose

theorem cell_idem (x : Label R α) (a : α) : IsIdempotentElem (cell x a) :=
  (exists_cell x a).choose_spec.1

@[simp] theorem mem_cell (x : Label R α) (a : α) (p : PrimeSpectrum R) :
    p ∈ basicOpen (cell x a) ↔ x p = a :=
  Set.ext_iff.mp (exists_cell x a).choose_spec.2.symm p

theorem germ_cell (p : PrimeSpectrum R) (x : Label R α) (a : α) [Decidable (x p = a)] :
    germ p (cell x a) = if x p = a then 1 else 0 := by
  classical
  rw [germ_idem _ (cell_idem ..)]
  simp only [mem_cell]

@[simp] theorem cell_eq_zero (x : Label R α) (a : α) :
    cell x a = 0 ↔ a ∉ Set.range x := by
  classical
  constructor
  · rintro h ⟨p,rfl⟩
    simpa [h] using germ_cell p x (x p)
  · intro h
    apply germ_ext
    intro p
    rw [map_zero, germ_cell, ite_eq_right (fun e => h ⟨p,e⟩)]

theorem cell_ext {x y : Label R α} (h : ∀ a, cell x a = cell y a) : x = y := by
  ext p
  rw [← mem_cell, h, mem_cell]

@[simp] theorem cell_mul_of_ne (x : Label R α) {a b : α} (h : a ≠ b) :
    cell x a * cell x b = 0 := by
  classical
  apply germ_ext
  intro p
  rw [map_mul, germ_cell, germ_cell, map_zero]
  by_cases ha : x p = a
  · rw [ite_eq_right (show x p ≠ b from ha ▸ h), mul_zero]
  · rw [ite_eq_right ha, zero_mul]

@[simp] theorem cell_push (f : R →+* S) (x : Label R α) (a : α) :
    cell (push f x) a = f (cell x a) := by
  apply basicOpen_injOn_isIdempotentElem (cell_idem _ _) ((cell_idem x a).map _)
  ext q
  exact (mem_cell (push f x) a q).trans (mem_cell x a (comap f q)).symm

theorem germ_mix (x : Label R α) (f : α → R) (p : PrimeSpectrum R)
    {s : Finset α} (hs : x p ∈ s) :
    germ p (∑ a ∈ s, cell x a * f a) = germ p (f (x p)) := by
  classical
  rw [map_sum, Finset.sum_eq_single_of_mem _ hs]
  · rw [map_mul, germ_cell, ite_eq_left rfl, one_mul]
  · intro a _ h
    rw [map_mul, germ_cell, ite_eq_right (Ne.symm h), zero_mul]

theorem sum_cell (x : Label R α) {s : Finset α} (hs : ∀ p, x p ∈ s) :
    ∑ a ∈ s, cell x a = 1 := by
  apply germ_ext
  intro p
  simpa only [mul_one] using germ_mix x (fun _ => 1) p (hs p)

private theorem exists_lookup (R : Type*) [CommRing R] :
    ∃ L : Label R R →+* R, ∀ p x, germ p (L x) = germ p (x p) := by
  let L (x : Label R R) := ∑ a ∈ x.range_finite.toFinset, cell x a * a
  have h (p) (x) : germ p (L x) = germ p (x p) :=
    germ_mix x id p ((Set.Finite.mem_toFinset _).mpr ⟨p,rfl⟩)
  exact ⟨{
      toFun := L
      map_zero' := germ_ext fun p => h p _
      map_one' := germ_ext fun p => h p _
      map_mul' x y := germ_ext fun p => by rw [map_mul, h, h, h, ← map_mul]; rfl
      map_add' x y := germ_ext fun p => by rw [map_add, h, h, h, ← map_add]; rfl
    }, h⟩

/-- Piecewise lookup on a finite idempotent partition. -/
def lookup (R : Type*) [CommRing R] : Label R R →+* R :=
  (exists_lookup R).choose

@[simp] theorem germ_lookup (p : PrimeSpectrum R) (x : Label R R) :
    germ p (lookup R x) = germ p (x p) :=
  (exists_lookup R).choose_spec p x

theorem lookup_eq (x : Label R R) (a : R) :
    lookup R x = a ↔ ∀ p, germ p (x p) = germ p a :=
  ⟨fun h p => h ▸ (germ_lookup p x).symm,
    fun h => germ_ext fun p => (germ_lookup p x).trans (h p)⟩

@[simp] theorem lookup_const (a : R) : lookup R (const R a) = a :=
  (lookup_eq ..).mpr fun _ => rfl

theorem map_lookup (f : R →+* S) (x : Label R R) :
    f (lookup R x) = lookup S ((push f x).map f) := by
  apply germ_ext
  intro q
  rw [germ_lookup]
  exact germ_eq_map f q (germ_lookup _ _)

theorem lookup_map (x : Label R α) (f : α → R) {s : Finset α} (hs : ∀ p, x p ∈ s) :
    lookup R (x.map f) = ∑ a ∈ s, cell x a * f a :=
  (lookup_eq ..).mpr fun p => (germ_mix x f p (hs p)).symm

theorem cell_lookup (x : Label R α) (a : α) [DecidableEq α] :
    cell x a = lookup R (x.map fun b => if b = a then 1 else 0) := by
  apply germ_ext
  intro p
  rw [germ_cell, germ_lookup, map_apply]
  by_cases h : x p = a <;> simp only [h, ite_true, ite_false, map_one, map_zero]

theorem mul_lookup_map (x : Label R α) (a : α) (f : α → R) :
    cell x a * lookup R (x.map f) = cell x a * f a := by
  classical
  apply germ_ext
  intro p
  rw [map_mul, map_mul, germ_cell, germ_lookup, map_apply]
  by_cases h : x p = a
  · rw [h]
  · rw [ite_eq_right h, zero_mul, zero_mul]

theorem lookup_map_eq (x : Label R α) (f : α → R) (b : R) :
    lookup R (x.map f) = b ↔ ∀ a, cell x a * f a = cell x a * b := by
  classical
  constructor
  · rintro rfl a
    exact (mul_lookup_map x a f).symm
  intro h
  apply (lookup_eq ..).mpr
  intro p
  rw [map_apply]
  simpa only [map_mul, germ_cell, ite_true, one_mul] using congrArg (germ p) (h (x p))

theorem push_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (push (α := α) f) :=
  fun _ _ h => cell_ext fun a => hf (by rw [← cell_push, ← cell_push, h])

@[simp] theorem pair_cell (x : Label R α) (y : Label R β) (a : α) (b : β) :
    cell (map₂ Prod.mk x y) (a,b) = cell x a * cell y b := by
  classical
  apply germ_ext
  intro p
  rw [map_mul, germ_cell, germ_cell, germ_cell]
  by_cases ha : x p = a <;> simp [ha]

theorem exists_cell_eq (e : α → R) {s : Finset α} (hs : ∑ a ∈ s, e a = 1)
    (he : ∀ a b, a ≠ b → e a * e b = 0) :
    ∃ x : Label R α, ∀ a, cell x a = e a := by
  classical
  have hsum (a : α) : ∑ b ∈ s, e a * e b = e a := by
    rw [← Finset.mul_sum, hs, mul_one]
  have hi (a : α) : IsIdempotentElem (e a) := by
    have off b (_ : b ∈ s) (h : b ≠ a) := he a b (Ne.symm h)
    by_cases ha : a ∈ s
    · exact (Finset.sum_eq_single_of_mem a ha off).symm.trans (hsum a)
    · rw [← hsum a, Finset.sum_eq_zero (fun b hb => off b hb (by rintro rfl; contradiction))]
      exact .zero
  have hex (p : PrimeSpectrum R) : ∃ a, p ∈ basicOpen (e a) := by
    by_contra! hh
    apply p.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hs]
    exact sum_mem (fun a _ => not_not.mp (hh a))
  choose x hx using hex
  have eqn (a) : {p | x p = a} = basicOpen (e a) := by
    ext p
    change x p = a ↔ e a ∉ p.asIdeal
    constructor
    · rintro rfl
      exact hx p
    · intro h
      by_contra hne
      have hz : e (x p) * e a ∈ p.asIdeal := (he _ _ hne).symm ▸ p.asIdeal.zero_mem
      exact hx p ((p.isPrime.mem_or_mem hz).resolve_right h)
  have hl : IsLocallyConstant x :=
    IsLocallyConstant.iff_isOpen_fiber.mpr fun a => by
      change IsOpen {p | x p = a}
      rw [eqn]
      exact (basicOpen (e a)).isOpen
  refine ⟨⟨x,hl⟩,fun a => basicOpen_injOn_isIdempotentElem (cell_idem ..) (hi a) ?_⟩
  ext p
  exact (mem_cell ⟨x,hl⟩ a p).trans (Set.ext_iff.mp (eqn a) p)

end Label

end OAI.NumberTheory.Langlands.BlochKato.TP
