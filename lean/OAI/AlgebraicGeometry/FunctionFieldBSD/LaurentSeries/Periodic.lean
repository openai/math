module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Lang

/-!
# Periodic completion

For a ring automorphism of a p-adic ring take the subring of elements
periodic modulo each p^n. If the automorphism has the Lang property,
this is the closure of the purely periodic elements, and agrees
to each precision with the elements periodic at that precision.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open OAI.NumberTheory.Transcendence Function Crystal

variable {A B : Type} [CommRing A] [CommRing B] (p : ℕ)

def periodic (f : A ≃+* A) : Subring A :=
  ⨅ n, (returnSubring (mpEquiv p n f)).comap (ModPower.mk p n)

lemma mem_periodic (f : A ≃+* A) (x : A) :
    x ∈ periodic p f ↔ ∀ n, Returns (mpEquiv p n f) (ModPower.mk p n x) :=
  Subring.mem_iInf

lemma mem_periodic' (f : A ≃+* A) (x : A) :
    x ∈ periodic p f ↔ ∀ n, ∃ d : ℕ, 0 < d ∧
      ModPower.mk p n (f^[d] x) = ModPower.mk p n x := by
  rw [mem_periodic]
  refine forall_congr' fun n => ?_
  have h : Semiconj (ModPower.mk p n) f (mpEquiv p n f) := fun _ => (mpEquiv_mk ..).symm
  exact exists_congr (fun d => by rw [h.iterate_right d])

lemma Returns.periodic_mem {f : A ≃+* A} {x : A} (h : Returns f x) :
    x ∈ periodic p f :=
  (mem_periodic ..).mpr fun _ => h.map _ (fun _ => (mpEquiv_mk ..).symm)

variable {p} {f : A ≃+* A}

lemma periodic_map {g : B ≃+* B}
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (i : F) (hi : Semiconj i f g) {x} (h : x ∈ periodic p f) :
    i x ∈ periodic p g := by
  rw [mem_periodic'] at h ⊢
  intro n
  obtain ⟨d,hd,e⟩ := h n
  exact ⟨d,hd, by rw [← hi.iterate_right d]; exact OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Digits.mk_apply p i e⟩

lemma periodic_image_returns {n : ℕ} (i : A →+* B) (hn : (p:B)^n = 0)
    {g : B → B} (hi : Semiconj i f g) {x} (h : x ∈ periodic p f) :
    Returns g (i x) := by
  obtain ⟨d,hd,e⟩ := (mem_periodic' ..).mp h n
  refine ⟨d,hd,?_⟩
  rw [← hi.iterate_right d]
  simpa only [ModPower.factor_mk] using congrArg (ModPower.factor p i hn) e

lemma periodic_div (hr : IsRegular (p:A)) {m : ℕ} {x}
    (h : (p:A)^m * x ∈ periodic p f) : x ∈ periodic p f := by
  rw [mem_periodic'] at h ⊢
  intro n
  obtain ⟨d,hd,e⟩ := h (m+n)
  have fix : f ((p:A)^m) = (p:A)^m := by simp
  rw [iterate_map_mul, iterate_fixed fix d, ModPower.mk_eq_mk,
    ← mul_sub, pow_add] at e
  obtain ⟨y,e⟩ := e
  rw [mul_assoc] at e
  exact ⟨d,hd, ModPower.mk_eq_mk .. |>.mpr ⟨y,(hr.pow m).1 e⟩⟩

lemma periodic_saturated (hr : IsRegular (p:A)) {n : ℕ} (x : periodic p f) :
    (p:A)^n ∣ x.val ↔ (p : periodic p f)^n ∣ x := by
  let i := (periodic p f).subtype
  constructor
  · rintro ⟨y,e⟩
    have h : y ∈ periodic p f := periodic_div (m := n) hr (by rw [← e]; exact x.property)
    refine ⟨⟨y,h⟩, Subtype.ext ?_⟩
    simpa using e
  · intro h
    simpa only [map_pow, map_natCast] using! map_dvd i h

lemma periodic_inj (hr : IsRegular (p:A)) (n : ℕ) :
    Injective (ModPower.map p n (periodic p f).subtype) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
  rw [ModPower.map_mk, ModPower.mk_eq_zero, ModPower.mk_eq_zero]
  exact (periodic_saturated hr _).mp

lemma periodic_complete (hr : IsRegular (p:A)) [IsAdicComplete (powerIdeal p A) A] :
    IsAdicComplete (powerIdeal p (periodic p f)) (periodic p f) := by
  let i := (periodic p f).subtype
  have : IsHausdorff (powerIdeal p (periodic p f)) (periodic p f) :=
    (ModPower.hausdorff_iff p).mpr fun _ _ h =>
      Subtype.ext (ModPower.ext p (fun n => OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Digits.mk_apply p i (h n)))
  have : IsPrecomplete (powerIdeal p (periodic p f)) (periodic p f) := by
    rw [ModPower.precomplete_iff]
    intro g hg
    obtain ⟨x,hx⟩ := ModPower.exists_limit (f := fun n => ModPower.map p n i (g n)) (by
      intro n m h
      rw [ModPower.down_map, hg])
    have h : x ∈ periodic p f := by
      rw [mem_periodic]
      intro n
      obtain ⟨y,hy⟩ := ModPower.mk_surjective p n (g n)
      rw [hx, ← hy, ModPower.map_mk]
      exact (mem_periodic ..).mp y.property n
    refine ⟨⟨x,h⟩, fun n => periodic_inj hr n ?_⟩
    rw [ModPower.map_mk]; exact hx n
  exact {}

/-- All levels periodic if every mod p point lifts to a periodic point. -/
lemma periodic_all {r : A →+* B} (hr : Reduction p r)
    (h : ∀ b, ∃ x ∈ periodic p f, r x = b) (x : A) :
    x ∈ periodic p f := by
  suffices d : Dense p (periodic p f).subtype by
    rw [mem_periodic]
    intro n
    obtain ⟨y,e⟩ := d x n
    rw [← e]; exact (mem_periodic ..).mp y.property n
  intro y n
  induction n generalizing y with
  | zero => exact ⟨0, (ModPower.subsingleton_zero ..).elim ..⟩
  | succ n ih =>
    obtain ⟨z,hz,e⟩ := h (r y)
    obtain ⟨a,ha⟩ := hr.eq_iff.mp e.symm
    obtain ⟨b,hb⟩ := ih a
    rw [ModPower.mk_eq_mk] at hb
    obtain ⟨c,hc⟩ := hb
    refine ⟨⟨z,hz⟩ + p * b, ?_⟩
    rw [ModPower.mk_eq_mk, pow_succ', map_add, map_mul, map_natCast]
    refine ⟨c, ?_⟩
    change z + _ - y = _
    rw [mul_assoc, ← hc, mul_sub, ← ha]
    abel

lemma lang_Gequiv (h : Lang f) : Lang (Gequiv f) := by
  intro d hd x
  classical
  have (i : ℤ) : ∃ a, a - f^[d] a = x.coeff i ∧ (a ≠ 0 → i ∈ x.coeff.support) := by
    by_cases hi : x.coeff i = 0
    · exact ⟨0, by rw [iterate_fixed (map_zero f) d, sub_self,hi], fun hn => (hn rfl).elim⟩
    obtain ⟨a,ha⟩ := h d hd (x.coeff i)
    exact ⟨a,ha,fun _ => Finsupp.mem_support_iff.mpr hi⟩
  choose a ha he using this
  let y := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset x.coeff.support a he)
  refine ⟨y, ?_⟩
  ext i
  have H : Semiconj (fun z => z.coeff i) (Gequiv f) f := fun _ => rfl
  change y.coeff i - ((Gequiv f)^[d] y).coeff i = _
  have e : ((Gequiv f)^[d] y).coeff i = f^[d] (y.coeff i) := H.iterate_right d y
  rw [e]
  exact ha i

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
