module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Events

/-!
# Translations of the space of forms
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set

open scoped commutatorElement


variable (p : Nat.Primes)

theorem mem_split (f : GalAbs ℚ) : f ∈ split p ↔ cycMod ℚ p.val f = 1 := Iff.rfl

theorem shifted_split {a : GalAbs ℚ} (ha : a ∈ split p) (f : GalAbs ℚ) :
    a * f ∈ split p ↔ f ∈ split p := by
  rw [mem_split, mem_split, map_mul, (mem_split p a).mp ha, one_mul]

theorem one_split : (1 : GalAbs ℚ) ∈ split p := (mem_split ..).mpr (map_one _)

/-- Commutator shifts are invisible in additive quotients.
Used for orienting the form. -/
@[expose] def Ghost (a : GalAbs ℚ) : Prop :=
  ∀ d : GalAbs ℚ → ZMod p.val, (∀ f ∈ split p, ∀ g ∈ split p, d (f*g) = d f + d g) →
    d a = 0

theorem ghost_one : Ghost p 1 := by
  intro d h
  simpa using h _ (one_split p) _ (one_split p)

theorem ghost_comm {f g : GalAbs ℚ} (hf : f ∈ split p) (hg : g ∈ split p) :
    Ghost p ⁅f,g⁆ := by
  have hfg : ⁅f,g⁆ ∈ split p := by
    rw [mem_split, commutatorElement_def]
    simp
  intro d h
  have e := h _ hfg _ ((shifted_split p hg _).mpr hf)
  rw [show ⁅f,g⁆ * (g*f) = f*g by simp [commutatorElement_def, mul_assoc],
      h _ hf _ hg, h _ hg _ hf] at e
  linear_combination -e

section
variable {p} {A : AV ℚ} {P : Biext A.toGS A.toGS} (t : A.LiftProfile P p.val)

/-- Preserving the lower-level data. -/
@[expose] def Stable (A : AV ℚ) (p : Nat.Primes) (a : GalAbs ℚ) : Prop :=
  a ∈ split p ∧ Ghost p a ∧ A.AgreeParts p.val a 1

namespace Stable

theorem one : Stable A p 1 := ⟨one_split p, ghost_one p, A.agreeParts_refl _ _⟩

variable {a : GalAbs ℚ}

theorem split_iff (ha : Stable A p a) (f) : a*f ∈ split p ↔ f ∈ split p :=
  shifted_split p ha.1 f

theorem agrees (ha : Stable A p a) (f) : A.AgreeParts p.val (a*f) f := by
  simpa using ha.2.2.mul_right f

theorem mul (ha : Stable A p a) {b} (hb : Stable A p b) : Stable A p (a*b) := by
  refine ⟨(ha.split_iff _).mpr hb.1, fun d h => ?_, (ha.agrees b).trans hb.2.2⟩
  rw [h _ ha.1 _ hb.1, ha.2.1 _ h, hb.2.1 _ h, add_zero]

theorem rel (ha : Stable A p a) (x) : x ∈ A.relators p.val a := by
  obtain ⟨x,rfl⟩ := Modn.mk_surjective p.val x
  obtain ⟨z,hz⟩ := A.exists_part p.val x
  exact (A.mk_mem_relators ..).mpr ⟨z, hz, (ha.2.2 x z hz).trans (one_smul _ _)⟩

end Stable

structure Shifts (b : A.ShortMW p.val → A.ShortMW p.val → ZMod p.val)
    (a : GalAbs ℚ) : Prop where
  stable : Stable A p a
  form : t.c a = b

namespace Shifts

theorem zero : Shifts t 0 1 := by
  have s : Stable A p 1 := Stable.one
  refine ⟨s, ?_⟩
  funext x y
  simpa using (t.slide s.1 s.1 s.2.2 (s.rel x) (s.rel y)).1

variable {t} {b b' : A.ShortMW p.val → A.ShortMW p.val → ZMod p.val}
  {a a' : GalAbs ℚ}

theorem eqn (h : Shifts t b a) (f) (hf : f ∈ split p) (x) (hx : x ∈ A.relators p.val f)
    (y) (hy : y ∈ A.relators p.val f) :
    t.c (a*f) x y = t.c f x y + b x y := by
  rw [(t.slide hf h.stable.1 h.stable.2.2 hx hy).1, h.form]

theorem add (h : Shifts t b a) (h' : Shifts t b' a') : Shifts t (b+b') (a*a') := by
  refine ⟨h.stable.mul h'.stable, ?_⟩
  funext x y
  rw [h.eqn a' h'.stable.1 x (h'.stable.rel x) y (h'.stable.rel y), h'.form]
  exact add_comm ..

theorem pow (h : Shifts t b a) (n : ℕ) : Shifts t (n • b) (a^n) := by
  induction n with
  | zero => simpa using zero t
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.add h

theorem profile_eq (h : Shifts t b a) (f : GalAbs ℚ) (hf : f ∈ split p)
    {K : Submodule (ZMod p.val) (A.ShortMW p.val)} (hk : A.relators p.val f = K)
    {c : symmetricForms p K} (hc : ∀ x y : K, b x y = c.val x y) :
    profile t K (a*f) = profile t K f + c := by
  subst K
  refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  change _ = (profile t _ f).val x y + c.val x y
  rw [profile_val _ _ _ (h.stable.agrees f).relators_eq, h.eqn f hf x x.property y y.property,
      hc, profile_val _ _ _ rfl]

end Shifts

/-- Attainable shifts. -/
@[expose] def available : Submodule (ZMod p.val) (A.ShortMW p.val → A.ShortMW p.val → ZMod p.val) where
  carrier := {b | ∃ a, Shifts t b a}
  zero_mem' := ⟨_, Shifts.zero t⟩
  add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,h'⟩; exact ⟨_, h.add h'⟩
  smul_mem' := by
    rintro k b ⟨a,h⟩
    change ∃ g, Shifts t (k • b) g
    have e : k.val • b = k • b := by rw [← Nat.cast_smul_eq_nsmul (ZMod p.val), ZMod.natCast_zmod_val]
    exact e ▸ (⟨_,h.pow k.val⟩ : ∃ g, Shifts t (k.val • b) g)

theorem available_subgroup {b} (hb : b ∈ available t) (U : Subgroup (GalAbs ℚ)) [U.Normal]
    (hi : (U.index : ZMod p.val) ≠ 0) :
    ∃ g ∈ U, Shifts t b g := by
  obtain ⟨a,h⟩ := (available t).smul_mem (U.index : ZMod p.val)⁻¹ hb
  have e := h.pow U.index
  rw [←Nat.cast_smul_eq_nsmul (ZMod p.val), smul_inv_smul₀ hi] at e
  exact ⟨_, U.pow_index_mem _, e⟩

theorem available_comm (a b : (A.ρₙ p.val).ker) (ha : a.val ∈ split p)
    (hb : b.val ∈ split p) :
    (fun x y => P.eP p.val (A.translation p.val a x) (A.translation p.val b y) +
      P.eP p.val (A.translation p.val a y) (A.translation p.val b x)) ∈ available t := by
  obtain ⟨k,h⟩ := t.comm a b ha hb
  refine ⟨⁅a.val,b.val⁆, ⟨?_, ghost_comm p ha hb, k⟩, ?_⟩
  · rw [mem_split, commutatorElement_def]
    simp
  funext x y
  exact h x y

end

section Translations

variable {F : Type} [Field F] [CharZero F] (A : AV F)

/-- Image of the translation part. -/
@[expose] def translations : Submodule (ZMod p.val)
    (A.ShortMW p.val →ₗ[ZMod p.val] A.Short p.val) where
  carrier := Set.range (A.translation p.val)
  zero_mem' := ⟨_, A.translation_one p.val⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_, A.translation_mul p.val a b⟩
  smul_mem' := by
    rintro k _ ⟨a,rfl⟩
    exact ⟨a ^ k.val, by rw [A.translation_pow, ←Nat.cast_smul_eq_nsmul (ZMod p.val),
      ZMod.natCast_zmod_val]⟩

theorem translations_stable (σ : GalAbs F) (u) (hu : u ∈ translations p A) :
    (A.ρₙ p.val σ).toLinearMap.comp u ∈ translations p A := by
  obtain ⟨a,rfl⟩ := hu
  let b : (A.ρₙ p.val).ker := ⟨σ * a.val * σ⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp a.property,
      mul_one, mul_inv_cancel]⟩
  exact ⟨b, LinearMap.ext (A.translation_conj p.val σ a b rfl)⟩

theorem translations_separate (σ : GalAbs F) (c : ZMod p.val)
    (hσ : ∀ v, A.ρₙ p.val σ v = c • v) (hc : c ≠ 1) (x : A.ShortMW p.val)
    (hx : ∀ u ∈ translations p A, u x = 0) : x = 0 :=
  A.translation_joint p.val σ c hσ hc x fun k => hx _ ⟨k,rfl⟩

theorem short_nontrivial (h : 0 < A.dim) : Nontrivial (A.Short p.val) := by
  apply Module.nontrivial_of_finrank_pos (R := ZMod p.val)
  rw [GS.finrank_short]
  positivity

end Translations

variable {p} {A : AV ℚ} {P : Biext A.toGS A.toGS} (t : A.LiftProfile P p.val)
theorem ker_split (hd : Nontrivial (A.Short p.val)) (h : LinearMap.Nondegenerate (P.eP p.val))
    (a : (A.ρₙ p.val).ker) :
    a.val ∈ split p := by
  obtain ⟨v,hv⟩ := exists_ne (0 : A.Short p.val)
  obtain ⟨w,hw⟩ : ∃ w, P.eP p.val v w ≠ 0 := by
    by_contra! z
    exact hv (h.1 v z)
  rw [mem_split]
  ext
  apply mul_right_cancel₀ hw
  rw [← P.eP_galois, MonoidHom.mem_ker.mp a.property]
  simp

theorem two_ne (hp : Odd p.val) : (2 : ZMod p.val) ≠ 0 := by
  have hv : 2 < p.val := by have := p.property.two_le; obtain ⟨k,h⟩ := hp; omega
  replace hv := Nat.not_dvd_of_pos_of_lt (by decide) hv
  simpa using (CharP.cast_eq_zero_iff (ZMod p.val) p.val 2).not.mpr hv

/-- A symmetric form expressible as a sum of composites with the
Weil pairing is attainable. -/
theorem available_of_sum (hp : Odd p.val)
    (h : LinearMap.Nondegenerate (P.eP p.val))
    (b : symmetricForms p (A.ShortMW p.val)) (n : ℕ)
    (u v : Fin n → translations p A)
    (e : ∀ x y, b.val x y = ∑ i, P.eP p.val ((u i).val x) ((v i).val y)) :
    (fun x y => b.val x y) ∈ available t := by
  let F (i : Fin n) (x y) := P.eP p.val ((u i).val x) ((v i).val y) +
    P.eP p.val ((u i).val y) ((v i).val x)
  have hs : ∑ i, F i ∈ available t := by
    refine Submodule.sum_mem _ (fun i _ => ?_)
    cases subsingleton_or_nontrivial (A.Short p.val)
    · have z (w : A.Short p.val) : w = 0 := Subsingleton.elim ..
      have : F i = 0 := by
        funext x y
        unfold F
        rw [z ((u i).val x), z ((u i).val y)]
        simp
      rw [this]; exact Submodule.zero_mem _
    have hk := ker_split inferInstance h
    obtain ⟨a,ha⟩ := (u i).property
    obtain ⟨c,hc⟩ := (v i).property
    simpa only [ha, hc] using available_comm t a c (hk a) (hk c)
  have he : (fun x y => b.val x y) = (2 : ZMod p.val)⁻¹ • ∑ i, F i := by
    funext x y
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, F]
    rw [Finset.sum_add_distrib, ← e, ← e, b.property y x, ←two_mul, inv_mul_cancel_left₀ (two_ne hp)]
  rw [he]
  exact (available t).smul_mem _ hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
