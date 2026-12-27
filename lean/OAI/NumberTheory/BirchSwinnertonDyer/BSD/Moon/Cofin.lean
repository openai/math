module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import Mathlib.RingTheory.Artinian.Module

/-!
# Cofinite primary groups

For primary groups, equivalent: finite socle / embedding in finitely many copies of
`ℚ_p/ℤ_p` / Artinian.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon

open Modular.Auto Common

/-- Primary with finite socle. -/
structure Cofin (p : Nat.Primes) (A : Type) [AddCommGroup A] : Prop where
  primary : primary p A
  finite : Finite (ntors A p)

variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

section

private def annih (S : Submodule ℤ (PMod p)) : Ideal ℤ_[p] where
  carrier := {z | ∀ x ∈ S, z • x = 0}
  zero_mem' _ _ := zero_smul ..
  add_mem' h k x hx := by rw [add_smul, h x hx, k x hx, add_zero]
  smul_mem' z _ h x hx := by rw [smul_eq_mul, mul_smul, h x hx, smul_zero]

instance pmod_artinian (p : Nat.Primes) : IsArtinian ℤ (PMod p) := by
  let t := fun S : Submodule ℤ (PMod p) => OrderDual.toDual (annih S)
  suffices h : StrictMono t from h.wellFoundedLT
  intro S T lt
  change annih T < annih S
  refine lt_of_le_not_ge (fun z hz x hx => hz x (lt.le hx)) ?_
  intro he
  apply lt.not_ge
  intro x hx
  by_contra hs
  have ht := (primary_pmod x).map S.mkQ
  obtain ⟨f,hf⟩ := PMod.detect ht (fun e => hs ((Submodule.Quotient.mk_eq_zero S).mp e))
  obtain ⟨z,hz⟩ := PMod.end_scalar (f.comp S.mkQ.toAddMonoidHom)
  change ∀ y, f (S.mkQ y) = z • y at hz
  apply hf
  rw [hz]
  refine he (show z ∈ annih S from fun y hy => ?_) x hx
  rw [← hz, show S.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hy, map_zero]

end

/-- To test injectivity on a primary group it suffices to test on the socle. -/
theorem primary.inj_test (h : primary p A) (f : A →+ B)
    (test : ∀ x, f x = 0 → p.val • x = 0 → x = 0) : Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨n,hx⟩ := h x
  induction n generalizing x with
  | zero => exact killed_zero_iff.mp hx
  | succ n ih =>
    apply test x e
    apply ih _ (by rw [map_nsmul, e, smul_zero])
    rw [killed_iff, ← mul_smul, ← pow_succ]
    exact hx.eq

theorem primary.embed_of_socle (h : primary p A) (ha : IsArtinian ℤ (ntors A p)) :
    ∃ (I : Type) (_ : Finite I) (f : A →+ I → PMod p), Injective f := by
  let restr := fun g : A →+ PMod p => (g.domRestrict (ntors A p)).toIntLinearMap.ker
  obtain ⟨s,hs⟩ := Finset.exists_inf_le restr
  refine ⟨↥s, inferInstance, AddMonoidHom.pi (fun i => i.val), h.inj_test _ ?_⟩
  intro x hx hz
  let x' : ntors A p := ⟨x, ntors.mem_iff.mpr hz⟩
  have e : x' ∈ s.inf restr := Submodule.mem_finsetInf.mpr
    (fun g hg => show g x = 0 from congrFun hx ⟨g,hg⟩)
  by_contra hne
  obtain ⟨g,hg⟩ := PMod.detect (h x) hne
  exact hg (hs g e)

theorem primary.finite_of_killed (h : primary p A) (ha : IsArtinian ℤ A)
    (n : ℕ) (k : ∀ x : A, Killed p n x) : Finite A := by
  obtain ⟨I, _, f, hf⟩ := h.embed_of_socle
    (isArtinian_of_injective (ntors A p).subtype.toIntLinearMap Subtype.val_injective)
  let F := fun x (i : I) => (⟨f x i, (PMod.killed_iff_range n _).mp
    (congrFun ((k x).map f).eq i)⟩ : Set.range (PMod.ι p n))
  exact Finite.of_injective F (fun x y e => hf (funext fun i => congrArg Subtype.val (congrFun e i)))

namespace Cofin

theorem of_artinian (h : BSD.Moon.primary p A) (ha : IsArtinian ℤ A) : Cofin p A :=
  ⟨h, (h.of_injective (f := (ntors A p).subtype) Subtype.val_injective).finite_of_killed
    (isArtinian_of_injective (ntors A p).subtype.toIntLinearMap Subtype.val_injective)
    1 (fun x => by rw [killed_iff, pow_one]; exact ntors.smul x)⟩

theorem embed (h : Cofin p A) :
    ∃ (I : Type) (_ : Finite I) (f : A →+ I → PMod p), Injective f :=
  have := h.finite
  h.primary.embed_of_socle isArtinian_of_finite

theorem artinian (h : Cofin p A) : IsArtinian ℤ A := by
  obtain ⟨I, _, f, hf⟩ := h.embed
  exact isArtinian_of_injective f.toIntLinearMap hf

theorem of_finite (h : Moon.primary p A) [Finite A] : Cofin p A := ⟨h, inferInstance⟩

theorem of_subsingleton [Subsingleton A] : Cofin p A :=
  of_finite (fun _ => ⟨0, killed_zero_iff.mpr (Subsingleton.elim _ _)⟩)

variable {F G : Type*} [FunLike F A B] [AddMonoidHomClass F A B] {f : F}

theorem of_injective (h : Cofin p B) (hf : Injective f) : Cofin p A :=
  have := h.artinian
  of_artinian (h.primary.of_injective hf)
    (isArtinian_of_injective (f : A →+ B).toIntLinearMap hf)

theorem of_surjective (h : Cofin p A) (hf : Surjective f) : Cofin p B :=
  have := h.artinian
  of_artinian (h.primary.of_surjective hf)
    (isArtinian_of_surjective A (f : A →+ B).toIntLinearMap hf)

theorem of_exact [FunLike G B C] [AddMonoidHomClass G B C] {g : G}
    (h : Exact f g) (ha : Cofin p A) (hc : Cofin p C) : Cofin p B :=
  have := ha.artinian
  have := hc.artinian
  of_artinian (Moon.primary.of_exact h ha.primary hc.primary)
    (isArtinian_of_range_eq_ker (f : A →+ B).toIntLinearMap (g : B →+ C).toIntLinearMap
      (Submodule.ext fun y => (h y).symm))

theorem subgroup (h : Cofin p A) (S : AddSubgroup A) : Cofin p S :=
  h.of_injective (f := S.subtype) Subtype.val_injective

theorem finite_of_killed (h : Cofin p A) (n : ℕ) (k : ∀ x : A, Killed p n x) : Finite A :=
  h.primary.finite_of_killed h.artinian n k

theorem finite_pow (h : Cofin p A) (n : ℕ) : Finite (ntors A (p.val ^ n)) :=
  (h.subgroup _).finite_of_killed n (fun x => ntors.smul x)

theorem divisible_image (h : Cofin p A) :
    ∃ n : ℕ, Divisible (nsmulAddMonoidHom (α := A) (p.val ^ n)).range := by
  have := h.artinian
  obtain ⟨n,hn⟩ := IsArtinian.range_smul_pow_stabilizes A (p.val : ℤ)
  refine ⟨n, (h.subgroup _).primary.divisible ?_⟩
  rintro ⟨x,y,hy⟩
  let f := fun m : ℕ => (p.val : ℤ)^m • (LinearMap.id : A →ₗ[ℤ] A)
  have fe (m) (y) : f m y = p.val ^ m • y := by
    change (p.val : ℤ)^m • y = _
    rw [← Nat.cast_pow, natCast_zsmul]
  obtain ⟨z,hz⟩ : x ∈ (f (n+1)).range := by
    rw [← show (f n).range = (f (n+1)).range from hn _ n.le_succ]
    exact ⟨y,(fe n y).trans hy⟩
  refine ⟨⟨_,z,rfl⟩,Subtype.ext ?_⟩
  rw [fe, pow_succ', mul_smul] at hz
  exact hz

end Cofin

@[simp] theorem cofin_pmod : Cofin p (PMod p) := Cofin.of_artinian primary_pmod (pmod_artinian p)

namespace Cofin

theorem scaled_retract (h : Cofin p A) (i : A →+ B) (hi : Injective i) :
    ∃ (n : ℕ) (r : B →+ A), ∀ x, r (i x) = p.val ^ n • x := by
  obtain ⟨n,hd⟩ := h.divisible_image
  let f := nsmulAddMonoidHom (α := A) (p.val ^ n)
  obtain ⟨g,hg⟩ := extend_divisible hd i hi f.rangeRestrict
  exact ⟨n, f.range.subtype.comp g, fun x => congrArg Subtype.val (hg x)⟩

theorem scaled_section (f : A →+ B) (hf : Surjective f) (h : Cofin p f.ker) :
    ∃ (n : ℕ) (s : B →+ A), ∀ y, f (s y) = p.val ^ n • y := by
  obtain ⟨n,r,hr⟩ := h.scaled_retract _ (f.ker.subtype_injective)
  let g := nsmulAddMonoidHom (p.val ^ n) - f.ker.subtype.comp r
  have hg : f.ker ≤ g.ker := by
    intro x hx
    exact sub_eq_zero.mpr (congrArg Subtype.val (hr ⟨x,hx⟩)).symm
  choose t ht using hf
  refine ⟨n, f.liftOfRightInverse t ht ⟨g,hg⟩, ?_⟩
  intro y
  change f (p.val ^ n • t y - (r (t y) : A)) = _
  rw [map_sub, map_nsmul, ht, show f _ = 0 from (r (t y)).property, sub_zero]

theorem pi {I : Type} [Finite I] {A : I → Type} [∀ i, AddCommGroup (A i)]
    (h : ∀ i, Cofin p (A i)) : Cofin p (∀ i, A i) := by
  have : ∀ i, IsArtinian ℤ (A i) := fun i => (h i).artinian
  refine of_artinian (fun x => ?_) inferInstance
  choose n hn using fun i => (h i).primary (x i)
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  exact ⟨m,funext fun i => ((hn i).mono (hm (Set.mem_range_self i))).eq⟩

theorem prod (h : Cofin p A) (k : Cofin p B) : Cofin p (A × B) := by
  apply of_exact (f := AddMonoidHom.inl A B) (g := AddMonoidHom.snd A B) _ h k
  rintro ⟨a,b⟩
  change b = 0 ↔ ∃ x, (x,(0:B)) = (a,b)
  simp [eq_comm]

end Cofin

theorem pmod_inj_test (i : PMod p →+ A) (h : i (PMod.gen 1) ≠ 0) : Injective i := by
  have hz : p.val • PMod.gen (p := p) 1 = 0 := by simpa using PMod.pow_gen (p := p) 1
  have he : addOrderOf (i (PMod.gen 1)) = p.val :=
    addOrderOf_eq_prime (by rw [← map_nsmul, hz, map_zero]) h
  obtain ⟨r,hr⟩ := PMod.read_exact (n := 1) (p := p) (show addOrderOf (i (PMod.gen 1)) = _ by simpa)
  apply primary_pmod.inj_test
  intro x hx hz
  obtain ⟨k,rfl⟩ := Killed.multiple (n := 1) (show Killed p 1 x by simpa [Killed])
  rw [← hr, ← map_nsmul, ← map_nsmul, hx, map_zero]

theorem primary.pmod_of_nontrivial_divisible (h : primary p A) [Nontrivial A]
    (hd : Divisible A) : ∃ i : PMod p →+ A, Injective i := by
  obtain ⟨x,hx,hne⟩ : ∃ x : A, p.val • x = 0 ∧ x ≠ 0 := by
    by_contra! hn
    obtain ⟨x,hx⟩ := exists_ne (0 : A)
    exact hx (h.inj_test (0 : A →+ A) (fun y _ => hn y) rfl)
  obtain ⟨i,hi⟩ := PMod.send_gen (p := p) hd x 1 (by simpa)
  exact ⟨i,pmod_inj_test i (hi ▸ hne)⟩

theorem Cofin.decompose (h : Cofin p A) [Infinite A] :
    ∃ (i : PMod p →+ A) (r : A →+ PMod p), LeftInverse r i := by
  obtain ⟨n,d⟩ := h.divisible_image
  let S := (nsmulAddMonoidHom (α := A) (p.val ^ n)).range
  have : Nontrivial S := by
    by_contra! hs
    have := h.finite_of_killed n (fun x => congrArg Subtype.val
      (Subsingleton.elim (⟨_,x,rfl⟩ : S) 0))
    exact not_finite A
  obtain ⟨i,hi⟩ := (h.subgroup S).primary.pmod_of_nontrivial_divisible d
  refine ⟨S.subtype.comp i, ?_⟩
  exact PMod.extend (S.subtype.comp i) (S.subtype_injective.comp hi) (AddMonoidHom.id _)

namespace Cofin

/-- Peel off copies of the unit, decreasing size of the socle. -/
theorem div_induction
    (P : (M : Type) → [AddCommGroup M] → Prop)
    (zero : ∀ (M : Type) [AddCommGroup M] [Subsingleton M], P M)
    (step : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N]
      (f : M →+ N) (g : N →+ PMod p),
      Injective f → Exact f g → Surjective g →
      Cofin p M → Divisible M → P M → P N)
    (h : Cofin p A) (d : Divisible A) : P A := by
  induction e : Nat.card (ntors A p) using Nat.strong_induction_on generalizing A with
  | h m ih =>
    cases subsingleton_or_nontrivial A
    · exact zero A
    obtain ⟨i,hi⟩ := h.primary.pmod_of_nontrivial_divisible d
    obtain ⟨g,hg⟩ : ∃ g : A →+ PMod p, LeftInverse g i :=
      PMod.extend i hi (AddMonoidHom.id _)
    have c := h.subgroup g.ker
    have div : Divisible g.ker := by
      intro n hn x
      obtain ⟨y,hy⟩ := d n hn x
      refine ⟨⟨y - i (g y), show g _ = 0 by rw [map_sub, hg, sub_self]⟩,Subtype.ext ?_⟩
      change n • (y - _) = _
      change n • y = _ at hy
      rw [smul_sub, hy, ← map_nsmul, ← map_nsmul, hy, show g _ = 0 from x.property, map_zero, sub_zero]
    refine step g.ker.subtype g Subtype.val_injective ?_ (fun y => ⟨i y,hg y⟩)
      c div (ih _ ?_ c div rfl)
    · exact fun x => ⟨fun e => ⟨⟨x,e⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
    · have := h.finite
      have := c.finite
      let := Fintype.ofFinite (ntors A p)
      let := Fintype.ofFinite (ntors g.ker p)
      let a : ntors A p := ⟨i (PMod.gen 1),ntors.mem_iff.mpr (by
        have : p.val • (PMod.gen 1 : PMod p) = 0 := by simpa using PMod.pow_gen (p := p) 1
        rw [← map_nsmul, this, map_zero])⟩
      rw [← e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_injective_of_notMem (ntors.map _ g.ker.subtype)
        (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : ntors A p => x.val) e)))
        (b := a) ?_
      rintro ⟨x,hx⟩
      have he : (x.val : A) = i (PMod.gen 1) := congrArg Subtype.val hx
      have h0 : g x.val = 0 := x.val.prop
      rw [he,hg] at h0
      have := PMod.addOrderOf_gen p 1
      rw [h0, addOrderOf_zero, pow_one] at this
      exact p.prop.ne_one this.symm

/-- Two-term resolution by divisible cofinite groups. -/
theorem resolve {P : Prop} (h : Cofin p A)
    (finish : ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N]
      (f : A →+ M) (g : M →+ N),
      Injective f → Exact f g → Surjective g →
      Cofin p M → Divisible M → Cofin p N → Divisible N → P) :
    P := by
  obtain ⟨I, _, f, hf⟩ := h.embed
  have c : Cofin p (I → PMod p) := pi (fun _ => cofin_pmod)
  have d : Divisible (I → PMod p) := by
    intro n hn x
    choose y hy using fun i => divisible_pmod n hn (x i)
    exact ⟨y,funext hy⟩
  have s := QuotientAddGroup.mk'_surjective f.range
  exact finish _ _ f _ hf (fun x => QuotientAddGroup.eq_zero_iff x)
    s c d (c.of_surjective s) (d.of_surjective s)

private theorem divide_split (f : A →+ B) (g : B →+ C) (d : Divisible A)
    (hf : Injective f) (e : Exact f g) (hg : Surjective g) : Nonempty (B ≃+ C × A) := by
  obtain ⟨r,hr⟩ := extend_divisible d f hf (AddMonoidHom.id _)
  obtain ⟨j,_⟩ := Function.Exact.splitInjectiveEquiv
    (f := f.toIntLinearMap) (g := g.toIntLinearMap) e hg
    ⟨r.toIntLinearMap, DFunLike.ext _ _ hr⟩
  exact ⟨j.toAddEquiv.trans AddEquiv.prodComm⟩

theorem divisible_split (h : Cofin p A) (d : Divisible A) :
    ∃ (I : Type) (_ : Finite I), Nonempty (A ≃+ (I → PMod p)) := by
  refine div_induction (fun M [_] => ∃ (I : Type) (_ : Finite I),
    Nonempty (M ≃+ (I → PMod p))) ?_ ?_ h d
  · intro M _ _
    exact ⟨Empty, inferInstance, ⟨AddEquiv.ofBijective (0 : M →+ (Empty → PMod p))
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩⟩
  · rintro M N _ _ f g hf e hg _ d ⟨I,_,⟨j⟩⟩
    obtain ⟨b⟩ := divide_split f g d hf e hg
    exact ⟨Option I, inferInstance, ⟨(b.trans ((AddEquiv.refl _).prodCongr j)).trans
      (LinearEquiv.piOptionEquivProd ℤ (M := fun _ => PMod p)).symm.toAddEquiv⟩⟩

/-- Finite group plus copies of `ℚ_p/ℤ_p`. -/
theorem split (h : Cofin p A) :
    ∃ (I : Type) (_ : Finite I) (F : Type) (_ : AddCommGroup F) (_ : Finite F),
      Nonempty (A ≃+ F × (I → PMod p)) := by
  obtain ⟨n,d⟩ := h.divisible_image
  let S := (nsmulAddMonoidHom (α := A) (p.val ^ n)).range
  obtain ⟨I,_,⟨i⟩⟩ := (h.subgroup S).divisible_split d
  let g := QuotientAddGroup.mk' S
  have hg : Surjective g := QuotientAddGroup.mk'_surjective _
  obtain ⟨j⟩ := divide_split S.subtype g d Subtype.val_injective
    (fun x => (QuotientAddGroup.eq_zero_iff x).trans
      ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩)
    hg
  refine ⟨I,inferInstance,_,_,?_,⟨j.trans ((AddEquiv.refl _).prodCongr i)⟩⟩
  refine (h.of_surjective hg).finite_of_killed n ?_
  intro x
  obtain ⟨x,rfl⟩ := hg x
  rw [killed_iff, ← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩

end Cofin
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
