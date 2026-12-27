module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite

/-!
# Anchored local equations: setup and localization counts

Use a list of places indexed by `Option I`. Give a cocycle and for
each index a witness to triviality there; require the witness for
the marked place (`none`) to be literally zero.

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

namespace GW
open _root_.CategoryTheory CategoryTheory Function

variable {R : Type} [CommRing R]
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (M : CRep R (GalS K S)) (r : Ref K)
  {I J : Type} (a : I → SPlace K S) (b : J → SPlace K S)

@[expose] section

abbrev L (i : ℤ) := ∀ j, (M.loc r (a j)).H i

def proj (i : ℤ) : M.localH r i →ₗ[R] L M r a i :=
  LinearMap.pi (fun j => (M.localProj r (a j) i).hom)

abbrev loc : M.H 1 →ₗ[R] L M r a 1 := (proj M r a 1).comp (M.locH r 1).hom

abbrev null := (loc M r a).ker

lemma loc_apply (x j) : loc M r a x j = M.locAtH r (a j) 1 x :=
  M.localHEquiv_locH r 1 x (a j)

abbrev rest (v : SPlace K S) : M.Z1 →ₗ[R] (M.loc r v).Z1 :=
  M.restZ1 (GalS.loc S r v)

abbrev d (v : SPlace K S) : M →ₗ[R] (M.loc r v).Z1 :=
  (M.loc r v).coboundary

lemma rest_d (v : SPlace K S) (x) :
    rest M r v (M.coboundary x) = d M r v x := rfl

def tie (a : Option I → SPlace K S) : Submodule R (M.Z1 × (I → M)) where
  carrier := {x | rest M r (a none) x.1 = 0 ∧
    ∀ j, rest M r (a (some j)) x.1 = d M r (a (some j)) (x.2 j)}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨h, k⟩ ⟨u, v⟩; simp [h, k, u, v]
  smul_mem' := by rintro z x ⟨h, k⟩; simp [h, k]

end

lemma finite_L [DiscreteTopology M] [Finite M] [Finite I] (i : ℤ) :
    Finite (L M r a i) :=
  have := fun j => finite_H_place (a j).val (M.loc r (a j)) i
  by unfold L; infer_instance

section

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module R A] [Module R B] [Module R C] [Module R D]

lemma card_map (f : A →ₗ[R] B) : Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [mul_comm, ← Nat.card_congr f.quotKerEquivRange.toEquiv]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker.toAddSubgroup

private lemma card_surj (f : A →ₗ[R] B) (h : Surjective f) :
    Nat.card A = Nat.card f.ker * Nat.card B := by
  rw [mul_comm, ← Nat.card_congr (f.quotKerEquivOfSurjective h).toEquiv]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker.toAddSubgroup

private lemma card_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : Injective f) (e : Exact f g) : Nat.card g.ker = Nat.card A := by
  rw [e.linearMap_ker_eq]
  exact Nat.card_congr (LinearEquiv.ofInjective f h).toEquiv.symm

private lemma card_four (f : A →ₗ[R] B) (g : B →ₗ[R] C) (l : C →ₗ[R] D)
    (h : Injective f) (e : Exact f g) (e' : Exact g l) (s : Surjective l) :
    Nat.card C * Nat.card A = Nat.card B * Nat.card D := by
  rw [card_surj l s, card_map g, card_exact f g h e, e'.linearMap_ker_eq]
  ac_rfl

private lemma card_cut (f : A →ₗ[R] B) (g : B →ₗ[R] C) (e : Exact f g) (p : B →ₗ[R] D) :
    Nat.card (p.comp f).ker =
      Nat.card f.ker * Nat.card (g.comp p.ker.subtype).ker := by
  let Q := (g.comp p.ker.subtype).ker
  let j : f.ker →ₗ[R] (p.comp f).ker := Submodule.inclusion (by
    intro x hx
    change f x = 0 at hx
    change p (f x) = 0
    rw [hx, map_zero])
  let i : (p.comp f).ker →ₗ[R] Q :=
    ((f.comp (p.comp f).ker.subtype).codRestrict p.ker (fun x => x.2)).codRestrict Q
      (fun x => (e (f x)).mpr ⟨_, rfl⟩)
  have ex : Exact j i := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨_, congrArg (fun y => y.val.val) hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (Subtype.ext y.2)
  have sur : Surjective i := by
    rintro ⟨⟨y, hy⟩, h⟩
    obtain ⟨x, rfl⟩ := (e y).mp h
    exact ⟨⟨x, hy⟩, rfl⟩
  rw [card_surj i sur, card_exact j i (Submodule.inclusion_injective _) ex]

end

abbrev bound :=
  (M.toCompact r 1).hom.comp (proj M r b 1).ker.subtype

lemma card_localization :
    Nat.card (M.Hc r 1) * Nat.card (M.H 0) * Nat.card (proj M r b 1).ker =
      Nat.card (M.localH r 0) * Nat.card (null M r b) * Nat.card (bound M r b).range := by
  rw [card_map (M.fromCompact r 1).hom, card_map (M.toCompact r 0).hom,
      card_map (bound M r b),
      card_exact _ _ (M.injective_locH_zero r) (M.loc_exact₃ r 0).ex]
  have h : Nat.card (null M r b) =
      Nat.card (M.locH r 1).hom.ker * Nat.card (bound M r b).ker :=
    card_cut _ _ (M.loc_exact₃ r 1).ex _
  rw [h, (M.loc_exact₂ r 1).ex.linearMap_ker_eq]
  erw [(M.loc_exact₁ r 0).ex.linearMap_ker_eq]
  ac_rfl

section
variable (h : Bijective (Sum.elim a b))

private def sides (i : ℤ) : M.localH r i ≃ L M r a i × L M r b i :=
  ((M.localHEquiv r i).toEquiv.trans (Equiv.piCongrLeft _
    (Equiv.ofBijective _ h)).symm).trans (Equiv.sumPiEquivProdPi _)

include h

lemma card_localH (i : ℤ) : Nat.card (M.localH r i) = Nat.card (L M r a i) * Nat.card (L M r b i) :=
  (Nat.card_congr (sides M r a b h i)).trans (Nat.card_prod ..)

lemma card_ker_proj (i : ℤ) : Nat.card (proj M r b i).ker = Nat.card (L M r a i) := by
  let e := sides M r a b h i
  refine Nat.card_congr (Equiv.ofBijective (fun x => (e x.val).1) ?_)
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ eq
    change (e x).2 = 0 at hx
    change (e y).2 = 0 at hy
    exact Subtype.ext (e.injective (Prod.ext eq (hx.trans hy.symm)))
  · intro y
    obtain ⟨x, hx⟩ := e.surjective (y, 0)
    exact ⟨⟨x, congrArg Prod.snd hx⟩, congrArg Prod.fst hx⟩

end

private def gaps : Submodule R (I → M) :=
  (LinearMap.pi fun j => (d M r (a j)).comp (LinearMap.proj j)).ker

private lemma mem_gaps (x) : x ∈ gaps M r a ↔ ∀ j, d M r (a j) (x j) = 0 :=
  funext_iff

private lemma gap (x : gaps M r a) (j) : d M r (a j) (x.val j) = 0 :=
  (mem_gaps ..).mp x.2 j

private lemma card_gaps : Nat.card (L M r a 0) = Nat.card (gaps M r a) :=
  Nat.card_congr ((Equiv.piCongrRight (fun j => (M.loc r (a j)).h0Equiv.toEquiv)).trans {
    toFun := fun x => ⟨fun j => x j, (mem_gaps ..).mpr fun j =>
      ((M.loc r (a j)).coboundary_eq_zero_iff _).mpr (x j).2⟩
    invFun := fun x j => ⟨_, ((M.loc r (a j)).coboundary_eq_zero_iff _).mp (gap M r a x j)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl })

private def send : M.invariants →ₗ[R] gaps M r a where
  toFun x := ⟨fun _ => x, (mem_gaps ..).mpr fun j => by
    rw [← rest_d, (M.coboundary_eq_zero_iff _).mpr x.2, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cls : M.Z1 →ₗ[R] (M.H 1) :=
  M.h1Equiv.symm.toLinearMap.comp H1.mk

private lemma ker_cls (z) : cls M z = 0 ↔ ∃ x, M.coboundary x = z :=
  (map_eq_zero_iff _ M.h1Equiv.symm.injective).trans (H1.mk_eq_zero_iff z)

private lemma mem_cls (z) : cls M z ∈ null M r a ↔
    ∀ j, ∃ x, d M r (a j) x = rest M r (a j) z := by
  change loc M r a _ = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [loc_apply, locAtH, Pi.zero_apply, ← map_eq_zero_iff _ (h1Equiv _).injective, h1Equiv_rest]
  change M.restH1 _ (M.h1Equiv (M.h1Equiv.symm _)) = 0 ↔ _
  rw [LinearEquiv.apply_symm_apply, restH1_mk, H1.mk_eq_zero_iff]

section
variable (a : Option I → SPlace K S)

private def close : tie M r a →ₗ[R] null M r a where
  toFun x := ⟨cls M x.val.1, (mem_cls ..).mpr (by
    rintro (_|j)
    · exact ⟨0, by rw [map_zero, x.2.1]⟩
    · exact ⟨_, (x.2.2 j).symm⟩)⟩
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smul ..)

private lemma surj : Surjective (close M r a) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := (show Surjective (cls M) from M.h1Equiv.symm.surjective.comp H1.mk_surjective) y
  choose x hx using (mem_cls ..).mp hy
  refine ⟨⟨⟨z-M.coboundary (x none), fun j => x (some j) - x none⟩, ?_, ?_⟩, Subtype.ext ?_⟩
  · dsimp; rw [map_sub, rest_d, hx, sub_self]
  · intro j; dsimp; rw [map_sub, map_sub, rest_d, hx (some j)]
  · change cls M (z-M.coboundary (x none)) = cls M z
    rw [map_sub, (ker_cls ..).mpr ⟨_, rfl⟩, sub_zero]

private def tieUp : gaps M r a →ₗ[R] tie M r a where
  toFun x := ⟨⟨M.coboundary (x.val none), fun j => x.val none - x.val (some j)⟩,
    (by dsimp only; rw [rest_d, gap]), fun j => by
      dsimp only; rw [rest_d, map_sub, gap M r a x (some j), sub_zero]⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add ..) (funext fun _ => add_sub_add_comm ..))
  map_smul' c x := Subtype.ext (Prod.ext (map_smul ..) (funext fun j => (smul_sub c (x.val none) (x.val (some j))).symm))

private lemma gap_tie : Exact (send M r a) (tieUp M r a) := by
  intro x
  constructor
  · intro h
    refine ⟨⟨x.val none, (M.coboundary_eq_zero_iff _).mp (congrArg (·.val.1) h)⟩,
      Subtype.ext (funext ?_)⟩
    rintro (_|j)
    · rfl
    · exact sub_eq_zero.mp (congrArg (fun y => y.val.2 j) h)
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (Prod.ext ((M.coboundary_eq_zero_iff _).mpr y.2) (funext fun _ => sub_self _))

private lemma tie_close : Exact (tieUp M r a) (close M r a) := by
  rintro ⟨⟨z, x⟩, hn, hs⟩
  dsimp only at hn hs
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := (ker_cls M z).mp (congrArg Subtype.val h)
    refine ⟨⟨Option.rec y (fun j => y - x j), (mem_gaps ..).mpr ?_⟩,
      Subtype.ext (Prod.ext rfl (funext fun _ => sub_sub_cancel ..))⟩
    rintro (_|j)
    · exact hn
    · change d M r _ (y - x j) = _
      rw [map_sub, ← hs, rest_d, sub_self]
  · rintro ⟨y, hy⟩
    rw [← hy]
    exact Subtype.ext ((ker_cls M _).mpr ⟨y.val none, rfl⟩)

lemma card_tie :
    Nat.card (tie M r a) * Nat.card (M.H 0) =
      Nat.card (L M r a 0) * Nat.card (null M r a) := by
  rw [card_gaps, Nat.card_congr M.h0Equiv.toEquiv]
  exact card_four _ _ _ (fun _ _ h => Subtype.ext (congrArg (fun x => x.val none) h))
    (gap_tie M r a) (tie_close M r a) (surj M r a)

end

end GW

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
