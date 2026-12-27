module

public import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CharacteristicZero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.Multiplication
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt

/-!
# Finite-flat eigenline lemma

At good reduction over ℚp, a Galois-stable Fp-line in A[p] has
trivial or cyclotomic inertia action.

Use Cartier duality. If the eigenvector x reduces to zero then its
depth is at least 1/(p−1), by considering its small orbit. Therefore
its pairing against any character reducing to zero is trivial:
the perfect pairing formula shows the result close to 1 with depth
strictly greater than 1/(p−1). This forces inertia to act cyclotomically
on the line since it acts trivially on reductions of characters.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Bore

open scoped BSD.LocalNorm
variable (p : Nat.Primes)

abbrev K := AlgebraicClosure ℚ_[p]

variable {p}

theorem depth (x : K p) (hx : ‖x‖ < 1) (χ : GalAbs ℚ_[p] →* (ZMod p)ˣ)
    (h : ∀ σ τ : GalAbs ℚ_[p], χ σ = χ τ → σ x = τ x) :
    ‖x‖ ^ (p.val - 1) ≤ ‖(p.val : K p)‖ := by
  classical
  choose s hs using χ.rangeRestrict_surjective
  let y := ∏ a, s a x
  obtain ⟨z : ℚ_[p], hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr <| by
    intro σ
    simp only [y, map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft (χ.rangeRestrict σ))
    intro a
    change (σ * s a) x = _
    apply h
    exact congrArg Subtype.val <| show χ.rangeRestrict (σ * s a) = χ.rangeRestrict (s (χ.rangeRestrict σ * a)) from by
      rw [map_mul, hs, hs]
  have card : Fintype.card χ.range ≤ p.val - 1 := (Fintype.card_subtype_le _).trans_eq (ZMod.card_units p)
  have eq : ‖z‖ = ‖x‖ ^ Fintype.card χ.range := by
    rw [← norm_algebraMap' (K p) z, hz, norm_prod]
    simp only [GalAbs.norm_apply, Finset.prod_const, Finset.card_univ]
  apply (pow_le_pow_of_le_one (norm_nonneg _) hx.le card).trans
  rw [← eq, ← map_natCast (algebraMap ℚ_[p] (K p)), norm_algebraMap', Padic.norm_p,
    ← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one,
    neg_add_cancel, zpow_zero, eq]
  exact pow_lt_one₀ (norm_nonneg _) hx (Fintype.card_pos).ne'

variable {R : Type} [CommRing R] {a : R →+* K p} {b : R →+* LocalInt (K p)}

def intEquiv
    (w : (algebraMap (LocalInt (K p)) (K p)).comp b = a) (G : GS R) [G.FiniteFree] :
    G.pt a ≃+ G.pt b :=
  have : AlgebraicGeometry.IsFinite G.scheme.hom := Sch.FiniteFree.isFinite _
  (AddEquiv.ofBijective _ (G.map_bijective_valuation w)).symm

variable (w : (algebraMap (LocalInt (K p)) (K p)).comp b = a)
  (G : GS R) [G.FiniteFree]

include w in
theorem cast_intEquiv (x : G.pt a) (f : G.Func) :
    (↑(G.eval (intEquiv w G x) f) : K p) = G.eval x f :=
  (G.eval_map_apply _ w _ _).symm.trans
    (congrArg (fun y => G.eval y f) ((intEquiv w G).symm_apply_apply x))

include w in
theorem norm_eval_le_one (x : G.pt a) (f : G.Func) : ‖G.eval x f‖ ≤ 1 := by
  rw [← cast_intEquiv w]
  exact (G.eval (intEquiv w G x) f).property

def reduce
    (w : (algebraMap (LocalInt (K p)) (K p)).comp b = a) (G : GS R) [G.FiniteFree] :
    G.pt a →+ G.pt ((IsLocalRing.residue _).comp b) :=
  (G.map _ rfl).comp (intEquiv w G).toAddMonoidHom

theorem reduce_eq (x y : G.pt a) :
    reduce w G x = reduce w G y ↔ ∀ f, ‖G.eval x f - G.eval y f‖ < 1 := by
  rw [← G.eval_injective.eq_iff, DFunLike.ext_iff]
  unfold reduce
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    GS.eval_map_apply, LocalInt.residue_eq]
  refine forall_congr' fun f => ?_
  rw [← cast_intEquiv w G x, ← cast_intEquiv w G y]
  rfl

theorem reduce_inertia (x : G.pt a) (σ : GalAbs ℚ_[p]) (h : σ ∈ localInertia ℚ_[p])
    (e : σ.toRingHom.comp a = a) :
    reduce w G (G.map _ e x) = reduce w G x := by
  rw [reduce_eq]
  intro f
  rw [GS.eval_map_apply]
  exact h _ (norm_eval_le_one w G x f)

private theorem strict {ι : Type} [Fintype ι] (u v : ι → K p)
    (hu : ∀ i, ‖u i‖ < 1)
    (hv : ∀ i, ‖v i‖ ^ (p.val - 1) ≤ ‖(p.val : K p)‖) :
    ‖∑ i, u i * v i‖ ^ (p.val - 1) < ‖(p.val : K p)‖ := by
  classical
  have hne := (Nat.sub_pos_of_lt p.property.one_lt).ne'
  have hp : 0 < ‖(p.val : K p)‖ := norm_pos_iff.mpr <| by exact_mod_cast p.property.ne_zero
  induction Finset.univ (α := ι) using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, norm_zero, zero_pow hne]
    exact hp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rcases le_max_iff.mp (IsUltrametricDist.norm_add_le_max (u i * v i)
      (∑ j ∈ s, u j * v j)) with h|h
    · refine (pow_le_pow_left₀ (norm_nonneg _) h _).trans_lt ?_
      rw [norm_mul, mul_pow]
      calc
        _ < 1 * ‖(p.val : K p)‖ :=
          mul_lt_mul_of_nonneg_of_pos (pow_lt_one₀ (norm_nonneg _) (hu i) hne)
            (hv i) (by positivity) hp
        _ = _ := one_mul _
    · exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans_lt ih

theorem pair_pow (x : G.pt a) (hx : p.val • x = 0)
    (y : G.cartier.pt a) :
    (G.evalPair.app a y x).toMul.val ^ p.val = 1 :=
  congrArg (fun z => z.toMul.val) <|
    (map_nsmul (G.evalPair.app a y) _ x).symm.trans (by rw [hx, map_zero])

theorem pair_eq_zero (x : G.pt a) (hx : p.val • x = 0)
    (dx : ∀ f, ‖G.eval x f - G.eval (0 : G.pt a) f‖ ^ (p.val - 1) ≤ ‖(p.val : K p)‖)
    (y : G.cartier.pt a) (hy : reduce w G.cartier y = 0) :
    G.evalPair.app a y x = 0 := by
  rw [← map_zero (reduce w G.cartier), reduce_eq] at hy
  apply Additive.toMul.injective
  apply Units.ext
  let z := (G.evalPair.app a y x).toMul.val
  change z = 1
  by_contra h
  have hz := (orderOf_eq_prime (pair_pow G x hx y) h) ▸ IsPrimitiveRoot.orderOf z
  have eq := norm_one_sub_primitive p 0 (ζ := z) (by simpa using hz)
  rw [pow_one, Nat.totient_prime p.property, norm_sub_rev] at eq
  apply (not_lt_of_ge eq.ge)
  obtain ⟨ι, _, g, f, match'⟩ := G.perfect_evalPair
  let u i := G.cartier.eval y (g i) - G.cartier.eval (0 : G.cartier.pt a) (g i)
  let v i := G.eval x (f i) - G.eval (0 : G.pt a) (f i)
  have : z - 1 = ∑ i, u i * v i := by
    unfold u v
    unfold GS.Bichar.Match at match'
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← match', map_zero,
      AddMonoidHom.zero_apply]
    simp [z]
  rw [this]
  exact strict u v (fun i => hy _) (fun i => dx _)

theorem pair_separates {x x' : G.pt a}
    (h : ∀ y, G.evalPair.app a y x = G.evalPair.app a y x') :
    x = x' := by
  apply (G.perfect_evalPair.flip.represents a).1
  apply ((G.cartier.bc a).hom_points_charZero _).1
  ext1 y
  change (G.evalPair.flip.char a x).onBase y = (G.evalPair.flip.char a x').onBase y
  rw [GS.Bichar.char_onBase, GS.Bichar.char_onBase]
  exact h y

private theorem unit_eq {M : Type} [AddCommGroup M] {x : M}
    (hx : p.val • x = 0) (hx' : x ≠ 0) {r s : (ZMod p)ˣ}
    (e : r.val.val • x = s.val.val • x) :
    r = s := by
  rw [nsmul_eq_nsmul_iff_modEq, addOrderOf_eq_prime hx hx'] at e
  exact Units.ext (ZMod.val_injective _ (e.eq_of_lt_of_lt
    (ZMod.val_lt _) (ZMod.val_lt _)))

include w in
theorem inertia_eigenline (e : ∀ σ : GalAbs ℚ_[p], σ.toRingHom.comp a = a)
    (x : G.pt a) (hx : p.val • x = 0) (hx' : x ≠ 0)
    (χ : GalAbs ℚ_[p] →* (ZMod p)ˣ)
    (hχ : ∀ σ, G.map _ (e σ) x = (χ σ).val.val • x) :
    (∀ σ ∈ localInertia ℚ_[p], χ σ = 1) ∨
    (∀ σ ∈ localInertia ℚ_[p], χ σ = cycMod ℚ_[p] p σ) := by
  classical
  by_cases dx : reduce w G x = 0
  swap
  · left
    intro σ hσ
    apply unit_eq _ dx
    · rw [← map_nsmul, ← hχ, reduce_inertia w G x σ hσ (e σ)]
      rw [Units.val_one, ZMod.val_one, one_smul]
    · rw [← map_nsmul, hx, map_zero]
  right
  rw [← map_zero (reduce w G), reduce_eq] at dx
  have ux (f) : ‖G.eval x f - G.eval (0 : G.pt a) f‖ ^ (p.val - 1) ≤ ‖(p.val : K p)‖ := by
    apply depth _ (dx f) χ
    intro σ τ eq
    change σ.toRingHom _ = τ.toRingHom _
    simp only [map_sub]
    rw [← G.eval_map_apply _ (e σ) x f, ← G.eval_map_apply _ (e σ) 0 f,
        ← G.eval_map_apply _ (e τ) x f, ← G.eval_map_apply _ (e τ) 0 f,
        map_zero, map_zero, hχ, hχ, eq]
  intro σ hσ
  apply unit_eq hx hx'
  apply pair_separates G
  intro y
  have hy := pair_eq_zero w G x hx ux (G.cartier.map _ (e σ) y - y) (by
    rw [map_sub, reduce_inertia w G.cartier y σ hσ, sub_self])
  rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero] at hy
  rw [map_nsmul, ← hy, ← map_nsmul, ← hχ, GS.Bichar.naturality, map_nsmul]
  apply Additive.toMul.injective
  apply Units.ext
  exact cycMod_spec σ (pair_pow G x hx y)

end BSD.Common.Bore

namespace BSD.Common

open CategoryTheory AlgebraicGeometry

theorem AV.Good.finiteFree_tors
    {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {A : AV F} (h : A.Good) {n : ℕ} (hn : 0 < n) :
    (A.localNeron.scheme.tors n).FiniteFree := by
  let G := A.localNeron.scheme
  have hg : (G.bc (algebraMap (LocalInt F) F)).FiniteHeight :=
    have : (G.bc (algebraMap (LocalInt F) F)).IsAV := .of_iso (asIso A.localNeron.generic)
    GS.finiteHeight _
  have hs : A.special.FiniteHeight :=
    have := h.isAV
    A.special.finiteHeight
  have : IsProper G.scheme.hom := h.proper
  have : IsProper (G.tors n).scheme.hom :=
    have : IsProper ((n • 𝟙 G).scheme.left ≫ G.scheme.hom) := by
      rw [Over.w]; infer_instance
    FiniteHeight.tors_prop G n _ (.of_comp _ G.scheme.hom)
  have : Finite (G.tors n).scheme.left :=
    FiniteHeight.finite_tors_space F G hg hs hn
  have : LocallyQuasiFinite (G.tors n).scheme.hom :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr (fun _ => Set.toFinite _)
  exact Sch.of_finite_flat (.of_isProper_of_locallyQuasiFinite _)
    (FiniteHeight.flat_tors F G hg hs hn)


open Bore
open scoped BSD.LocalNorm

theorem AV.Good.inertia_eigenline {p : Nat.Primes} {A : AV ℚ_[p]} (h : A.Good)
    (x : A.pts (K p)) (hx : p.val • x = 0) (hx' : x ≠ 0)
    (χ : GalAbs ℚ_[p] →* (ZMod p)ˣ)
    (hχ : ∀ σ, σ • x = (χ σ).val.val • x) :
    (∀ σ ∈ localInertia ℚ_[p], χ σ = 1) ∨
    (∀ σ ∈ localInertia ℚ_[p], χ σ = cycMod ℚ_[p] p σ) := by
  let a := algebraMap ℚ_[p] (K p)
  let M := A.localNeron
  let T := M.scheme.tors p
  have : T.FiniteFree := h.finiteFree_tors p.property.pos
  obtain ⟨y,rfl⟩ := (GS.isoPt (asIso M.generic) a).surjective x
  have iy := (GS.isoPt (asIso M.generic) a).injective
  change p.val • M.generic.app a y = 0 at hx
  change Function.Injective (M.generic.app a) at iy
  have hy : p.val • y = 0 := iy (by rw [map_nsmul, hx, map_zero])
  let b := a.comp (algebraMap (LocalInt ℚ_[p]) ℚ_[p])
  let z : T.pt b := ⟨y,hy⟩
  have w : (algebraMap (LocalInt (K p)) (K p)).comp
      (algebraMap (LocalInt ℚ_[p]) (LocalInt (K p))) = b := rfl
  have e (σ : GalAbs ℚ_[p]) : σ.toRingHom.comp a = a :=
    RingHom.ext σ.commutes

  refine Bore.inertia_eigenline w T (fun σ => right_whisker _ (e σ)) z
    (Subtype.ext hy) ?_ χ ?_
  · intro hz
    exact hx' (by
      rw [show y = 0 from congrArg Subtype.val hz, map_zero])
  intro σ
  apply Subtype.ext
  change (M.scheme.bc _).map _ (e σ) y = (χ σ).val.val • y
  apply iy
  rw [GS.NatHom.naturality, map_nsmul]
  exact hχ σ

theorem AV.GoodAt.inertia_eigenline {p : Nat.Primes} {A : AV ℚ} (h : A.GoodAt p)
    (x : A.pts (AlgebraicClosure ℚ)) (hx : p.val • x = 0) (hx' : x ≠ 0)
    (χ : GalAbs ℚ →* (ZMod p)ˣ)
    (hχ : ∀ σ, σ • x = (χ σ).val.val • x) :
    (∀ σ ∈ FPlace.inertia (K := ℚ) p, χ σ = 1) ∨
    (∀ σ ∈ FPlace.inertia (K := ℚ) p, χ σ = cycMod ℚ p σ) := by
  let v : FPlace ℚ := p
  have w : v.prolong.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
      (algebraMap ℚ_[p] (K p)).comp (algebraMap ℚ ℚ_[p]) := Subsingleton.elim ..
  let y : (A.locAV v).pts (K p) := A.map _ w x
  have hy : p.val • y = 0 :=
    (map_nsmul (A.map _ w) _ _).symm.trans (by rw [hx, map_zero])
  have hy' : y ≠ 0 := fun e => hx' <|
    A.map_injective_sep v.prolong.injective w (e.trans (map_zero _).symm)
  have e (σ : GalAbs ℚ_[p]) : σ • y = (χ (v.loc σ)).val.val • y := by
    have u : σ.toRingHom.comp
        ((algebraMap ℚ_[p] (K p)).comp (algebraMap ℚ ℚ_[p])) = _ :=
      right_whisker _ (RingHom.ext σ.commutes)

    change A.map _ u (A.map _ w x) = _ • A.map _ w x
    rw [← map_nsmul, ← hχ, GS.map_map, GS.smul_pts, GS.mapPts, GS.map_map]
    exact A.map_congr (RingHom.ext (fun z => ((Place.finite v).loc_apply σ z).symm)) x
  rcases h.good.inertia_eigenline y hy hy' (χ.comp v.loc.toMonoidHom) e with r|r
  · left
    rintro _ ⟨σ,hσ,rfl⟩
    exact r σ hσ
  · right
    rintro _ ⟨σ,hσ,rfl⟩
    exact (r σ hσ).trans (cycMod_loc v p σ).symm

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
