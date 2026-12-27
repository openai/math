module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionExact

/-!
# Lattice length tools

For the strict calculation: exact sequences, length and lattice defects
over the valuation ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open Function Common

variable {p : Nat.Primes}

local notation "R" => ℤ_[p]

variable {A B C D E G H : Type}
  [AddCommGroup A] [Module ℤ_[p] A]
  [AddCommGroup B] [Module ℤ_[p] B]
  [AddCommGroup C] [Module ℤ_[p] C]
  [AddCommGroup D] [Module ℤ_[p] D]
  [AddCommGroup E] [Module ℤ_[p] E]
  [AddCommGroup G] [Module ℤ_[p] G]
  [AddCommGroup H] [Module ℤ_[p] H]

lemma fg_of_exact {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    [Module.Finite R A] [Module.Finite R C]
    (h : Exact f g) : Module.Finite R B := by
  have : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective _ f.surjective_rangeRestrict
  exact Module.Finite.of_exact h.linearMap_rangeRestrict g.surjective_rangeRestrict

lemma finite_middle {f : A →ₗ[R] B} {g : B →ₗ[R] C} [Finite A] [Finite C]
    (h : Exact f g) : Finite B := by
  have : Finite f.range := Finite.of_surjective _ f.surjective_rangeRestrict
  exact finite_of_exact h.linearMap_rangeRestrict Subtype.val_injective
    g.surjective_rangeRestrict

lemma alog_middle {f : A →ₗ[R] B} {g : B →ₗ[R] C} [Finite B]
    (h : Exact f g) :
    alog p B = alog p f.range + alog p g.range := by
  have : Finite g.range := Finite.of_surjective _ g.surjective_rangeRestrict
  exact alog_exact p h.linearMap_rangeRestrict Subtype.val_injective
    g.surjective_rangeRestrict

lemma alog_range_inj {f : A →ₗ[R] B} (h : Injective f) :
    alog p A = alog p f.range :=
  alog_congr p (Equiv.ofInjective f h)

lemma alog_range_surj {f : A →ₗ[R] B} (h : Surjective f) :
    alog p f.range = alog p B :=
  alog_congr p (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun b => ⟨⟨b,h b⟩, rfl⟩⟩)


lemma alog_five {i : A →ₗ[R] B} {f : B →ₗ[R] C} {g : C →ₗ[R] D} {h : D →ₗ[R] E}
    [Finite B] [Finite C] [Finite D]
    (hi : Injective i) (hb : Exact i f) (hc : Exact f g) (hd : Exact g h) (hh : Surjective h) :
    alog p A + alog p C + alog p E = alog p B + alog p D := by
  rw [alog_range_inj hi, ← alog_range_surj hh, alog_middle hb, alog_middle hc, alog_middle hd]
  ac_rfl

lemma exact_mkQ (i : A →ₗ[R] B) : Exact i i.range.mkQ :=
  fun _ => Submodule.Quotient.mk_eq_zero ..

/-- A finite-index embedding of a prescribed length. -/
structure Cost (f : A →ₗ[R] B) (d : ℤ) : Prop where
  inj : Injective f
  fin : Finite (B ⧸ f.range)
  len : (alog p (B ⧸ f.range) : ℤ) = d

namespace Cost

lemma of_exact {f : A →ₗ[R] B} {g : B →ₗ[R] C} {d : ℤ}
    (hf : Injective f) (h : Exact f g) (hg : Surjective g)
    (hC : Finite C) (hd : (alog p C : ℤ) = d) : Cost f d :=
  let e := (h.linearEquivOfSurjective hg).toEquiv
  ⟨hf, Finite.of_equiv C e.symm, by rw [alog_congr p e, hd]⟩

lemma transport {f : A →ₗ[R] B} {g : C →ₗ[R] D} {d : ℤ}
    (hf : Cost f d) (u : C ≃ₗ[R] A) (v : D ≃ₗ[R] B) (w : ∀ x, v (g x) = f (u x)) :
    Cost g d := by
  refine of_exact (g := f.range.mkQ.comp v.toLinearMap) ?_ ?_
    (by
      rw [LinearMap.coe_comp]
      exact f.range.mkQ_surjective.comp
        (show Surjective v.toLinearMap from v.surjective)) hf.fin hf.len
  · intro x y h
    apply u.injective
    apply hf.inj
    rw [← w, ← w, h]
  · intro x
    rw [LinearMap.comp_apply, exact_mkQ f _]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨c,rfl⟩ := u.surjective a
      exact ⟨c,v.injective ((w c).trans ha)⟩
    · rintro ⟨c,rfl⟩; exact ⟨_, (w c).symm⟩

lemma rank {f : A →ₗ[R] B} [Module.Finite R B] {d : ℤ} (hf : Cost f d) :
    Module.finrank R B = Module.finrank R A := by
  rw [← f.range.finrank_quotient_add_finrank, (FGP.finite_iff p _).mp hf.fin, zero_add,
    LinearMap.finrank_range_of_inj hf.inj]

end Cost

/-- Take an exact sequence
`0 → A → B → C → D → E → G → 0`
and a lattice map `H → C` lifting to `B`. Suppose `D,G` finite.
Then `E` is finite (`finite_middle`), and
dividing through by lattices gives an exact sequence
`0 → B' → C' → D → E → G → 0`,
determining the cost of the joint lattice in `B`. -/
lemma Cost.joint
    {i : A →ₗ[R] B} {f : B →ₗ[R] C} {g : C →ₗ[R] D}
    {h : D →ₗ[R] E} {j : E →ₗ[R] G} [Finite D] [Finite G]
    (hi : Injective i) (hb : Exact i f) (hc : Exact f g) (hd : Exact g h)
    (he : Exact h j) (hj : Surjective j)
    (k : H →ₗ[R] B) {d : ℤ} (hk : Cost (f.comp k) d) :
    Cost (i.coprod k) (d - alog p D + alog p E - alog p G) := by
  have := finite_middle he
  let S := (f.comp k).range
  have : Finite (C ⧸ S) := hk.fin
  let z := S.mkQ.comp f
  let g' := S.liftQ g (by rintro _ ⟨x,rfl⟩; exact hc.apply_apply_eq_zero _)
  have gq (x : C) : g' (S.mkQ x) = g x := rfl
  have hc' : Exact z.range.subtype g' := by
    intro x
    constructor
    · obtain ⟨x,rfl⟩ := S.mkQ_surjective x
      rw [gq,hc _]
      rintro ⟨b,rfl⟩
      exact ⟨⟨_,b,rfl⟩,rfl⟩

    · rintro ⟨⟨_,b,rfl⟩,rfl⟩
      exact (gq (f b)).trans (hc.apply_apply_eq_zero _)
  have hd' : Exact g' h := by
    intro x
    rw [hd _]
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨_,gq x⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := S.mkQ_surjective x
      exact ⟨_,(gq x).symm⟩
  have lifts (a x) : f (i.coprod k (a,x)) = (f.comp k) x := by
    change f (i a + k x) = _
    rw [map_add,hb.apply_apply_eq_zero,zero_add]
    rfl
  refine of_exact ?_ ?_ z.surjective_rangeRestrict inferInstance ?_
  · rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have : x = y := hk.inj (by rw [← lifts a, ← lifts b y, eq])
    subst y
    exact Prod.ext (hi (add_right_cancel (show i a + k x = i b + k x from eq))) rfl
  · intro x
    rw [Subtype.ext_iff]
    change S.mkQ (f x) = 0 ↔ _
    rw [exact_mkQ _ _]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨a,ha⟩ := (hb (x - k y)).mp (by rw [map_sub, ← hy]; exact sub_self _)
      exact ⟨(a,y), (eq_sub_iff_add_eq).mp ha⟩
    · rintro ⟨⟨a,y⟩,rfl⟩; exact ⟨y,(lifts ..).symm⟩
  · have eqn := alog_five (by exact Subtype.val_injective) hc' hd' he hj
    have hlen : (alog p (C ⧸ S) : ℤ) = d := hk.len
    omega


open ZWeight
open Module (Basis finrank IsTorsionFree)

variable {i j : ℤ}

lemma Cost.unique {f : A →ₗ[R] B} (hf : Cost f i) (hg : Cost f j) : i = j :=
  hf.len.symm.trans hg.len

section Columns

variable {ι : Type} [Finite ι]

variable (p) in
abbrev nail (i : ι) := Pi.basisFun R ι i

variable (p) in
abbrev nailgun (b : ι → A) : (ι → R) →ₗ[R] A :=
  (Pi.basisFun R ι).constr R b

lemma pound (b : ι → A) (k) : nailgun p b (nail p k) = b k :=
  Basis.constr_basis ..

lemma span_nail (f : (ι → R) →ₗ[R] A) :
    Submodule.span R (Set.range (f ∘ nail p)) = f.range := by
  unfold nail
  rw [Set.range_comp,← Submodule.map_span,Basis.span_eq,Submodule.map_top]

lemma inj_of_indep (f : (ι → R) →ₗ[R] A) (h : LinearIndependent R (f ∘ nail p)) :
    Injective f := by
  let := Fintype.ofFinite ι
  rw [injective_iff_map_eq_zero]
  intro x hx
  let b := Pi.basisFun R ι
  have hb := b.sum_repr x
  rw [← hb, map_sum] at hx
  simp only [map_smul] at hx
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext (Fintype.linearIndependent_iff.mp h _ hx)


variable {Y : Type} [AddCommGroup Y] [Module ℚ_[p] Y] {g : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] Y}
  {b : ι → Y} {f : (ι → ℤ_[p]) →ₗ[ℤ_[p]] A}

lemma cost_of_based (h : Based p g b) {r : ℚ_[p]} (hr : r ≠ 0)
    (hf : ∀ k, g (f (nail p k)) = r • b k) :
    Cost f (weight p g b + (Nat.card ι : ℤ) * r.valuation) := by
  have e : ∀ k, g ((f ∘ nail p) k) = r • b k := hf
  refine ⟨inj_of_indep _ (h.lift_indep hr e), ?_, ?_⟩
  · rw [← span_nail]
    exact h.lift_finite hr e
  · rw [h.weight_of_lifts hr e,span_nail]
    ring

lemma cost_of_based_one (h : Based p g b)
    (hf : ∀ k, g (f (nail p k)) = b k) :
    Cost f (weight p g b) := by
  simpa using cost_of_based h one_ne_zero (fun k => (hf k).trans (one_smul _ _).symm)


lemma indep_inj (hf : Injective f) (hg : Injective g)
    (h : ∀ k, g (f (nail p k)) = b k) :
    LinearIndependent ℚ_[p] b := by
  let := Module.compHom Y (algebraMap R ℚ_[p])
  have : IsScalarTower R ℚ_[p] Y := .of_algebraMap_smul fun _ _ => rfl
  let e : A →ₗ[R] Y := ⟨g.toAddHom,g.map_smul'⟩
  rw [← show (e.comp f) ∘ Pi.basisFun R ι = b from funext h]
  exact ((Pi.basisFun R ι).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr (hg.comp hf))).localization _ (nonZeroDivisors R)

lemma Cost.based [Module.Finite R A] (hf : Cost f i) (hg : Injective g)
    (h : ∀ k, g (f (nail p k)) = b k) :
    Based p g b := by
  refine ⟨inferInstance, ?_, indep_inj hf.inj hg h,fun k => Submodule.subset_span ⟨_,h k⟩⟩
  rw [hf.rank]
  let := Fintype.ofFinite ι
  simp [Nat.card_eq_fintype_card]


lemma columns_rank : finrank R (ι → R) = Nat.card ι := by
  let := Fintype.ofFinite ι
  simp [Nat.card_eq_fintype_card]

private def liftPi (p : Nat.Primes) :
    (ι → ℤ_[p]) →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] (ι → ℚ_[p]) where
  toFun x k := x k
  map_add' _ _ := funext fun _ => map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := funext fun _ => map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _

private lemma liftPi_nail (k : ι) :
    liftPi p (nail p k) = Pi.basisFun ℚ_[p] ι k := by
  classical
  rw [nail,Pi.basisFun_apply,Pi.basisFun_apply]
  funext i
  change algebraMap R ℚ_[p] (Pi.single (M := fun _ => R) k 1 i) = _
  rw [Pi.single_apply,Pi.single_apply]
  split <;> simp

private lemma basedPi : Based p (liftPi p) (Pi.basisFun ℚ_[p] ι) :=
  ⟨inferInstance,columns_rank.symm,(Pi.basisFun ..).linearIndependent,
    fun k => Submodule.subset_span ⟨_,liftPi_nail k⟩⟩

private lemma weightPi : weight p (liftPi p) (Pi.basisFun ℚ_[p] ι) = 0 := by
  rw [basedPi.weight_of_lifts_one liftPi_nail,show nail p = ⇑(Pi.basisFun R ι) from rfl,Basis.span_eq,alog_unique,Nat.cast_zero]

end Columns


/-- A quotient projection with known kernel length. -/
structure Keel (f : A →ₗ[R] B) (d : ℤ) : Prop where
  surj : Surjective f
  fin : Finite f.ker
  len : (alog p f.ker : ℤ) = d

namespace Keel
variable {f : A →ₗ[ℤ_[p]] B} (h : Keel f i)

lemma of_exact {e : C →ₗ[R] A} [Finite C]
    (he : Injective e) (s : Exact e f) (hf : Surjective f) :
    Keel f (alog p C) where
  surj := hf
  fin := by
    rw [show f.ker = e.range from Submodule.ext s]
    exact Finite.of_surjective _ e.surjective_rangeRestrict
  len := by
    rw [show f.ker = e.range from Submodule.ext s, ← alog_range_inj he]

lemma bij {f : A →ₗ[R] B} (hf : Bijective f) : Keel f 0 where
  surj := hf.2
  fin := by rw [LinearMap.ker_eq_bot.mpr hf.1]; infer_instance
  len := by rw [LinearMap.ker_eq_bot.mpr hf.1,alog_unique,Nat.cast_zero]

include h


lemma thenMap {g : B →ₗ[R] C} (hg : Keel g j) : Keel (g.comp f) (i+j) := by
  let U := (g.comp f).ker
  have hi : f.ker ≤ U := f.ker_le_ker_comp g
  let u := Submodule.inclusion hi
  let v : U →ₗ[R] g.ker := f.restrict (fun _ => id)
  have s : Exact u v := by
    intro x
    constructor
    · intro hx; exact ⟨⟨_,congrArg Subtype.val hx⟩,rfl⟩
    · rintro ⟨y,rfl⟩; exact Subtype.ext y.prop
  have hv : Surjective v := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := h.surj y
    exact ⟨⟨x,hy⟩,rfl⟩
  have := h.fin
  have := hg.fin
  have := finite_middle s
  refine ⟨hg.surj.comp h.surj,this,?_⟩
  rw [alog_exact p s (Submodule.inclusion_injective hi) hv, Nat.cast_add,h.len,hg.len]

lemma pull {e : C →ₗ[R] A} (he : Bijective e) : Keel (f.comp e) i :=
  zero_add i ▸ (bij he).thenMap h

lemma index : Index f (-i) where
  ker := h.fin
  coker := by rw [LinearMap.range_eq_top.mpr h.surj]; infer_instance
  val := by rw [LinearMap.range_eq_top.mpr h.surj,h.len,alog_unique,Nat.cast_zero,zero_sub]


lemma fg [Module.Finite R B] : Module.Finite R A := by
  have := h.fin
  have : Module.Finite R f.ker := Module.Finite.of_finite
  exact fg_of_exact (f := f.ker.subtype) (g := f) fun x =>
    ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.prop⟩

lemma rank [Module.Finite R B] : finrank R A = finrank R B := by
  have := h.fg
  rw [← f.ker.finrank_quotient_add_finrank,(FGP.finite_iff p _).mp h.fin,add_zero]
  exact (f.quotKerEquivOfSurjective h.surj).finrank_eq

end Keel

lemma tors_le_ker [IsTorsionFree R B] (f : A →ₗ[R] B) :
    Submodule.torsion R A ≤ f.ker := by
  intro x hx
  obtain ⟨r,h⟩ := (Submodule.mem_torsion_iff x).mp hx
  have h₁ : (r : R) • f x = 0 := (f.map_smul _ _).symm.trans ((congrArg f h).trans (map_zero _))
  exact (smul_eq_zero.mp h₁).resolve_left (nonZeroDivisors.ne_zero r.prop)

lemma le_tors_of_finite (U : Submodule R A) [Finite U] :
    U ≤ Submodule.torsion R A := by
  intro x hx
  obtain ⟨r,h⟩ := @FGP.isTorsion p U _ _ _ ⟨x,hx⟩
  exact (Submodule.mem_torsion_iff x).mpr ⟨r,congrArg Subtype.val h⟩


lemma Keel.ker [IsTorsionFree R B] {f : A →ₗ[R] B} (h : Keel f i) :
    f.ker = Submodule.torsion R A :=
  letI := h.fin
  le_antisymm (le_tors_of_finite _) (tors_le_ker _)

lemma Keel.cost {ι : Type} [Finite ι] {f : A →ₗ[R] (ι → R)} (h : Keel f i)
    (z : (ι → R) →ₗ[R] A) (m : ℕ) (hm : m ≠ 0)
    (hz : ∀ k, f (z (nail p k)) = m • nail p k) :
    Cost z (i + Nat.card ι * (padicValNat p m : ℤ)) := by
  have b : Based p ((liftPi p).comp f) (Pi.basisFun ℚ_[p] ι) := by
    refine ⟨h.fg,(h.rank.trans columns_rank).symm,basedPi.indep,fun k => Submodule.subset_span ?_⟩
    obtain ⟨x,hx⟩ := h.surj (nail p k)
    exact ⟨_,(congrArg (liftPi p) hx).trans (liftPi_nail k)⟩
  have e := (b.index f LinearMap.id (fun _ => rfl) basedPi).uniq h.index
  rw [LinearMap.id_coe,id_comp,weightPi,zero_sub,neg_inj] at e
  rw [← e,← Padic.valuation_natCast]
  exact cost_of_based b (Nat.cast_ne_zero.mpr hm) (fun k => by
    rw [LinearMap.comp_apply,hz,map_nsmul,liftPi_nail,Nat.cast_smul_eq_nsmul])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
