module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muRep.Principalization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEulerKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalDegrees

/-!
# Roots of unity and excision

We prove the three properties in `Transfer` for roots of unity of
order supported on S. Tuples below have finite support.

* Degree-two absolute classes, if unramified out-S, are killed on
  restriction to an allowed extension, by control of local degrees.
* Degree-one outer tuples are made realizable on restriction by principalization.
* In degree two outer tuples are realizable by Brauer reciprocity.

Thus we obtain comparison (excision) for general modules. Its
consequences include the H² localization results and global finiteness.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex Function CRep

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    {S : Finset Nat.Primes}
    (r : Ref K) (s : Ref L)
    {n : ℕ} (hn : SupportedOn S n)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (h : FieldUnram K L S)

namespace Roots
open muRep

local notation "μK" => muS K n hn
local notation "μL" => muS L n hn

abbrev a (v : Place K) := muS.atPlace K n hn r v

abbrev b := (muS.restrictIso i hn).hom

lemma b_inj : Function.Injective (b hn i) :=
  (Hom.bijective (muS.restrictIso i hn).hom).1

lemma via_place_mu {v : Place K} {w : Place L} (hw : w.below K = v) (j : ℤ) :
    ((via i h (b hn i)).loc r v).H j ≫ (μL).shapiroPlace i h r s hw j ≫ (a s hn w).H j =
      (a r hn v).H j ≫ mapH (localRestrict hw) (alongBetween n hw) j :=
  via_place r s i h (b hn i) hw (a r hn v) (a s hn w) (alongBetween n hw) (fun x =>
    muRep.ext (Ref.isTranslator i r s hw (muRep.val x))) j

lemma via_abs_mu (x) :
    (μL).shapiroAbs i h 2 ((via i h (b hn i)).absGal.H 2 x) = res₂ n i x := by
  rw [← ConcreteCategory.comp_apply, via_abs i h _ (along n i) (fun _ => rfl),
    ← restH_map]
  rfl

section One

/-- Local classes as H¹. -/
def c (v : Place K) : ((μK).loc r v).H 1 ≃ₗ[ℤ] (muRep v.Completion n).H1 :=
  ((μK).loc r v).h1Equiv.trans (h1Congr (asIso (a r hn v)))

lemma c_ker (v : Place K) (x) :
    (c r hn v x).ker = (((μK).loc r v).h1Equiv x).ker :=
  ker_h1Congr ..

lemma c_apply (v : Place K) (x) :
    c r hn v x = (muRep v.Completion n).h1Equiv ((a r hn v).H 1 x) :=
  (h1Equiv_natural (a r hn v) x).symm

lemma c_loc (v : Place K) (x) :
    c r hn v (locAbs r μK v 1 x) = locAbsH1 n r v ((muRep K n).h1Equiv x) := by
  rw [c_apply]
  have h := h1Equiv_map (GalAbs.restrict (r v)) (along n (r v)) x
  rw [← restH_map] at h
  exact h

lemma c_via {v : Place K} {w : Place L} (hw : w.below K = v) (x) :
    letI := w.completionAlg hw
    c s hn w ((μL).shapiroPlace i h r s hw 1
      (((via i h (b hn i)).loc r v).H 1 x)) =
      alongH1 n (localLift hw) (c r hn v x) := by
  rw [c_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    via_place_mu, ConcreteCategory.comp_apply, h1Equiv_map, c_apply]
  rfl

lemma realized_one (y) (z : (muRep K n).H1)
    (hz : ∀ v : Out K S, localInertia v.val.Completion ≤
      (c r hn v.place (y v) - locAbsH1 n r v.place z).ker) :
    Realized r μK 1 y := by
  obtain ⟨x,rfl⟩ := (muRep K n).h1Equiv.surjective z
  refine ⟨x, fun v => ?_⟩
  rw [← boundL_eq_zero, map_sub, sub_eq_zero, eq_comm, ← sub_eq_zero, ← map_sub,
    boundL_eq_zero, unram_one, ← c_ker, map_sub, c_loc]
  exact hz v

abbrev Tuple (K : Type) [Field K] [NumberField K] [Places K] (n : ℕ) :=
  ∀ v : FPlace K, (muRep v.Completion n).H1

/-- Extend by zero on S. -/
def extend (y : Outer r μK 1) : Tuple K n :=
  fun v => if hv : v.p ∉ S then c r hn (.finite v) (y ⟨v,hv⟩) else 0

lemma extend_eq (y) (v : Out K S) :
    extend r hn y v.val = c r hn v.place (y v) :=
  _root_.dite_eq_left v.prop

lemma fs_extend (y) (hy : FS y) : FS (extend r hn y) := by
  refine ((hy.finite).image Subtype.val).subset fun v hv => ?_
  change extend r hn y v ≠ 0 at hv
  rw [extend] at hv
  split at hv
  · exact ⟨⟨_,‹_›⟩,fun e => hv (by rw [e,map_zero]),rfl⟩
  · exact (hv rfl).elim

lemma tuple_one (y) (hy : FS y) :
    CanEmbed S μK (fun N f => Realized r N 1 (mapOuter r f 1 y)) := by
  obtain ⟨L,_,_,_,_,h,z,hz⟩ := principalization hn _ (fs_extend r hn y hy)
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let s := Ref.canon L
  refine tuple_via r s i h (b hn i) (muS.admissible _ _ hn) (b_inj hn i) 1 y
    (realized_one s hn _ z (fun w => ?_))
  let v := w.below K
  have hw : w.place.below K = v.place := rfl
  rw [pushOuter, mapOuter, c_via r s hn i h hw, ← extend_eq r hn y v]
  let : NormedAlgebra v.val.Completion w.val.Completion :=
    w.place.completionAlg hw
  exact hz s v.val w.val (w.place.isCompletionTower hw) (localLift hw) w.prop

lemma realized_principal (hp : PrincipalOut K S) (y) (hy : FS y) :
    Realized r μK 1 y := by
  obtain ⟨z,hz⟩ := tuple_principalOut hn hp r _ (fs_extend r hn y hy)
  refine realized_one r hn y z fun v => ?_
  rw [← extend_eq]
  exact hz v.val v.prop

def cut (t : Tuple K n) : Outer r μK 1 :=
  fun v => (c r hn v.place).symm (t v.val)

lemma fs_cut (t) (ht : FS t) : FS (cut r hn t) := by
  refine (ht.finite.preimage Subtype.val_injective.injOn).subset fun v hv he => ?_
  exact hv (by rw [cut, he, map_zero])

lemma finite_inf_kernel (e : ExcisionIso r μK) :
    {x | infH μK 2 x = 0}.Finite := by
  obtain ⟨E,hE,h⟩ := finite_tuple_cokernel hn r
  refine e.finite_kernel 1 (fun t : E => cut r hn t.val)
    (fun t => fs_cut r hn _ (hE _ t.prop)) (fun y hy => ?_)
  obtain ⟨t,ht,z,hz⟩ := h _ (fs_extend r hn y hy)
  refine ⟨⟨t,ht⟩, realized_one r hn _ z (fun v => ?_)⟩
  rw [Pi.sub_apply, map_sub, cut, LinearEquiv.apply_symm_apply, ← extend_eq]
  exact hz v.val v.prop

end One

/-- Invariant of a local class. -/
abbrev value (v : Place K) : ((μK).loc r v).H 2 →+ QModZ :=
  (muInv _ n).comp ((a r hn v).H 2).hom.toAddMonoidHom

lemma value_loc (v : Place K) (x) :
    value r hn v (locAbs r μK v 2 x) = invAt r n v x := rfl

variable [NeZero n]

lemma value_inj (v : Place K) : Function.Injective (value r hn v) :=
  invLoc_injective r n v

section Prescribe

/-- Prescribing local invariants. -/
lemma give_values (t : Place K → QModZ)
    (ht : ∀ v, t v ∈ Set.range (muInv v.Completion n))
    (hf : (support t).Finite) (he : ∑ᶠ v, t v = 0) :
    ∃ x, ∀ v, value r hn v (locAbs r μK v 2 x) = t v :=
  exists_invAt r n t ht hf he

/-- Balance at one finite place. -/
lemma balance (t : Place K → QModZ)
    (ht : ∀ v, t v ∈ Set.range (muInv v.Completion n))
    (hf : (support t).Finite) (v : FPlace K) :
    ∃ x, ∀ w ≠ Place.finite v, value r hn w (locAbs r μK w 2 x) = t w := by
  classical
  have hk (w) : n • t w = 0 := by
    obtain ⟨z,hz⟩ := ht w
    rw [← hz, nsmul_muInv]
  let s := ∑ᶠ w, t w
  have hs : n • s = 0 := by
    rw [show s = _ from finsum_eq_sum_of_support_subset t (s := hf.toFinset) (by simp),
      Finset.smul_sum]
    simp only [hk, Finset.sum_const_zero]
  let d (w) := if w = Place.finite v then -s else 0
  have hd : (support d).Finite := (Set.finite_singleton (Place.finite v)).subset
    fun w hw => by
      by_contra h
      exact hw (_root_.ite_eq_right h)
  have hr (w) : t w + d w ∈ Set.range (muInv w.Completion n) := by
    unfold d
    split
    · subst w
      exact (muInv_range v.Completion n _).mpr (by rw [smul_add, hk, smul_neg, hs]; simp)
    · rw [add_zero]
      exact ht w
  have he : ∑ᶠ w, (t w + d w) = 0 := by
    rw [finsum_add_distrib hf hd, finsum_eq_single d (.finite v) (fun w hw => _root_.ite_eq_right hw),
      show d _ = -s from _root_.ite_eq_left rfl]
    exact add_neg_cancel _
  obtain ⟨x,hx⟩ := give_values r hn (fun w => t w + d w) hr
    ((hf.union hd).subset (support_add t d)) he
  exact ⟨x,fun w hw => by rw [hx, show d w = 0 from _root_.ite_eq_right hw, add_zero]⟩

omit [NeZero n] in
lemma extend_values {A : Type} (g : A → Place K) (hg : Function.Injective g)
    (y : ∀ a, ((μK).loc r (g a)).H 2) (hy : FS y) :
    ∃ t : Place K → QModZ, (∀ a, t (g a) = value r hn (g a) (y a)) ∧
      support t ⊆ Set.range g ∧
      (∀ v, t v ∈ Set.range (muInv v.Completion n)) ∧
      (support t).Finite := by
  let t := Function.extend g (fun a => value r hn (g a) (y a)) (fun _ => 0)
  have ht (a) : t (g a) = value r hn (g a) (y a) := hg.extend_apply ..
  have hs : support t ⊆ g '' {a | y a ≠ 0} := by
    intro v hv
    by_cases h : v ∈ Set.range g
    · obtain ⟨a,rfl⟩ := h
      exact ⟨a,fun e => hv (by rw [ht,e,map_zero]), rfl⟩
    · exact (hv (extend_apply' _ _ v h)).elim
  refine ⟨t,ht,hs.trans (Set.image_subset_range ..), fun v => ?_, (hy.finite.image g).subset hs⟩
  by_cases h : v ∈ Set.range g
  · obtain ⟨a,rfl⟩ := h
    rw [ht]
    exact ⟨_,rfl⟩
  · exact ⟨0, (map_zero _).trans (show t v = 0 from extend_apply' _ _ v h).symm⟩

lemma onto : Onto r μK := by
  intro y hy
  by_cases hs : ¬S.Nonempty
  · refine ⟨0, fun v => ?_⟩
    refine (unram_high r μK v 2 (by decide) _).mpr ?_
    exact (subsingleton_H ((μK).loc r v.place)
      (subsingleton_empty (muS.admissible _ _ hn) hs) 2).elim ..
  obtain ⟨p,hp⟩ := not_not.mp hs
  obtain ⟨v,hv⟩ := FPlace.below_surjective ℚ K (ratPlace p)
  have hvp : v.p = p := by
    rw [← FPlace.p_below ℚ, hv]
    rfl
  obtain ⟨t,ht,-,hr,hf⟩ := extend_values r hn Out.place
    (fun _ _ h => Subtype.ext (Place.finite.inj h)) y hy
  obtain ⟨x,hx⟩ := balance r hn t hr hf v
  refine ⟨x, fun w => (unram_high r μK w 2 (by decide) _).mpr (sub_eq_zero.mpr ?_)⟩
  have hw : w.place ≠ .finite v :=
    fun e => w.prop (by rw [Place.finite.inj e,hvp]; exact hp)
  exact value_inj r hn w.place ((hx _ hw).trans (ht w))

end Prescribe

lemma good_iff (x) :
    Good r μK 2 x ↔ ∀ v : Place K, v ∉ Splaces K S → invAt r n v x = 0 := by
  have he (v : Out K S) :
      (μK).IsUnram r v.prop (locAbs r μK v.place 2 x) ↔ invAt r n v.place x = 0 := by
    rw [unram_high r μK v 2 (by decide), ← value_loc r hn,
      map_eq_zero_iff _ (value_inj ..)]
  refine ⟨fun hx v hv => ?_, fun hx v => (he v).mpr (hx _ v.prop)⟩
  cases v with
  | infinite v => exact (hv trivial).elim
  | finite v => exact (he ⟨v,hv⟩).mp (hx ⟨v,hv⟩)

omit [NeZero n] in
lemma invAt_res {v : Place K} {w : Place L}
    [LocalFld v.Completion] [LocalFld w.Completion] (hw : w.below K = v) (x) :
    invAt s n w (res₂ n i x) = w.relDegree K • invAt r n v x := by
  let := w.completionAlg hw
  have ht := w.isCompletionTower hw
  have := ht.finiteDimensional
  rw [invAt, AddMonoidHom.comp_apply, ← res₂_square i r s n hw,
    muInv_res₂, ht.finrank]
  rfl

include s in
lemma res_good [NumberField.IsTotallyComplex L]
    (hd : ∀ w : FPlace L, w.p ∈ S → n ∣ w.relDegree K)
    (x) (hx : Good r μK 2 x) :
    res₂ n i x = 0 := by
  refine invAt_ext s n (fun w => ?_)
  rw [map_zero]
  cases w with
  | finite w =>
    let v := w.below K
    have : LocalFld (Place.finite v).Completion := inferInstanceAs (LocalFld v.Completion)
    have : LocalFld (Place.finite w).Completion := inferInstanceAs (LocalFld w.Completion)
    rw [invAt_res r s i (v := .finite v) rfl]
    by_cases hw : w.p ∈ S
    · obtain ⟨k,hk⟩ := hd w hw
      change w.relDegree K • _ = 0
      rw [hk, mul_comm, mul_smul, invAt_torsion, smul_zero]
    · have hv : v.p ∉ S := by rw [FPlace.p_below]; exact hw
      rw [(good_iff r hn x).mp hx (.finite v) hv, smul_zero]
  | infinite w =>
    rw [invAt_apply]
    have e := arch_complex w ((muRep L n).res (s.loc (.infinite w))) 2 (by decide)
    exact (congrArg _ (e.elim _ 0)).trans (map_zero _)

lemma both : Both r μK where
  tuple := tuple_one r hn
  onto := onto r hn
  kill x hx := by
    by_cases hs : ¬ S.Nonempty
    · exact kill_empty μK (muS.admissible _ _ hn) hs 2 x
    obtain ⟨L,_,_,_,_,h,_,hd⟩ := exists_fieldUnram_relDegree K (not_not.mp hs) hn
    let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
    refine kill_via i h (b hn i) (muS.admissible _ _ hn) (b_inj hn i) 2 x ?_
    exact (via_abs_mu hn i h x).trans (res_good r (Ref.canon L) hn i hd x hx)

end Roots

variable (M : CRep ℤ (GalS K S)) [DiscreteTopology M] (hm : Admissible S M)

include hm in
public theorem both : Both r M :=
  both_of_mu r M (fun _ _ _ _ s n hn =>
    letI : NeZero n := ⟨hn.ne_zero⟩
    Roots.both s hn) hm

include hm in
public theorem excisionIso : ExcisionIso r M :=
  (effacements (S := S) r (fun N => fun {_} => both r N)).iso hm

include hm in
public theorem inf_bijective (j : ℤ) (hj : 2 < j) :
    Bijective (infH M j) :=
  have := hm.finite
  (excisionIso (Ref.canon K) M hm).inf_high (both _ M hm).onto j hj

include hm in
public theorem loc_bijective (j : ℤ) (hj : 2 < j) :
    Bijective (M.locH r j) :=
  have := hm.finite
  (excisionIso r M hm).loc_high (both r M hm).onto j hj

namespace Roots

local notation "μ" => muS K n hn

lemma finite_of_kernel {A B : ModuleCat.{0} ℤ} [Finite B] (f : A ⟶ B)
    (h : {x | f x = 0}.Finite) : Finite A := by
  have : Finite {x // f x = 0} := h
  refine Finite.of_surjective (fun p : B × {x // f x = 0} => p.2.val + invFun f p.1) (fun x => ?_)
  have : f (x - invFun f (f x)) = 0 := by
    rw [map_sub, show f (invFun f (f x)) = f x from invFun_eq ⟨x,rfl⟩, sub_self]
  exact ⟨(f x,⟨_,this⟩), sub_add_cancel ..⟩

lemma excision : ExcisionIso r μ :=
  excisionIso _ _ (muS.admissible _ _ hn)

lemma value_inf (x) (v : SPlace K S) :
    value r hn v.val ((μ).localProj r v 2 ((μ).locH r 2 x)) =
      invAt r n v.val (infH μ 2 x) := by
  rw [proj_locH, value_loc]

variable [NeZero n]

lemma outer_inf (x) (v : Place K) (hv : v ∉ Splaces K S) :
    invAt r n v (infH μ 2 x) = 0 :=
  (good_iff r hn _).mp (((excision r hn).infH_range ..).mp ⟨x,rfl⟩) v hv

lemma ker_loc_zero (x) (hx : (μ).locH r 2 x = 0) : infH μ 2 x = 0 := by
  refine invAt_ext r n (fun v => ?_)
  refine Eq.trans ?_ (map_zero (invAt r n v)).symm
  by_cases hv : v ∈ Splaces K S
  · exact (value_inf r hn x ⟨v,hv⟩).symm.trans (by rw [hx,map_zero,map_zero])
  · exact outer_inf r hn x v hv

lemma inj_loc (hp : PrincipalOut K S) : Function.Injective ((μ).locH r 2) := by
  have hi : Function.Injective (infH μ 2) :=
    (excision r hn).infH_inj 1 (realized_principal r hn hp)
  rw [injective_iff_map_eq_zero]
  exact fun x hx => hi ((ker_loc_zero r hn x hx).trans (map_zero _).symm)

lemma finite_two : Finite ((μ).H 2) := by
  let r := Ref.canon K
  have := finite_localH r μ 2
  exact finite_of_kernel ((μ).locH r 2)
    ((finite_inf_kernel r hn (excision r hn)).subset (fun x => ker_loc_zero r hn x))

lemma finite (j : ℤ) : Finite ((μ).H j) := by
  have := muS.finite_H1 K n hn
  exact finite_H_deg μ (Finite.of_injective _ (μ).h1Equiv.injective) (finite_two hn)
    ((excision (Ref.canon K) hn).finite_high (onto _ hn)) j

lemma image_loc [Fintype (SPlace K S)] (y : (μ).localH r 2) :
    y ∈ Set.range ((μ).locH r 2) ↔
      ∑ v : SPlace K S, value r hn v.val ((μ).localProj r v 2 y) = 0 := by
  rw [← finsum_eq_sum_of_fintype]
  constructor
  · rintro ⟨x,rfl⟩
    let t (v : Place K) := invAt r n v (infH μ 2 x)
    have ht : support t ⊆ Set.range (fun v : SPlace K S => v.val) := by
      intro v hv
      exact ⟨⟨v,Classical.byContradiction fun e => hv (outer_inf r hn x v e)⟩, rfl⟩
    exact (finsum_congr (value_inf r hn x)).trans
      ((finsum_reindex t _ Subtype.val_injective ht).symm.trans (invAt_sum ..))
  intro h
  obtain ⟨t,ht,hs,hr,hf⟩ := extend_values r hn Subtype.val Subtype.val_injective
    (fun v => (μ).localProj r v 2 y) (Set.toFinite _)
  obtain ⟨x,hx⟩ := give_values r hn t hr hf
    ((finsum_reindex t _ Subtype.val_injective hs).trans ((finsum_congr ht).trans h))
  have hx' : x ∈ Set.range (infH μ 2) := by
    rw [(excision r hn).infH_range, good_iff]
    intro v hv
    rw [← value_loc, hx]
    by_contra h
    obtain ⟨w,rfl⟩ := hs h
    exact hv w.prop
  obtain ⟨z,rfl⟩ := hx'
  refine ⟨z,localH_ext _ _ (fun v => value_inj r hn v.val ?_)⟩
  rw [proj_locH,hx,ht]

end Roots

public theorem high_impl : High where
  finite_local := finite_local
  vanish_local := vanish_local
  finite_global _ _ _ _ _ N _ h j := finite_global N h j fun _ _ _ _ n hn =>
    letI : NeZero n := ⟨hn.ne_zero⟩
    Roots.finite hn j
  bijective _ _ _ _ _ N _ h r j hj := loc_bijective r N h j hj

public theorem mu_range [Fintype (SPlace K S)] (x : (muS K n hn).localH r 2) :
    x ∈ Set.range ((muS K n hn).locH r 2) ↔
      ∑ v : SPlace K S, muInv v.val.Completion n
        ((muS.atPlace K n hn r v.val).H 2 ((muS K n hn).localProj r v 2 x)) = 0 :=
  letI : NeZero n := ⟨hn.ne_zero⟩
  Roots.image_loc r hn x

public theorem mu_inj (hp : PrincipalOut K S) :
    Function.Injective ((muS K n hn).locH r 2) :=
  letI : NeZero n := ⟨hn.ne_zero⟩
  Roots.inj_loc r hn hp

/-! ### A controlled coefficient enlargement for layers

For an application, see the [degree-two global test](../../P3/Layers/Test.lean).
-/

namespace Roots
open muRep NumberField

lemma kill_kernel {M N : CRep ℤ (GalS K S)} [DiscreteTopology M]
    (f : M ⟶ N) (j : ℤ) (iso : ExcisionIso r N)
    (lift : ∀ y, FS y → Realized r N j (mapOuter r f j y))
    (x) (hx : infH M (j+1) x = 0) :
    f.H (j+1) x = 0 := by
  obtain ⟨a,rfl⟩ := (exact_infH M _ x).mp hx
  obtain ⟨y,hy,ey⟩ := exists_outer (r := r) j a
  obtain ⟨z,hz⟩ := (realized_iff ..).mp (lift y hy)
  rw [← projG_gm]
  refine (exact_projG N j _).mpr ⟨z,iso.ext _ (fun v => ?_)⟩
  rw [hz, compH_gm, ← ey, lm_boundL]

omit [NumberField K] [Places K] in
lemma inclusion_kummer [NeZero n] (b : ℕ) [NeZero b] (x) :
    (muRep.inclusion K (dvd_mul_right n b)).H1 (kummer K n x) =
      kummer K (n*b) (b • x) := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (kummer K n x)
  obtain ⟨y,hy,h⟩ := (kummer_eq_mk_iff x z).mp hz.symm
  rw [← hz, Hom.H1_mk]
  symm
  apply (kummer_eq_mk_iff ..).mpr
  refine ⟨y,?_,fun s => (val_inclusion K (dvd_mul_right n b) (z s)).trans (h s)⟩
  rw [pow_mul, hy, toMul_nsmul, Units.val_pow_eq_pow_val, map_pow]

lemma c_inclusion {b : ℕ} [NeZero n] [NeZero b] (hb : SupportedOn S b)
    (v : Place K) (y)
    (x) (hx : c r hn v y = locAbsH1 n r v (kummer K n x)) :
    c r (hn.mul hb) v
      (((muS.inclusion K _ (hn.mul hb) (dvd_mul_right n b)).loc r v).H 1 y) =
      locAbsH1 (n*b) r v (kummer K (n*b) (b • x)) := by
  obtain ⟨a,ha⟩ := (muRep K n).h1Equiv.surjective (kummer K n x)
  have hy : y = locAbs r (muS K n hn) v 1 a := by
    apply (c r hn v).injective
    rw [c_loc,hx,ha]
  let f := muRep.inclusion K (dvd_mul_right n b)
  have eq : ((muS.inclusion K _ (hn.mul hb) (dvd_mul_right n b)).loc r v).H 1 y =
      locAbs r (muS K _ (hn.mul hb)) v 1 (f.H 1 a) := by
    rw [hy]
    exact ConcreteCategory.congr_hom (restH_naturality f (r.loc v) 1) a
  rw [eq,c_loc,h1Equiv_natural,ha]
  exact congrArg _ (inclusion_kummer b x)

/-- Kill everywhere-local-trivial classes by embedding into more roots
of unity. It suffices to multiply the exponent by e^m, where n ∣ e
and m bounds the class number. The obstruction to realizing a degree-one
tuple is a divisor class modulo n. We lift its divisor to one with e^m-th
power principal; in the larger exponent group the tuple uses the multiplied
divisor, so realization is possible and the result follows by excision. -/
public lemma kill_inclusion (e : ℕ) (he : SupportedOn S e) (dvd : n ∣ e)
    (m : ℕ) (hm : Nat.card (ClassGroup (𝓞 K)) ≤ m)
    (x) (hx : (muS K n hn).locH r 2 x = 0) :
    (muS.inclusion K _ (hn.mul (he.pow m)) (dvd_mul_right n _)).H 2 x = 0 := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let b := e ^ m
  have hb : SupportedOn S b := he.pow m
  have : NeZero b := ⟨hb.ne_zero⟩
  refine kill_kernel r _ 1 (excision r (hn.mul hb)) ?_ x (ker_loc_zero r hn x hx)
  intro y hy
  obtain ⟨d,hd⟩ := tuple_divisor r (extend r hn y) (fs_extend r hn y hy)
  obtain ⟨d',z,hz⟩ := divisor_primary_with e m hm d
  refine realized_one r (hn.mul hb) _ (kummer K _ z) (fun v => ?_)
  obtain ⟨a,ha,hord⟩ := hd v.val
  rw [extend_eq] at ha
  rw [mapOuter, c_inclusion r hn hb _ _ _ ha, ← map_sub, ← map_sub,
    unram_locAbsH1_iff, inertia_kummer _ (mt ((hn.mul hb) v.val.p) v.prop),
    map_sub, map_nsmul, hord, hz]
  rw [nsmul_eq_mul, ← mul_sub, sub_sub_cancel, Nat.cast_mul, mul_comm (n : ℤ)]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left (by exact_mod_cast dvd) _)

end Roots
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
