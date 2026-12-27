module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.PlaceIndex
public import OAI.NumberTheory.BirchSwinnertonDyer.CasselsGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Cassels
public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.CasselsPairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Totals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Accessor

/-!
# Comparing local charges

The specified existence of a gauge is equivalent to a symbol equation.
Thus over local fields, the charge criterion describes the local
invariant of the class. We first verify this in an arbitrary system of
completions, then show invariance under change of completions.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSDSpec.Abelian
namespace BSD.Common.Biext.Bridge
open GS CRep

variable {K : Type} [Field K]
variable {G H : GS K} [G.LocallyFiniteType] [H.LocallyFiniteType] {P : Biext G H}
  {x : G.galPts.Z1} {y : H.galPts.Z1} (F : P.Bridge x y)

section
variable {L : Type} [Field L] [Algebra K L]
local notation "Emb" => AlgebraicClosure K →ₐ[K] AlgebraicClosure L

public lemma gauge_spec (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (t : G.pts (AlgebraicClosure L)) (w : GalAbs L → QModZ) (a : Lˣ) :
    P.spec.Gauge (atZ x) (atZ y) F.app (algebraMap K L)
        j.toRingHom j.comp_algebraMap (GalAbs.restrict j) t a
        (fun σ τ => Br.carry (w σ) (w τ)) ↔
    F.Gauge j t w a := by
  constructor
  · rintro ⟨-,h,u,c,hp,hz⟩
    exact ⟨h,u,c, fun σ => congrArg Prod.fst (hp σ), fun σ => congrArg Prod.snd (hp σ),hz⟩
  · rintro ⟨h,u,c,h₁,h₂,hz⟩
    exact ⟨GalAbs.restrict_apply j,h,u,c, fun σ => Prod.ext (h₁ σ) (h₂ σ),hz⟩

lemma isSymbol_aux (w : GalAbs L → QModZ) (a : Lˣ) :
    P.spec.IsSymbol (atZ x) (atZ y) F.app (algebraMap K L) w a ↔
    ∃ χ : Br.Char L, w = χ.val ∧ ∃ j : Emb, ∃ t, F.Gauge j t χ.val a := by
  constructor
  · rintro ⟨c,m,J,hJ,r,t,z,h,hz⟩
    let j : Emb := { J with commutes' := DFunLike.congr_fun hJ }
    have hr : r = (GalAbs.restrict j : GalAbs L → GalAbs K) := funext fun σ =>
      AlgEquiv.ext fun b => j.injective ((h.1 σ b).trans (GalAbs.restrict_apply j σ b).symm)
    have ez : z = fun σ τ => Br.carry (w σ) (w τ) := funext fun σ => funext fun τ =>
      Int.cast_injective (α := ℚ) (by rw [hz,m,Br.cast_carry]; rfl)
    subst r z
    let χ : Br.Char L :=
      { hom := ⟨⟨fun σ => .ofAdd (w σ),show w 1 = 0 from add_left_cancel (by
          rw [← m 1 1,mul_one,add_zero])⟩,m⟩
        open_ker := c {0} }
    exact ⟨χ,rfl,j,t,(F.gauge_spec ..).mp h⟩
  · rintro ⟨χ,rfl,j,t,h⟩
    refine ⟨(IsLocallyConstant.iff_eventually_eq ..).mpr χ.eventual,χ.val_mul,
      _,_,_,_,_,(F.gauge_spec ..).mpr h,?_⟩
    intros; rw [Br.cast_carry,χ.val_mul]; rfl

end

variable [NumberField K]

section
variable [Places K] (hx : CRep.H1.mk x ∈ G.sha) (hy : CRep.H1.mk y ∈ H.sha)
include hx hy

lemma isSymbol_iff (v : Place K) (w : GalAbs v.Completion → QModZ) (a : v.Completionˣ) :
    P.spec.IsSymbol (atZ x) (atZ y) F.app (algebraMap K _) w a ↔
    ∃ χ : Br.Char v.Completion, w = χ.val ∧ χ.symbol a = F.evalOver v.prolong := by
  rw [F.isSymbol_aux]
  refine exists_congr fun χ => and_congr_right fun _ => ⟨?_,fun h => ?_⟩
  · rintro ⟨j,t,h⟩
    rw [F.evalOver_independent v.prolong j]
    exact (F.gauge_iff_eval j (loc_zero hx v j) (loc_zero hy v j) _ _ h.1).mp h
  · obtain ⟨t,ht⟩ := exists_origin (loc_zero hx v v.prolong)
    exact ⟨_,_,(F.gauge_iff_eval _ (loc_zero hx v _) (loc_zero hy v _) _ _ ht).mpr h⟩

omit hx hy in
lemma cost_def (v : Place K) :
    F.cost v = Br.invariant _ (F.evalOver v.prolong) := by
  unfold cost
  rw [Br.bhn_eq]
  rfl

lemma infiniteCharge_iff (v : IPlace K) (b : QModZ) :
    P.spec.InfiniteCharge (atZ x) (atZ y) F.app (algebraMap K v.Completion) b ↔
    F.cost (.infinite v) = b := by
  rw [F.cost_def]
  constructor
  · rintro ⟨w,h,hs⟩
    obtain ⟨χ,rfl,e⟩ := (F.isSymbol_iff hx hy (.infinite v) ..).mp h
    rw [← e]
    exact (Br.invariant_symbol_sign v χ b).mpr hs
  · intro e
    obtain ⟨χ,hχ⟩ := Br.exists_symbol_sign v (F.evalOver v.prolong)
    exact ⟨_,(F.isSymbol_iff hx hy (.infinite v) ..).mpr ⟨χ,rfl,hχ⟩,
      (Br.invariant_symbol_sign v χ b).mp ((congrArg _ hχ).trans e)⟩

open Br LocalFld

omit hx hy in
private lemma ord_iff {M : Type} [NontriviallyNormedField M] [LocalFld M] (x : Mˣ) :
    ord M x = .ofAdd 1 ↔
    ‖(x : M)‖ < 1 ∧ ∀ c : M, ‖c‖ < 1 → ‖c‖ ≤ ‖(x : M)‖ := by
  have h (c : Mˣ) : ‖(c : M)‖ < 1 ↔ Multiplicative.ofAdd 1 ≤ ord M c := by
    rw [← not_le, ← norm_one (α := M)]
    change ¬ ‖((1 : Mˣ) : M)‖ ≤ _ ↔ _
    rw [← ord_le, map_one, not_le]
    exact Int.add_one_le_iff.symm
  rw [h]
  refine ⟨fun e => ⟨e.ge, fun c hc => ?_⟩, fun ⟨h₁,h₂⟩ => le_antisymm ?_ h₁⟩
  · by_cases hc' : c = 0
    · simp [hc']
    exact (ord_le M).mp (e.le.trans ((h (Units.mk0 _ hc')).mp hc))
  · rw [← ord_uni M, ord_le]
    exact h₂ _ ((h _).mpr (ord_uni M).ge)

lemma finiteCharge_iff (v : FPlace K) (b : QModZ) :
    P.spec.FiniteCharge (atZ x) (atZ y) F.app (algebraMap K v.Completion) b ↔
    F.cost (.finite v) = b := by
  rw [F.cost_def]
  change _ ↔ invariant v.Completion (F.evalOver v.prolong) = b
  rw [invariant_local]
  change _ ↔ localInv _ _ = b
  constructor
  · rintro ⟨w,π,h,hπ,hu,hf⟩
    obtain ⟨χ,rfl,e⟩ := (F.isSymbol_iff hx hy (.finite v) ..).mp h
    rw [← e, localInv_unram χ (fun _ => hu _), (ord_iff _).mpr hπ]
    simpa using hf _ (localFrob_spec v.Completion)
  · intro e
    refine ⟨_,uniformizer _, (F.isSymbol_iff hx hy (.finite v) ..).mpr
      ⟨unram v.Completion b,rfl,(localInv v.Completion).injective ?_⟩,
      (ord_iff _).mp (ord_uni _), fun _ h => unram_prop v.Completion b h,
      fun σ h => ?_⟩
    · rw [localInv_unram _ (unram_prop ..), ord_uni,unram_frob,e]
      simp
    · refine Eq.trans ?_ (unram_frob v.Completion b)
      change (unram _ b).hom σ = (unram _ b).hom _
      rw [← div_eq_one, ← map_div]
      apply unram_prop
      apply localDegreeMap_eq_one_iff.mp
      rw [map_div,isLocalArithFrob_iff.mp h,localDegreeMap_frob,div_eq_one]

end

/- Change completion. At finite places we compare by restriction.
At infinity the invariant vanishes or is 1/2, so we need only compare
vanishing. We package the properties of the completion used here,
to keep two systems of places separate.
-/

omit [NumberField K] in
structure Tariff (L : Type) [NontriviallyNormedField L] [Algebra K L] (fin : Bool) (b : QModZ)
    : Prop where
  x_zero : H1.mk (G.galResZ1 (GalAbs.lift K L) x) = 0
  y_zero : H1.mk (H.galResZ1 (GalAbs.lift K L) y) = 0
  charge : Br.bhn.inv L (F.evalOver (GalAbs.lift K L)) = b
  finite_case : fin = true → LocalFld L
  arch_case : fin = false → 2 • b = 0 ∧ Function.Injective (Br.bhn.inv L)

section
variable {L M : Type} [NontriviallyNormedField L] [NontriviallyNormedField M]
    [Algebra K L] [Algebra K M] {F}
omit [NumberField K]

lemma Tariff.arch_zero {b c} (h : Tariff F L false b) (k : Tariff F M false c)
    (e : L ≃ₐ[K] M) (hz : b = 0) : c = 0 := by
  have he : F.evalOver (GalAbs.lift K L) = 0 :=
    (h.arch_case rfl).2 (by rw [map_zero,h.charge,hz])
  let := e.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun x => (e.commutes x).symm
  rw [← k.charge, ← F.res_evalOver _ (GalAbs.lift L M) _ h.x_zero h.y_zero, he, map_zero,map_zero]

lemma Tariff.eq_fin {b c} (h : Tariff F L true b) (k : Tariff F M true c)
    (e : L ≃ₐ[K] M) (hn : ∀ x, ‖e x‖ = ‖x‖) : b = c := by
  have := h.finite_case rfl
  have := k.finite_case rfl
  let : NormedAlgebra L M :=
    { e.toRingHom.toAlgebra with
      norm_smul_le x y := by
        change ‖e x * y‖ ≤ _
        rw [norm_mul,hn] }
  have : IsScalarTower K L M := .of_algebraMap_eq fun x => (e.commutes x).symm
  have hd : Module.finrank L M = 1 := by
    let f := LinearEquiv.ofBijective (Algebra.linearMap L M) e.bijective
    rw [← f.finrank_eq, Module.finrank_self]
  have := Module.finite_of_finrank_pos (R := L) (M := M) (by rw [hd]; decide)
  rw [← k.charge, ← F.res_evalOver _ (GalAbs.lift L M) _ h.x_zero h.y_zero,
    Br.bhn.res_local, hd, one_smul, h.charge]

lemma Tariff.eq {i b c} (h : Tariff F L i b) (k : Tariff F M i c)
    (e : L ≃ₐ[K] M) (hn : ∀ x, ‖e x‖ = ‖x‖) : b = c := by
  cases i
  · have hb : b ∈ QModZ.torsion 2 := (h.arch_case rfl).1
    have hc : c ∈ QModZ.torsion 2 := (k.arch_case rfl).1
    let f := Finite.equivFinOfCardEq (QModZ.card_torsion 2)
    have ez : f ⟨b,hb⟩ = f 0 ↔ f ⟨c,hc⟩ = f 0 := by
      rw [f.injective.eq_iff,f.injective.eq_iff,Subtype.ext_iff,Subtype.ext_iff]
      exact ⟨h.arch_zero k e, k.arch_zero h e.symm⟩
    exact congrArg Subtype.val <| f.injective
      (show f ⟨b,hb⟩ = f ⟨c,hc⟩ by omega)
  · exact h.eq_fin k e hn

end

lemma tariff [Places K] (hx : CRep.H1.mk x ∈ G.sha) (hy : CRep.H1.mk y ∈ H.sha)
    (v : Place K) :
    F.Tariff v.Completion (placeEquivIndex v).isLeft (F.cost v) := by
  refine ⟨loc_zero hx v _,loc_zero hy v _,?_,?_,?_⟩
  · exact congrArg _ (F.evalOver_independent ..)
  · cases v with
    | finite v => exact fun _ => inferInstanceAs (LocalFld v.Completion)
    | infinite v => exact fun h => by cases h
  · cases v with
    | finite v => exact fun h => by cases h
    | infinite v =>
      intro _
      refine ⟨?_,(Br.bhn.arch v).1⟩
      have := ((Br.bhn.arch v).2 (F.cost (.infinite v))).mp ⟨_,rfl⟩
      split at this
      · exact this
      · rw [this,smul_zero]

lemma chargeTariff (C : Completions K)
    (hx : LocallySplit G.spec C (atZ x)) (hy : LocallySplit H.spec C (atZ y))
    (u : PlaceIndex K) :
    ∃ b, F.Tariff (C.atPlace u).F u.isLeft b ∧
      ∀ a, P.spec.Charge (atZ x) (atZ y) F.app C u a ↔ b = a := by
  let := C.places
  have hx' := (Sel.locallySplit_iff G C x).mp hx
  have hy' := (Sel.locallySplit_iff H C y).mp hy
  cases u with
  | inl v =>
    exact ⟨_,F.tariff hx' hy' (.finite v),F.finiteCharge_iff hx' hy' v⟩
  | inr v =>
    exact ⟨_,F.tariff hx' hy' (.infinite v),F.infiniteCharge_iff hx' hy' v⟩

variable [Places K]

public lemma charge_iff (C : Completions K) (hx : CRep.H1.mk x ∈ G.sha)
    (hy : CRep.H1.mk y ∈ H.sha) (v : Place K) (a : QModZ) :
    P.spec.Charge (atZ x) (atZ y) F.app C (placeEquivIndex v) a ↔ F.cost v = a := by
  obtain ⟨_,h,e⟩ := F.chargeTariff C ((Sel.locallySplit_iff ..).mpr hx)
    ((Sel.locallySplit_iff ..).mpr hy) (placeEquivIndex v)
  rw [e,h.eq (F.tariff hx hy v) (C.localEquiv v) (C.localEquiv_norm v)]

omit [Places K] [NumberField K] in
lemma closed_spec : P.spec.IsClosed (atZ x) (atZ y) F.app :=
  ⟨F.lc,fun σ τ => Prod.ext (F.fst σ τ) (F.snd σ τ), F.closed⟩

omit [Places K] [NumberField K] in
lemma of_closed (f : P.spec.Cochain) (hf : P.spec.IsClosed (atZ x) (atZ y) f) :
    ∃ F : P.Bridge x y, F.app = f :=
  ⟨⟨f,fun σ τ => congrArg Prod.fst (hf.pt σ τ),
    fun σ τ => congrArg Prod.snd (hf.pt σ τ),hf.continuous,hf.closure⟩,rfl⟩

omit [Places K] [G.LocallyFiniteType] [H.LocallyFiniteType] in
lemma pairing_unique (C : Completions K)
    {c d : Sel G.spec C ⊤ →+ Sel H.spec C ⊤ →+ QModZ}
    (hc : P.spec.IsPairing C c) (hd : P.spec.IsPairing C d)
    (a b) : c a b = d a b := by
  induction a using Sel.inductionOn with
  | cl x hx _ =>
  induction b using Sel.inductionOn with
  | cl y hy _ =>
  obtain ⟨⟨f,hf⟩,h⟩ := hc x y hx hy
  obtain ⟨w,e,-,s⟩ := h f hf
  obtain ⟨w',e',-,s'⟩ := (hd x y hx hy).2 f hf
  have : w = w' := funext fun v => (e v _).mp ((e' v _).mpr rfl)
  subst w'
  exact s.symm.trans s'

lemma toSha_eq (C : Completions K) (hx : CRep.H1.mk x ∈ G.sha)
    (h : LocallySplit G.spec C (atZ x)) :
    Sel.toSha G C (Sel.shaCl (atZ x) h) = ⟨_,hx⟩ :=
  Subtype.ext (Sel.toSha_shaCl G C x h)

public lemma pairing_iff {A B : AV K} (Q : Biext A.toGS B.toGS) (C : Completions K)
    (c : Sel A.spec C ⊤ →+ Sel B.spec C ⊤ →+ QModZ) :
    Q.spec.IsPairing C c ↔
      ∀ x y, c x y = Q.ct (Sel.toSha _ C x) (Sel.toSha _ C y) := by
  let d := (QModZ.dual (Sel.toSha _ C).toAddMonoidHom).comp
    (Q.ct.comp (Sel.toSha _ C).toAddMonoidHom)
  suffices hd : Q.spec.IsPairing C d by
    refine ⟨fun hc => pairing_unique C hc hd,fun h => ?_⟩
    have : c = d := AddMonoidHom.ext fun x => AddMonoidHom.ext (h x)
    rwa [this]
  intro a b ha hb
  obtain ⟨x,rfl⟩ := Sel.lift_sha _ C ha
  obtain ⟨y,rfl⟩ := Sel.lift_sha _ C hb
  have hx := (Sel.locallySplit_iff _ C x).mp ha
  have hy := (Sel.locallySplit_iff _ C y).mp hb
  constructor
  · obtain ⟨F⟩ := Q.bridge_nonempty hx hy
    exact ⟨_,F.closed_spec⟩
  intro f hf
  obtain ⟨F,rfl⟩ := of_closed f hf
  refine ⟨_, ?_, (F.cost_support hx hy).preimage placeEquivIndex.symm.injective.injOn, ?_⟩
  · rw [← placeEquivIndex.forall_congr_right]
    simp only [Equiv.symm_apply_apply]
    exact F.charge_iff C hx hy
  rw [finsum_comp_equiv,F.cost_sum hx hy, ← toSha_eq C hx ha, ← toSha_eq C hy hb]
  rfl

end BSD.Common.Biext.Bridge

end OAI.NumberTheory.BirchSwinnertonDyer
