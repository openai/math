module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CTGlobal.SelmerDual

/-!
# Annihilator of localization

A one-place relaxation formula via Poitou–Tate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open AV CTGlobal Filter _root_.CategoryTheory CategoryTheory FinitePair CRep

variable {K : Type} [Field K] [NumberField K] [Places K]

namespace AV

variable (A : AV K) (n : ℕ) (v : Place K)

/-- Target of localization. -/
abbrev berth : Type := ((A.torsGal n).res (GalAbs.restrict v.prolong)).H1

/-- Localization on H¹ in the torsion coefficient. -/
def berthLoc : A.S1 (.lev n) →+ A.berth n v :=
  ((A.torsGal n).restH1 (GalAbs.restrict v.prolong)).toAddMonoidHom

variable [NeZero n]

/-- Kummer subgroup. -/
def quay : AddSubgroup (A.berth n v) :=
  (A.kummerModLoc n v.prolong).range

/-- Localization of Selmer. -/
def berthSel : AddSubgroup (A.berth n v) :=
  (A.selSlice (.lev n)).map (A.berthLoc n v)

/-- Localization of relaxed, plus Kummer subgroup. -/
def berthSlack : AddSubgroup (A.berth n v) :=
  A.quay n v ⊔ (A.slack v n).map (A.berthLoc n v)

lemma berth_quay_iff (x : A.S1 (.lev n)) :
    A.berthLoc n v x ∈ A.quay n v ↔ A.galLocH1 v (A.coast _ x) = 0 :=
  (Large.loc_obs_abs x v).symm

lemma berthSel_le : A.berthSel n v ≤ A.quay n v := by
  rintro _ ⟨x,hx,rfl⟩
  exact (A.berth_quay_iff n v x).mpr ((A.mem_sha_iff _).mp hx v)

open AddSubgroup in
lemma slack_index_quay :
    (A.selSlice (.lev n)).relIndex (A.slack v n) =
      (A.quay n v).relIndex (A.berthSlack n v) := by
  classical
  have e : A.selSlice (.lev n) = (A.quay n v).comap (A.berthLoc n v) ⊓ A.slack v n := by
    ext x
    rw [mem_inf, AddSubgroup.mem_comap, berth_quay_iff, mem_slack, GS.sel_coast, GS.mem_sha_iff]
    exact ⟨fun h => ⟨h v,fun w _ => h w⟩,
      fun h w => if hw : w = v then by subst w; exact h.1 else h.2 w hw⟩
  rw [e, inf_relIndex_right, relIndex_comap, berthSlack, relIndex_sup_left]
end AV

variable {A B : AV K} {n : ℕ} [NeZero n]

/-- Local cup between the torsion coefficients. -/
abbrev Biext.berthCup (P : Biext A.toGS B.toGS) (n : ℕ) [NeZero n] (v : Place K) :=
  ((P.torsPair n).res (GalAbs.restrict v.prolong)).cup

namespace CTGlobal.Large
variable {S : Finset Nat.Primes} (a : Large A n S) (b : Large B n S)
local notation "r" => Ref.canon K

/-- Inflation from restricted ramification. -/
def boat : a.rep.H1 →+ A.S1 (.lev n) :=
  (a.rep.restH1 (GalRam.proj K S)).toAddMonoidHom

lemma coast_boat (x : a.rep.H1) :
    A.coast _ (a.boat x) = a.obs x := by cases x; rfl

lemma loc_boat (x : a.rep.H1) (v : Place K) :
    A.berthLoc n v (a.boat x) = a.rep.locH1 r v x := by cases x; rfl

lemma berthSel_iff (v : Place K) (z : A.berth n v) :
    z ∈ A.berthSel n v ↔ ∃ x, a.obs x ∈ A.sha ∧ a.rep.locH1 r v x = z := by
  simp only [← a.coast_boat, ← a.loc_boat]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := a.rest_range x (fun w _ => ((A.mem_sha_iff (A.coast _ x)).mp hx w))
    refine ⟨y,?_⟩
    rw [show a.boat y = x from hy]
    exact ⟨hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,hx,rfl⟩

variable {P : Biext A.toGS B.toGS} (h : P.IsDuality) (w : SPlace K S)

include h in
lemma slack_ann_global :
    A.slack w n = (ann ((a.pairing b P).cupC r) (b.group {v | v ≠ w})).map a.boat := by
  ext x
  rw [mem_slack]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := a.rest_range x (fun v hv => hx v (by rintro rfl; exact hv w.property))
    refine ⟨y,(a.ann_pt b h _ _).mpr (fun v hv => ?_),hy⟩
    rw [← a.loc_obs, ← a.coast_boat, show a.boat y = x from hy]
    exact hx v (mt Subtype.ext hv)
  · rintro ⟨y,hy,rfl⟩ v hv
    rw [coast_boat]
    by_cases hv' : v ∈ Splaces K S
    · exact (a.loc_obs ..).mpr ((a.ann_pt b h _ _).mp hy
        ⟨v, hv'⟩ (mt (congrArg Subtype.val) hv))
    · exact ((a.mem_range _).mp ⟨_, rfl⟩).2 v hv'

include a b h in
lemma berthSlack_test (y) (hy : y ∈ B.quay n w) :
    y ∈ B.berthSel n w ↔ ∀ x ∈ A.slack w n, P.berthCup n w (A.berthLoc n w x) y = 0 := by
  have hy' := (b.mem_missing_pull w _ (b.atOne_mem (Set.mem_univ w) hy))
  rw [view_same, ← (a.good_pt b h).bidual (b.group {v | v ≠ w})] at hy'
  rw [b.berthSel_iff, ← hy', a.slack_ann_global b h w]
  constructor
  · rintro hh _ ⟨x,hx,rfl⟩; rw [loc_boat]
    exact (a.one_iff b w x y).mp (hh x hx)
  · rintro hh x hx
    apply (a.one_iff b w x y).mpr
    rw [← loc_boat]; exact hh _ ⟨x,hx,rfl⟩

end CTGlobal.Large

namespace FinitePair
section
variable {R : Type} [CommRing R]
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z]

abbrev rann (p : X →ₗ[R] Y →ₗ[R] Z) := ann p.flip

lemma Good.ann_rann {p : X →ₗ[R] Y →ₗ[R] Z} (h : Good p) (L : AddSubgroup X) :
    ann p (rann p L) = L := h.flip.bidual L

lemma Good.transfer {p : X →ₗ[R] Y →ₗ[R] Z}
    {X' Y' Z' : Type} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
    [Module R X'] [Module R Y'] [Module R Z']
    {p' : X' →ₗ[R] Y' →ₗ[R] Z'} (h : Good p')
    (e : X ≃ₗ[R] X') (f : Y ≃ₗ[R] Y') (g : Z →+ Z') (hg : Function.Injective g)
    (square : ∀ x y, p' (e x) (f y) = g (p x y)) : Good p := by
  have := h.finL; have := h.finR
  obtain ⟨d,hd⟩ := h.values
  refine ⟨Finite.of_injective _ e.injective, Finite.of_injective _ f.injective,
    ⟨d.comp g,hd.comp hg⟩, fun x hx => e.map_eq_zero_iff.mp (h.nd.1 _ ?_),
    fun y hy => f.map_eq_zero_iff.mp (h.nd.2 _ ?_)⟩
  · rintro y
    obtain ⟨y,rfl⟩ := f.surjective y
    rw [square,hx,map_zero]
  · rintro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [square,hy,map_zero]
end
end FinitePair

namespace Biext.IsDuality
variable {P : Biext A.toGS B.toGS} (h : P.IsDuality) (v : Place K)
include h

lemma ann_berthSlack :
    B.berthSel n v = rann (P.berthCup n v) (A.berthSlack n v) := by
  have hv : ∀ᶠ S in atTop, v ∈ Splaces K S := by
    cases v with
    | finite w =>
      filter_upwards [eventually_ge_atTop ({w.p} : Finset Nat.Primes)] with _ hw
      exact hw (Finset.mem_singleton_self _)
    | infinite w => exact Eventually.of_forall fun _ => True.intro
  obtain ⟨S, hv, a, b⟩ := (hv.and ((Large.eventually A n).and (Large.eventually B n))).exists
  let w : SPlace K S := ⟨v, hv⟩
  ext y
  change _ ↔ ∀ x ∈ A.berthSlack n v, P.berthCup n v x y = 0
  constructor
  · intro hy _ hx'
    have hy' := B.berthSel_le n v hy
    obtain ⟨z,hz,_,⟨x,hx,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hx'
    have dz : P.berthCup n v z y = 0 := (h.loc_right v y).mp hy' z hz
    rw [map_add, LinearMap.add_apply, dz, zero_add]
    exact (a.berthSlack_test b h w y hy').mp hy x hx
  · intro hy
    refine (a.berthSlack_test b h w y ((h.loc_right v y).mpr ?_)).mpr ?_
    · exact fun z hz => hy z (AddSubgroup.mem_sup_left hz)
    · exact fun x hx => hy _ (AddSubgroup.mem_sup_right ⟨x,hx,rfl⟩)

lemma berth_good : Good (P.berthCup n v) := by
  have hl : (P.avOver v.Completion).IsDuality := h.bc _
  have : IsIso ((muRep.along n v.prolong).H 2) :=
    inferInstanceAs (IsIso ((HFunctor ℤ _ 2).map (muRep.along n v.prolong)))
  exact (((P.avOver v.Completion).torsPair n).good_cup v (hl.torsPair_nd n)).transfer
    (h1Congr (A.resCtors n v.prolong)) (h1Congr (B.resCtors n v.prolong))
    ((muRep.along n v.prolong).H 2).hom.toAddMonoidHom
    (ConcreteCategory.bijective_of_isIso ((muRep.along n v.prolong).H 2)).1
    (P.torsPair_cup_over n v.prolong)

/-- The local image of the relaxed group plus Kummer is the exact
annihilator of the localized dual Selmer group. -/
theorem ann_berthSel :
    A.berthSlack n v = ann (P.berthCup n v) (B.berthSel n v) := by
  rw [h.ann_berthSlack, (h.berth_good v).ann_rann]

theorem slack_index_dual :
    (A.selSlice (.lev n)).relIndex (A.slack v n) =
      (B.berthSel n v).relIndex (B.quay n v) := by
  have e : A.quay n v = ann (P.berthCup n v) (B.quay n v) :=
    AddSubgroup.ext (h.loc_left v)
  rw [slack_index_quay, h.ann_berthSel, e]
  exact (h.berth_good v).rel (B.berthSel_le n v)

open AddSubgroup in
theorem slack_index_harbor (hb : ∀ x : B.Sha, n • x = 0 → x = 0) :
    (A.selSlice (.lev n)).relIndex (A.slack v n) = (B.harbor v n).index := by
  obtain ⟨S,b⟩ := (Large.eventually B n).exists
  let f := B.kummerModLoc n v.prolong
  have e : B.berthSel n v = (B.extend K v.Completion).range.map f := by
    ext
    rw [b.berthSel_iff, b.loc_zero hb]
    exact ⟨by rintro ⟨x, hx⟩; exact ⟨_, ⟨x, rfl⟩, hx⟩,
      by rintro ⟨_, ⟨x, rfl⟩, hx⟩; exact ⟨x, hx⟩⟩
  have ec : f.ker = (nsmulAddMonoidHom n).range :=
    AddSubgroup.ext fun _ => B.kummerModLoc_eq_zero_iff ..
  rw [h.slack_index_dual, e, quay, ← index_comap, comap_map_eq, ec, harbor]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.IsDuality
