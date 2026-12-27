module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CTGlobal.SelmerDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CTGlobal.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Totals

/-!
# Global pairing

## Dividing a Sha class and the defect
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common
open _root_.CategoryTheory CategoryTheory

open CRep
namespace CTGlobal.Large

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {B : AV K} {n : ℕ} [NeZero n] {S : Finset Nat.Primes}
variable (b : Large B n S)

local notation "r" => Ref.canon K

/-- Inclusion into n²-torsion. -/
def inc : b.rep ⟶ b.sq.rep where
  hom := {
    toFun := fun x => ⟨x.val, show (n*n) • x.val = 0 from by
      rw [mul_smul, show n • x.val = 0 from x.property, smul_zero]⟩
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  cont := continuous_of_discreteTopology
  comm := by
    intro g x
    obtain ⟨σ, rfl⟩ := GalRam.proj_surjective K S g
    rfl

/-- Multiplication back down to n-torsion. -/
def lower : b.sq.rep ⟶ b.rep where
  hom := {
    toFun := fun x => ⟨n • x.val, (mul_smul ..).symm.trans x.property⟩
    map_add' := fun _ _ => Subtype.ext (smul_add ..)
    map_smul' := fun _ _ => Subtype.ext (smul_comm ..) }
  cont := continuous_of_discreteTopology
  comm := by
    intro g x
    obtain ⟨σ, rfl⟩ := GalRam.proj_surjective K S g
    exact Subtype.ext (map_nsmul (B.galPts.ρ σ) n x.val).symm

lemma strict : StrictSES b.inc b.lower := by
  apply StrictSES.of_discrete
  · intro _ _ h; exact Subtype.ext (congrArg (fun w : b.sq.rep => w.val) h)
  · intro x
    exact ⟨fun h => ⟨⟨x.val, congrArg Subtype.val h⟩, rfl⟩,
      by rintro ⟨y, rfl⟩; exact Subtype.ext y.property⟩
  · intro y
    have : Function.Surjective (fun x : B.galPts => n • x) :=
      B.surjective_nsmul (algebraMap K (AlgebraicClosure K)) n
    obtain ⟨x, hx⟩ := this y.val
    dsimp only at hx
    exact ⟨⟨x, show (n*n) • x = 0 by rw [mul_smul, hx]; exact y.property⟩, Subtype.ext hx⟩

lemma loc_lower (v : Place K) (y : (b.rep.loc r v).Z1)
    (hy : H1.mk y ∈ b.L v) :
    ∃ z, H1.mk z ∈ b.sq.L v ∧ (b.lower.loc r v).Z1 z = y := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨q, hq, he⟩ := (B.kummerModLoc_eq_mk_iff ..).mp hx
  have : Function.Surjective (fun t : B.pts (AlgebraicClosure v.Completion) => n • t) :=
    B.surjective_nsmul (algebraMap K (AlgebraicClosure v.Completion)) n
  obtain ⟨q, rfl⟩ := this q
  rw [← mul_smul] at hq
  obtain ⟨z, hz⟩ := B.exists_kummerModLoc_cocycle _ v.prolong _ _ hq
  refine ⟨z, ⟨x, (B.kummerModLoc_eq_mk_iff ..).mpr ⟨q, hq, hz⟩⟩, Z1.ext fun g => ?_⟩
  apply Subtype.ext
  change n • (z g).val = (y g).val
  apply B.galPtsEquiv.injective
  apply B.mapPts_injective v.prolong
  rw [map_nsmul, map_nsmul, hz, smul_sub, smul_comm n]
  exact (he g).symm

lemma loc_inc (v : Place K) (x : (b.rep.loc r v).H1)
    (hx : x ∈ b.L v) : (b.inc.loc r v).H1 x ∈ b.sq.L v := by
  cases x with | mk y =>
  rw [Hom.H1_mk]
  obtain ⟨x, hx⟩ := hx
  obtain ⟨q, hq, he⟩ := (B.kummerModLoc_eq_mk_iff ..).mp hx
  exact ⟨n • x, (B.kummerModLoc_eq_mk_iff ..).mpr ⟨q, by rw [map_nsmul, mul_smul, hq], he⟩⟩

lemma obs_lower (x : b.sq.rep.H1) :
    n • b.sq.obs x = b.obs (b.lower.H1 x) := by
  cases x with | mk z =>
  change n • H1.mk _ = H1.mk _
  rw [← map_nsmul]
  rfl

local notation "g" => GalS.loc S r

/-- Choices dividing a Selmer cocycle, and defect of the division. -/
structure Division (y : b.rep.Z1) where
  Y : b.sq.rep.cochains.X 1
  root : b.lower.cochains.f 1 Y = b.rep.to1 y
  z (v : Place K) : (b.sq.rep.loc r v).Z1
  local_root (v) : (b.lower.loc r v).Z1 (z v) = b.rep.restZ1 (g v) y
  kummer (v) : H1.mk (z v) ∈ b.sq.L v
  D : Defect b.rep
  main : b.inc.cochains.f 2 D.main = b.sq.rep.cochains.d 1 2 Y
  loc (v : Place K) : (b.inc.loc r v).cochains.f 1 (D.loc v) =
    (b.sq.rep.locAt r v).f 1 Y - (b.sq.rep.loc r v).to1 (z v)

lemma division (y : b.rep.Z1) (hy : b.obs (H1.mk y) ∈ B.sha) :
    Nonempty (b.Division y) := by
  have hy' (v) : H1.mk (b.rep.restZ1 (g v) y) ∈ b.L v :=
    (b.loc_obs ..).mp ((B.mem_sha_iff _).mp hy v)
  choose z hk hz using fun v => b.loc_lower v _ (hy' v)
  obtain ⟨Y, hY⟩ := (b.strict.cochains.f 1).surj (b.rep.to1 y)
  obtain ⟨W, hW⟩ := ((b.strict.cochains.f 2).ex _).mp
    (show b.lower.cochains.f 2 (b.sq.rep.cochains.d 1 2 Y) = 0 from by
      rw [← d_map, hY]; exact b.rep.d_to1 _)

  have inker (v : Place K) :
      (b.lower.loc r v).cochains.f 1
        ((b.sq.rep.locAt r v).f 1 Y - (b.sq.rep.loc r v).to1 (z v)) = 0 := by
    rw [map_sub, sub_eq_zero]
    change (b.rep.locAt r v).f 1 (b.lower.cochains.f 1 Y) =
      (b.rep.loc r v).to1 ((b.lower.loc r v).Z1 (z v))
    rw [hY, hz]
    rfl
  choose Z hZ using fun v => (((b.strict.loc r v).cochains.f 1).ex _).mp (inker v)
  refine ⟨⟨Y, hY, z, hz, hk, ⟨W, Z, ?_, ?_⟩, hW, hZ⟩⟩
  · apply (b.strict.cochains.f 3).inj
    rw [← d_map, hW, dd, map_zero]
  · intro v
    apply ((b.strict.loc r v).cochains.f 2).inj
    rw [← d_map, hZ, map_sub, d_map, ← hW]
    have e : (b.sq.rep.loc r v).cochains.d 1 2 ((b.sq.rep.loc r v).to1 (z v)) = 0 :=
      d_to1 ..
    rw [e, sub_zero]
    rfl

variable {b} {y : b.rep.Z1}

namespace Division
variable (d : b.Division y)

lemma divisible (h : d.D.classC ∈ b.group Set.univ) :
    ∃ c : B.Sha, n • c.val = b.obs (H1.mk y) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨a, ha, hv⟩ := d.D.primitive t e.symm
  let w := d.Y - b.inc.cochains.f 1 a
  have hw : b.sq.rep.cochains.d 1 2 w = 0 := by
    rw [map_sub, d_map, ha, d.main, sub_self]
  let x := b.sq.rep.from1 w hw
  have hx : b.sq.rep.to1 x = w := to1_from1 ..
  have eqn : b.lower.Z1 x = y := by
    apply b.rep.to1_injective
    change b.lower.cochains.f 1 (b.sq.rep.to1 x) = _
    rw [hx, map_sub, d.root, (b.strict.cochains.f 1).ex.apply_apply_eq_zero, sub_zero]
  refine ⟨⟨b.sq.obs (H1.mk x), (b.sq.sha _).mpr (fun v => ?_)⟩,
    (b.obs_lower _).trans (by rw [Hom.H1_mk, eqn])⟩
  obtain ⟨hc, he⟩ := hv v
  let c := (b.rep.loc r v).from1 _ hc
  have kc : H1.mk c ∈ b.L v := by
    have kt := (b.mem_all _).mp ht v
    change (b.rep.loc r v).h1Equiv (b.rep.localProj r v 1 t) ∈ _ at kt
    rw [← he, h1Equiv_cls] at kt
    exact kt
  have eqv : b.sq.rep.restZ1 (g v) x = (b.inc.loc r v).Z1 c + d.z v := by
    apply (b.sq.rep.loc r v).to1_injective
    rw [map_add]
    change (b.sq.rep.locAt r v).f 1 (b.sq.rep.to1 x) =
      (b.inc.loc r v).cochains.f 1 ((b.rep.loc r v).to1 c) + _
    unfold c
    rw [hx, to1_from1, map_sub, map_sub, d.loc, sub_right_comm, sub_add_cancel]
    rfl
  change H1.mk (b.sq.rep.restZ1 _ x) ∈ _
  rw [eqv, map_add]
  exact add_mem (b.loc_inc v _ kc) (d.kummer v)

lemma ev_loc (v : Place K) (σ) :
    b.inc (ev1 (M := b.rep.loc r v) (d.D.loc v) σ) = ev1 d.Y (g v σ) - d.z v σ :=
  congrArg (fun t => ev1 t σ) (d.loc v)

lemma cut (v : FPlace K) (hv : v.p ∉ S) (σ) :
    ev1 (d.D.loc (.finite v)) (Defect.cut v σ) = ev1 (d.D.loc (.finite v)) σ := by
  apply b.strict.injective
  rw [ev_loc, ev_loc, Defect.cut_g v hv]
  let z := d.z (.finite v)
  have hk : localInertia v.Completion ≤ (H1.mk z).ker :=
    (b.sq.outside v hv _).mp (d.kummer _)
  rw [H1.ker_mk] at hk
  obtain ⟨h, hz⟩ := hk (show σ / Defect.cut v σ ∈ localInertia v.Completion
    from div_frobSection_mem_inertia _ σ)
  congr 1
  exact (by
    have e := z.mul (σ / Defect.cut v σ) (Defect.cut v σ)
    rw [div_mul_cancel, hz, h, zero_add] at e
    exact e.symm)

end Division

local notation "pr" => GalS.proj K S

variable (b) in
def infl (x : b.rep.Z1) : B.galPts.Z1 :=
  (B.galPts.ctorsIncl n).Z1 (b.rep.restZ1 pr x)

namespace Division

variable (d : b.Division y)

/-- Cochain dividing y. -/
def rootPt (σ : GalAbs K) : B.pts (AlgebraicClosure K) :=
  (ev1 d.Y (pr σ)).val

lemma rootPt_lc : IsLocallyConstant d.rootPt :=
  ((lc_ev1 d.Y).comp_continuous (pr).continuous).comp (fun t => t.val)

lemma rootPt_eq (σ) : n • d.rootPt σ = GS.atZ (b.infl y) σ :=
  congrArg (fun t : b.rep.cochains.X 1 => (ev1 t (pr σ)).val) d.root

lemma main_eq (σ τ : GalAbs K) :
    (ev2 d.D.main (pr σ) (pr τ)).val =
      σ • d.rootPt τ - d.rootPt (σ*τ) + d.rootPt σ := by
  have e := congrArg (fun t => ev2 t (pr σ) (pr τ)) d.main
  dsimp only at e
  rw [ev2_d, ← map_mul] at e
  exact congrArg Subtype.val e

lemma primitive (v : Place K) :
    ∃ q : (B.bc (algebraMap K v.Completion)).pts (AlgebraicClosure v.Completion),
      (∀ σ, n • (σ • q - q) = GS.atZ (B.galResZ1 v.prolong (b.infl y)) σ) ∧
      ∀ σ, B.toOver v.prolong (ev1 (d.D.loc v) σ).val =
        B.toOver v.prolong (d.rootPt (GalAbs.restrict v.prolong σ)) - (σ • q - q) := by
  obtain ⟨x, hx⟩ := d.kummer v
  obtain ⟨q, _, h⟩ := (B.kummerModLoc_eq_mk_iff ..).mp hx
  let t : (B.bc (algebraMap K v.Completion)).pts (AlgebraicClosure v.Completion) := q
  change ∀ σ, B.toOver v.prolong (d.z v σ).val = σ • t - t at h
  refine ⟨t, fun σ => ?_, fun σ => ?_⟩
  · erw [← h, ← map_nsmul]
    exact congrArg (fun z : (b.rep.loc r v).Z1 => B.toOver v.prolong (z σ).val) (d.local_root v)
  · rw [← h, ← map_sub]
    exact congrArg (fun z : b.sq.rep => B.toOver v.prolong z.val) (d.ev_loc v σ)

end BSD.Common.CTGlobal.Large.Division

/-!
## Global pairing from defects
-/

namespace BSD.Common
open _root_.CategoryTheory CategoryTheory

open CRep Function
variable {K : Type} [Field K] [NumberField K] [Places K]
variable {A B : AV K}

namespace CTGlobal.Large

variable {n : ℕ} [NeZero n] {S : Finset Nat.Primes}
variable {a : Large A n S} {b : Large B n S}
variable {P : Biext A.toGS B.toGS}
variable {x : a.rep.Z1} {y : b.rep.Z1}
variable {t : (muS K n a.supp).localH (Ref.canon K) 2}
variable (d : b.Division y)
variable (R : Defect.Response d.D (a.pairing b P) x t)

local notation "pr" => GalS.proj K S
local notation "r" => Ref.canon K
local notation "T" => muS K n a.supp

lemma inv_injective (v : Place K) :
    Injective (Br.bhn.inv v.Completion) := by
  cases v with
  | finite v => exact (Br.bhn.bijective_local _).1
  | infinite v => exact (Br.bhn.arch v).1

lemma cost (hx : a.obs (H1.mk x) ∈ A.sha) :
    ∃ F : P.Bridge (a.infl x) (b.infl y),
      ∀ v, F.cost v = 0 ↔ ((T).loc r v).cochains.cls 2 (R.z v) (R.closed v) = 0 := by
  obtain ⟨F, hF⟩ := P.bridge_standard (a.rep.restZ1 pr x) (b.infl y)
    d.rootPt d.rootPt_eq d.rootPt_lc (fun σ τ => R.u (pr σ) (pr τ))
    (R.lc.comp_continuous ((pr).continuous.prodMap (pr).continuous))
    (fun σ τ ρ => ⟨_, d.main_eq τ ρ, by rw [map_mul, map_mul]; exact R.eqn ..⟩)
  refine ⟨F, fun v => ?_⟩
  obtain ⟨q, hq, hd⟩ := d.primitive v
  erw [Biext.Bridge.cost, map_eq_zero_iff _ (inv_injective v),
    P.evalOver_standard _ _ _ F _ _ hF (Biext.loc_zero hx v _) q hq
      (R.z v) (R.closed v) (fun σ τ => ⟨_, hd τ, R.charge v σ τ⟩),
    map_eq_zero_iff _ (muRep.toBr_injective ..)]
  exact map_eq_zero_iff _ ((ModuleCat.mono_iff_injective
    ((HFunctor _ _ 2).map (muRep.along n v.prolong))).mp inferInstance)

lemma anchor (a : Large A n S) :
    ∃ w : SPlace K S, Surjective ((muS K n a.supp).toCompactAt r w 2) := by
  obtain ⟨p, hp⟩ := a.nonempty
  obtain ⟨w, hw⟩ := FPlace.below_surjective ℚ K p
  rw [FPlace.below_rat] at hw
  change w.p = p at hw
  exact ⟨_, (a.cycl.bijective_toCompactAt a.supp r w (hw.symm ▸ hp)).2⟩

variable (P x)

lemma hasTotal (hx : a.obs (H1.mk x) ∈ A.sha) (hy : b.obs (H1.mk y) ∈ B.sha) :
    ∃ c, P.HasTotal (a.infl x) (b.infl y) c ∧
      (c = 0 → (a.pairing b P).cupC r (H1.mk x) d.D.classC = 0) := by
  obtain ⟨w, hw⟩ := a.anchor
  obtain ⟨l, hl⟩ := hw ((a.pairing b P).cupC r (H1.mk x) d.D.classC)
  obtain ⟨R⟩ := d.D.respond (a.pairing b P) x ((T).localIncl r w 2 l) hl.symm
  obtain ⟨F, hF⟩ := cost d R hx

  have out (v) (hne : v ≠ w.val) : F.cost v = 0 := by
    rw [hF]
    by_cases hv : v ∈ Splaces K S
    · exact (R.value ⟨v, hv⟩).trans
        (ConcreteCategory.congr_hom ((T).localIncl_proj_ne r
          (mt (congrArg Subtype.val) (Ne.symm hne)) 2) l)
    · cases v with
      | finite v => exact R.zero v hv (d.cut v hv)
      | infinite _ => exact (hv trivial).elim
  refine ⟨_, ⟨hx, hy, F,
    (Set.finite_singleton w.val).subset (fun v hv => by_contra fun he => hv (out v he)),
    finsum_eq_single _ _ out⟩, fun h => ?_⟩
  rw [hF, R.value] at h
  have : l = 0 := Eq.trans
    (ConcreteCategory.congr_hom ((T).localIncl_proj r w 2) l).symm h
  rw [← hl, this, map_zero]

end CTGlobal.Large

namespace Biext

open CTGlobal

theorem abundance : Abundance K := by
  intro A B P x y hx hy
  obtain ⟨m, hm, hx0⟩ := A.sha_torsion ⟨_, hx⟩
  obtain ⟨n, hn, hy0⟩ := B.sha_torsion ⟨_, hy⟩
  have : NeZero (m*n) := ⟨mul_ne_zero hm hn⟩
  obtain ⟨S, a, b⟩ := ((Large.eventually A (m*n)).and (Large.eventually B (m*n))).exists
  obtain ⟨X, hX⟩ := a.lift ⟨_, hx⟩ (by rw [mul_comm, mul_smul, hx0, smul_zero])
  obtain ⟨Y, hY⟩ := b.lift ⟨_, hy⟩ (by rw [mul_smul, hy0, smul_zero])
  have hY' : b.obs (H1.mk Y) ∈ B.sha := by rw [hY]; exact hy
  obtain ⟨d⟩ := b.division Y hY'
  obtain ⟨c, hc, _⟩ := Large.hasTotal P X d (by rw [hX]; exact hx) hY'
  exact ⟨c, hc.congr hX hY⟩

theorem IsDuality.divisible_impl {P : Biext A.toGS B.toGS} (h : P.IsDuality)
    (y : B.Sha) (hy : ∀ x, P.ct x y = 0) (n : ℕ) [NeZero n] :
    ∃ z, n • z = y := by
  obtain ⟨m, hm, hy0⟩ := B.sha_torsion y
  have : NeZero (n*m) := ⟨mul_ne_zero (NeZero.ne n) hm⟩
  obtain ⟨S, a, b⟩ := ((Large.eventually A (n*m)).and (Large.eventually B (n*m))).exists
  obtain ⟨Y, hY⟩ := b.lift y (by rw [mul_smul, hy0, smul_zero])
  have hY' : b.obs (H1.mk Y) ∈ B.sha := by rw [hY]; exact y.prop
  obtain ⟨d⟩ := b.division Y hY'
  have hd : d.D.classC ∈ b.group Set.univ := by
    apply a.in_group b h
    intro x hx
    cases x with | mk X =>
    obtain ⟨c, hc, he⟩ := Large.hasTotal P X d hx hY'
    apply he
    rw [← (abundance P).ct_eq hc, show (⟨_, hc.right⟩ : B.Sha) = y from Subtype.ext hY, hy]
  obtain ⟨z, hz⟩ := d.divisible hd
  exact ⟨m • z, by rw [← mul_smul]; exact Subtype.ext (hz.trans hY)⟩

end BSD.Common.Biext

end OAI.NumberTheory.BirchSwinnertonDyer
