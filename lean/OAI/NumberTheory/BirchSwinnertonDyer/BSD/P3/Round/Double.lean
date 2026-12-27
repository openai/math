module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Fair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeakMW
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Unramified

/-!
# Paying by trace

Lift a Kummer class to double precision, then descend
the lift. Manufacture the focus place so the trace has
zero localization there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open CategoryTheory Common CRep
open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

section
variable {G : Type} [Group G] [TopologicalSpace G] (M : CRep ℤ G)
    (p : Nat.Primes) (t : ℕ)

abbrev includeDouble : M.ctors (p.val ^ t) ⟶ M.ctors (p.val ^ (t+t)) :=
  (M.ctorsRaise p (show t ≤ t+t from Nat.le_add_left ..)).ab

lemma liftDouble (y : (M.ctors (p.val ^ t)).H1)
    (hy : (M.ctorsIncl _).H1 y = 0)
    (hM : Function.Surjective (fun x : M => p.val ^ t • x)) :
    ∃ z : (M.ctors (p.val ^ (t+t))).H1,
      (M.ctorsIncl _).H1 z = 0 ∧ p.val ^ t • z = (includeDouble M p t).H1 y := by
  cases y with
  | mk y =>
    rw [Hom.H1_mk,H1.mk_eq_zero_iff] at hy
    obtain ⟨x,hx⟩ := hy
    obtain ⟨b,rfl⟩ := hM x
    let z := M.coboundary b
    have e (σ) : p.val ^ t • (z σ) = y σ :=
      DFunLike.congr_fun ((map_nsmul M.coboundary _ b).symm.trans hx) σ
    have ha (σ) : z σ ∈ ntors M (p.val ^ (t+t)) := by
      rw [ntors.mem_iff,pow_add,mul_smul,e]
      exact (y σ).2
    let a : (M.ctors (p.val ^ (t+t))).Z1 := .mk
      (fun σ => ⟨z σ, ha σ⟩)
      (z.continuous.subtype_mk ha) (fun _ _ => Subtype.ext (z.mul _ _))
    refine ⟨H1.mk a, ?_, ?_⟩
    · rw [Hom.H1_mk,H1.mk_eq_zero_iff]
      exact ⟨b,rfl⟩
    · rw [← map_nsmul, Hom.H1_mk]
      exact congrArg H1.mk (Z1.ext fun σ => Subtype.ext (e σ))

end

variable (A : AV K) (p : Nat.Primes) (t : ℕ)

omit [Places K] [Places L] in
lemma double (x : (over i (stage A p t)).H1) (hx : obsOver i A p t x = 0) :
    ∃ z : (over i (stage A p (t+t))).H1,
      obsOver i A p (t+t) z = 0 ∧ obs A p (t+t) (tr i _ z) = 0 ∧
      p.val ^ t • z = ((includeDouble A.galPts p t).res (GalAbs.restrict i)).H1 x := by
  let e := h1Congr (GS.discreteTargetIso (A.galPtsRes i)
    ⟨A.galPtsRes_injective i, A.galPtsRes_surjective i (GalAbs.lift_surjective i)⟩)
  have hx' : (((over i A.galPts).ctorsIncl (p.val ^ t)).H1 x) = 0 :=
    (map_eq_zero_iff e e.injective).mp hx
  obtain ⟨z,hz,hz'⟩ := liftDouble (over i A.galPts) p t x hx' (A.kummerSES (p.val ^ t)).surjective
  refine ⟨z,(map_eq_zero_iff e e.injective).mpr hz,?_,hz'⟩
  rw [obs,tr_nat]
  exact (congrArg (tr i A.galPts) hz).trans (map_zero _)

def Muted (M : CRep ℤ (GalAbs K)) (obs : M.H1 →ₗ[ℤ] A.galPts.H1) (σ : GalAbs K) : Prop :=
  ∀ (z : M.H1), obs z = 0 → σ ∈ z.ker

omit [Places K] in
lemma eventually_muted : ∀ᶠ σ in 𝓝 1, Muted A (stage A p t) (obs A p t) σ := by
  let e := (A.galPts.ctorsAbH1 p t).symm
  have : Finite (ModPow p t (A.pts K)) := by
    unfold ModPow
    exact AddSubgroup.finiteIndex_iff_finite_quotient.mp (A.weakMW _ (NeZero.pos (p.val ^ t)))
  have h (y : (stage A p t).H1) : ∀ᶠ σ in 𝓝 1, σ ∈ y.ker :=
    y.isOpen_ker.mem_nhds y.ker.one_mem
  filter_upwards [eventually_all.mpr (fun x => h (e (A.kummerPow p t x)))] with σ hσ
  intro y hy
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨x,rfl⟩ := (A.kummerPow_exact p t y).mp hy
  exact hσ x

lemma loc_vanish (v : FPlace K)
    (h : ∀ τ, Muted A (stage A p t) (obs A p t) (v.loc τ))
    (z : (stage A p t).H1) (hz : obs A p t z = 0) : loc (pl v) _ z = 0 := by
  cases z with
  | mk z =>
    rw [loc,restH1_mk,← map_zero H1.mk]
    refine congrArg _ (Z1.ext fun τ => ?_)
    have hm := h τ _ hz
    rw [H1.ker_mk] at hm
    exact hm.2

omit [Places K] in
lemma card_stage : Nat.card (stage A p t) = (p.val ^ t) ^ (2 * A.dim) :=
  A.card_ntors (algebraMap K (AlgebraicClosure K)) _

omit [Places K] in
lemma free_stage : Nonempty (stage A p t ≃+ (Fin (2 * A.dim) → ZMod (p.val ^ t))) := by
  let π : A.Tp p →+ stage A p t := (A.galProj p t).hom.toAddMonoidHom
  let b := (Module.finBasisOfFinrankEq _ _ (A.finrank_Tp p)).equivFun
  let r : ℤ_[p] →+* ZMod (p.val ^ t) := PadicInt.toZModPow t
  let f : A.Tp p →+ (Fin (2 * A.dim) → ZMod (p.val ^ t)) :=
    AddMonoidHom.mk' (fun x i => r (b x i)) (by intro x y; ext; simp)
  have h : π.ker ≤ f.ker := by
    intro x (hx : π x = 0)
    obtain ⟨y,rfl⟩ := (Tate.apply_eq_zero_iff x t).mp (congrArg Subtype.val hx)
    change f _ = 0
    rw [map_nsmul]
    ext; simp
  let g := π.liftOfSurjective (A.galProj_surjective p t) ⟨f,h⟩
  have hg : Function.Surjective g := by
    intro y
    choose z hz using fun i => ZMod.ringHom_surjective r (y i)
    obtain ⟨x,rfl⟩ := b.surjective z
    have hx : f x = y := funext hz
    exact ⟨π x, by simpa [g]⟩
  let := Fintype.ofFinite (stage A p t)
  refine ⟨AddEquiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg,?_⟩)⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,card_stage,Nat.card_fun,
    Nat.card_fin,Nat.card_zmod]

lemma eventually_clear (x : (stage A p t).H1) :
    ∀ᶠ v in cofinite, Clear v x := by
  filter_upwards [FPlace.eventually_inertia_le x.isOpen_ker] with v hv
  rw [Clear,UR,loc,ker_restH1]
  exact fun σ hσ => hv ⟨σ,hσ,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
