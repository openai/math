module

public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Split
public import OAI.NumberTheory.Langlands.SelmerGeometric
public import OAI.NumberTheory.Langlands.BlochKato.Theater.Showing
public import OAI.NumberTheory.Langlands.BlochKato.Producers
public import OAI.NumberTheory.Langlands.BlochKato.SW.NoProjection.Endpoint
public import OAI.NumberTheory.Langlands.FRep.Spectrum
public import OAI.NumberTheory.Langlands.PolygonMore
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.LocalWDExtension
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.SelmerRestriction

/-!
# The splitting reduction

To show vanishing of geometric extension classes of nonnegative weights:

1. By dévissage and finite extension, reduce to a coefficient that's
   simple nontrivial after every finite extension (or the unit).
2. For the unit use P7, via Hodge–Tate weights. In the main case use
   movie production, screening, and energy.

We also deduce the extension splitting result that does not require
finite ramification, using the unramified criterion from
`LocalWDExtension`.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open WeightMonodromy

open FRep Function _root_.Filter

variable [PeriodRings]

section Reduce

variable [GeoAPI] [BK.Geo]
  {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]
  {X : FRep (QpBar p) (AbsGal F)}

omit [GeoAPI] in
private theorem van (hX : X.Geometric)
    (h : ∀ c : X.Z1, c.extension.Geometric → X.mkH1 c = 0) :
    X.geomExt = ⊥ := by
  apply le_bot_iff.mp
  intro x
  induction x using H1.inductionOn with
  | mk c =>
    rw [c.mkH1_mem_geomExt hX]
    exact h c

@[expose] public def Res : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [NumberField F]
    {L : Type} [Field L] [NumberField L]
    {X : FRep (QpBar p) (AbsGal F)},
    X.Geometric → ∀ e : ClosureHom F L, (X.galRes e).Geometric

omit [GeoAPI] in
private theorem of_res (res : Res) (hX : X.Geometric)
    {L : Type} [Field L] [NumberField L] (e : ClosureHom F L)
    (h : (X.galRes e).geomExt = ⊥) : X.geomExt = ⊥ := by
  apply van hX
  intro c hc
  have inj : Injective (X.galResH1 e) :=
    X.injective_resH1 _ e.galMap.continuous
  apply inj
  rw [map_zero, galResH1_mkH1]
  have hc' := ((X.galResZ1 e c).mkH1_mem_geomExt (res hX e)).mpr (res hc e)
  rwa [h, Submodule.mem_bot] at hc'

private theorem composite (hX : X.Geometric)
    {ι : QpBar p ≃+* ℂ} (w : X.WeightsIn ι (Set.Ici 0)) (ns : ¬ X.Simple)
    (ih : ∀ Y : FRep (QpBar p) (AbsGal F), Y.dim < X.dim →
      Y.Geometric → Y.WeightsIn ι (Set.Ici 0) → Y.geomExt = ⊥) :
    X.geomExt = ⊥ := by
  by_cases d : 0 < X.dim
  · rw [simple_iff] at ns
    push Not at ns
    obtain ⟨S,b,t⟩ := ns d
    obtain ⟨_,_,e⟩ := X.ses_sub_quot S
    exact e.geomExt_eq_bot hX
      (ih _ (X.dim_sub_lt t) (hX.sub S) (w.sub S))
      (ih _ (X.dim_quot_lt b) (hX.quot S) (w.quot S))
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp
      (mt X.dim_pos_iff.mpr d)
    exact van hX fun _ _ => (mkH1_eq_zero _).mpr ⟨0,fun _ => Subsingleton.elim _ _⟩

variable [LocalWDData] [HodgeMoreAPI]

private theorem unit (hX : X.Geometric) (one : X.Iso 1) : X.geomExt = ⊥ := by
  apply van hX
  intro c hc
  have ht : c.extension.HTRange 0 0 := by
    intro τ i
    rw [c.shortExact.ses.ht hc, one.ht, ht_one]
    simp
  have fin := ((HodgeMoreAPI.image hc).finite 0).mp ht
  rw [neg_zero, tate_zero] at fin
  have triv (g x) : X.ρ g x = x := by
    obtain ⟨e⟩ := one
    exact e.injective (e.comm _ _)
  refine (mkH1_eq_zero _).mpr ⟨0, fun g => ?_⟩
  rw [triv, sub_self]
  by_contra ne
  have pow (n : ℕ) : c (g^n) = (n : QpBar p) • c g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, c.map_mul, triv, ih, Nat.cast_succ, add_smul, one_smul]
  have inj : Injective (fun n : ℕ => c.extension.ρ (g^n)) := by
    intro n m e
    have eq := LinearMap.congr_fun e (0,1)
    simp only [Z1.extension_action, triv, one_smul, zero_add, pow] at eq
    apply Nat.cast_injective (R := QpBar p)
    exact smul_left_injective _ ne (congrArg Prod.fst eq)
  exact Set.infinite_range_of_injective inj (fin.subset (Set.range_comp_subset_range ..))

end Reduce

variable [LocalWDData] [GeoAPI] [BK.Geo]

public theorem nv [HodgeMoreAPI] [GeoWeightPurity]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {O : Origins K} {S : Roll K}
    (res : Res) (produce : SWProducer K) (showing : Theater.Showing O S)
    (no : SW.NoProjection) :
    NonnegativeVanishing where
  vanishing := by
    intro F _ _ p _ X ι hX w
    induction dn : X.dim using Nat.strong_induction_on generalizing F with
    | h n ih =>
      apply van hX
      intro c hc
      by_contra ne
      have good {L : Type} [Field L] [NumberField L] (e : ClosureHom F L) :
          (X.galRes e).Simple ∧ ¬ (X.galRes e).Iso 1 := by
        have ext : X.geomExt ≠ ⊥ := by
          intro z
          have h := (c.mkH1_mem_geomExt hX).mpr hc
          rw [z, Submodule.mem_bot] at h
          exact ne h
        have non := mt (of_res res hX e) ext
        refine ⟨?_,mt (unit (res hX e)) non⟩
        by_contra ns
        refine non (composite (res hX e) (w.galRes hX.finitelyRamified e) ns ?_)
        intro Y lt hY wY
        exact ih _ (lt.trans_eq dn) hY wY rfl
      have sx : X.Simple := by
        simpa only [galRes_id] using (good (ClosureHom.id F)).1
      obtain ⟨j,wj⟩ := hX.simple_weight sx ι
      obtain ⟨B,sw,prod,-⟩ :=
        produce O hX wj (w.mem wj sx.dim_pos) (@good) c hc ne
      obtain ⟨R,project,-,split⟩ := showing sw.toSound prod 1 zero_lt_one
      have : NeZero X.dim := ⟨sx.dim_pos.ne'⟩
      exact no sw project split

open WeilDegree

public theorem split [LocalWDTheory] [NonnegativeVanishing] : WeightSplitting := by
  apply splitting
  intro F _ _ p _ X Y ι i proj e hX wt cy ly
  have fr : Y.FinitelyRamified := by
    filter_upwards [hX.eventually_good, wt] with v gv wv
    obtain ⟨f,frob,d⟩ := LocalWeil.exists_lift_na (AbsGal.gFrob v.Comp) (-1) (by simp)
    change deg f = -1 at d
    have ev : SES (X.loc v) (Y.loc v) 1 := e.ses.galRes v.loc
    apply ev.unramified_of_not_mem_roots
      (hX.loc v).isContinuous (ly v).isContinuous
      (by rw [v.resChar_comp]; exact gv.1) gv.2 f
    rw [d, frob, zpow_neg, zpow_one]
    intro root
    obtain ⟨j,hj,eq⟩ := wv _ root
    change 0 ≤ j at hj
    rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast] at eq
    have ge := Real.one_le_rpow
      (by exact_mod_cast v.one_lt_q.le : 1 ≤ (v.q : ℝ))
      (by positivity : 0 ≤ (j : ℝ) / 2)
    rw [← eq] at ge
    have gt := one_lt_q (W := LocalWeil v.Comp)
    exact (not_lt_of_ge ge) (inv_lt_one_of_one_lt₀ (by exact_mod_cast gt))
  obtain ⟨y,hy⟩ := e.pushH0_surjective ⟨cy,fr,ly⟩ (NonnegativeVanishing.vanishing hX wt)
    ⟨(1 : QpBar p), fun _ => rfl⟩
  have hy' : proj y.val = (1 : QpBar p) := congrArg Subtype.val hy
  refine ⟨Y.homOne.symm y, fun c => ?_⟩
  rw [homOne_symm_apply, map_smul, hy']
  exact @mul_one (QpBar p) _ (c : QpBar p)

end OAI.NumberTheory.Langlands.BlochKato.Mixed
