module

public import OAI.NumberTheory.Langlands.AEB.API
public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.ArchAdmissibility
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.SphericalLine
import OAI.NumberTheory.Langlands.AEB.Hilb.Cartan
import OAI.NumberTheory.Langlands.AEB.Hilb.Infinitesimal
import OAI.NumberTheory.Langlands.AEB.Hilb.Skeleton
import OAI.NumberTheory.Langlands.AEB.Rapid.Density
import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
import OAI.NumberTheory.Langlands.HilbRep.KFinite.KFiniteAction
import OAI.NumberTheory.Langlands.HilbRep.Schur

/-!
# The Harish-Chandra module of an irreducible unitary

Skeleton for an arena + commands; integrate infinitesimal intertwining on
the K-finite smooth core; lifted vectors and levelwise representation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Hilb
open Filter Topology MGL
open scoped InnerProductSpace

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
  (π σ : HilbDual (MGL n (Adele F))) {K : Subgroup (ArchGL n F)}

lemma standard (hk : MaxCompact K) : Standard K :=
  standard_of_maximal _ hk.compact hk.max

abbrev V (K : Subgroup (ArchGL n F)) := fin K π.rep

abbrev ι (K : Subgroup (ArchGL n F)) : V π K →ₗ[ℂ] π.rep :=
  π.rep.aVal.toLinearMap.comp (V π K).subtype

lemma warm (x : V π K) : Warm π.rep K (ι π K x) := ⟨x.2, x.1.2⟩

lemma rt_mem (g) (hg : arch g ∈ K) {x} (hx : x ∈ V π K) : π.rep.aρ g x ∈ V π K := by
  change π.rep.arch.KFinite _ (π.rep.aVal _)
  rw [π.rep.aVal_aρ]
  exact kFinite_rt hg hx

lemma lie_mem (X) {x} (hx : x ∈ V π K) : π.rep.adρ X x ∈ V π K := by
  change π.rep.arch.KFinite _ (π.rep.arch.sVal (π.rep.adρ X x).1)
  rw [π.rep.val_adρ]
  exact HilbRep.KFinite.dρ (v := x.1) hx X

lemma stable : Stable (step K π.rep) (V π K) := by
  rintro (⟨g, hg⟩ | ⟨X⟩) x hx
  · exact rt_mem π g hg hx
  · exact lie_mem π X hx

def op : Cmd K → Module.End ℂ (V π K)
  | .rt g hg => (π.rep.aρ g).toLinearMap.restrict (fun _ => rt_mem π g hg)
  | .lie X => (π.rep.adρ X).toLinearMap.restrict (fun _ => lie_mem π X)

lemma step_eq (i) (x : V π K) : step K π.rep i x.1 = (op π i x).1 := by cases i <;> rfl

lemma val_rt (g) (hg : arch g ∈ K) (x : V π K) :
    ι π K (op π (.rt g hg) x) = π.rep.ρ g (ι π K x) := π.rep.aVal_aρ g _

lemma val_lie (X) (x : V π K) :
    ι π K (op π (.lie X) x) = π.rep.arch.sVal (π.rep.arch.dρ X x.1.1) :=
  congrArg π.rep.arch.sVal (π.rep.val_adρ X x.1)

lemma uni : π.rep.arch.Unitary := π.unitary.comp _ _

def adj : Cmd K → Cmd K
  | .rt g h => .rt g⁻¹ (by rw [map_inv]; exact K.inv_mem h)
  | .lie X => .lie (-X)

lemma inner_op (i) (x y : V π K) :
    ⟪ι π K (op π i x), ι π K y⟫_ℂ = ⟪ι π K x, ι π K (op π (adj i) y)⟫_ℂ := by
  cases i with
  | rt =>
    rw [adj, val_rt, val_rt]
    exact π.unitary.inner_left ..
  | lie X =>
    rw [adj, val_lie, val_lie, HilbRep.dρ_neg, neg_apply, map_neg,
      inner_neg_right]
    exact skew (uni π) _ _ y.1.1

abbrev up (K : Subgroup (ArchGL n F)) (m) (g : arena K m) : Cmd K :=
  .rt g.1 g.2.1

variable [HaveAutoApprox]

lemma dense (hk : MaxCompact K) : DenseRange (ι π K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk.compact
  apply (Rapid.dense π.rep K).mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

def body (K : Subgroup (ArchGL n F)) : Set π.rep.arch.Smooth :=
  Set.range (fun x : V π K => x.1.1)

lemma core (hk : MaxCompact K) : Core π.rep.arch (body π K) where
  dense := by
    apply (dense π hk).mono
    rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  mem g := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hk.compact
    rintro _ ⟨x, rfl⟩
    rw [← π.rep.val_aρ_ofArch]
    have h : Set.MapsTo Subtype.val (V π K : Set π.rep.ASmooth) (body π K) :=
      fun _ hx => ⟨⟨_, hx⟩, rfl⟩
    exact h.closure continuous_subtype_val (Rapid.dense_smooth π.rep K _)

lemma intertwines (hk : MaxCompact K)
    (T : V π K →ₗ[ℂ] V σ K) (h : ∀ i x, T (op π i x) = op σ i (T x))
    (L : π.rep →L[ℂ] σ.rep) (e : ∀ x, L (ι π K x) = ι σ K (T x)) :
    π.rep.Intertwines σ.rep L := by
  have rt (g) (hg : arch g ∈ K) (x) : L (π.rep.ρ g x) = σ.rep.ρ g (L x) := by
    refine (dense π hk).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
    rw [← val_rt _ g hg, e, e, h, val_rt]
  obtain ⟨H, ho, iff⟩ := intertwine_open (core π hk) (core σ hk) (uni σ) L (by
    rintro X _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← val_lie]
    change ⟪L (ι π K _), _⟫_ℂ = -⟪L (ι π K x), _⟫_ℂ
    rw [e, e, h, val_lie]
    exact skew (uni σ) _ _ _)
  have le : K ≤ H := fun g hg =>
    (iff g).mpr (rt (ofArch g) (by rwa [arch_ofArch]))
  intro g x
  rw [split g, π.rep.ρ_mul, σ.rep.ρ_mul, rt _ (by rw [arch_coe_finGL]; exact K.one_mem)]
  congr 1
  exact (iff _).mp ((standard hk).generation H le ho (arch g)) x

variable [HasFlath] [HasArchAdmissibility] [HasNonarchAdmissibility] [HasSphericalLine]

def skeleton (hk : MaxCompact K) {m} (hm : 0 < m) :
    Skeleton (up K m) adj (π.rep.res (arena K m)) (V π K) where
  ι := ι π K
  op := op π
  inj _ _ e := Subtype.ext (π.rep.aVal_injective e)
  dense := dense π hk
  unitary := π.unitary.res _
  finite x := (warm π x).finite _
  corner x := (warm π x).corner (standard hk) hm
  step g x := val_rt π _ g.2.1 x
  inner := inner_op π

lemma sk_simple (hk : MaxCompact K) : (skeleton π hk Nat.one_pos).Simple := by
  apply Skeleton.simple
  intro T h L e
  obtain ⟨c, rfl⟩ :=
    (intertwines π π hk T h L e).exists_scalar π.unitary π.irred
  exact ⟨c, fun _ => rfl⟩

lemma extend (hk : MaxCompact K) (e : V π K ≃ₗ[ℂ] V σ K)
    (he : Respects (step K π.rep) (step K σ.rep) e) :
    ∃ T : π.rep →L[ℂ] σ.rep, π.rep.Intertwines σ.rep T ∧
      ∀ x, T (ι π K x) = ι σ K (e x) := by
  have hw : (skeleton π hk Nat.one_pos).Link (skeleton σ hk Nat.one_pos) e :=
    fun i x => Subtype.ext (((step_eq σ i _).symm.trans (he i x _ (step_eq π i x))).symm)
  obtain ⟨L, hL⟩ := Skeleton.extend _ _ (sk_simple π hk) _ hw
  exact ⟨L, intertwines π σ hk _ hw L hL, hL⟩

lemma simple (hk : MaxCompact K) : Simple (step K π.rep) (V π K) where
  stable := stable π
  ne h := by
    have := π.irred.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : π.rep)
    refine hx ((dense π hk).induction_on x (isClosed_eq continuous_id continuous_const) ?_)
    intro y
    have : y = 0 := Subtype.ext (show y.val ∈ (⊥ : Submodule ℂ _) from h ▸ y.property)
    rw [this, map_zero]
  eq_of {W} le st hne := by
    have n : W.comap (V π K).subtype = ⊤ := by
      apply sk_simple π hk
      · intro i x hx
        change (op π i x).val ∈ W
        rw [← step_eq]
        exact st i hx
      intro e
      apply hne
      refine bot_unique fun x hx => ?_
      have : (⟨x, le hx⟩ : V π K) = 0 := by
        rw [← Submodule.mem_bot ℂ, ← e]
        exact hx
      exact congrArg Subtype.val this
    refine le.antisymm fun x hx => ?_
    change (⟨x, hx⟩ : V π K) ∈ W.comap (V π K).subtype
    rw [n]; trivial

lemma lift_warm (hk : MaxCompact K) (x : π.rep) (hx : Warm π.rep K x) :
    x ∈ LinearMap.range (ι π K) := by
  let P := skeleton π hk Nat.one_pos
  have h := (hx.corner (standard hk) Nat.one_pos).project P.unitary P.stable
    (by rintro _ ⟨y, rfl⟩; exact P.finite y)
  rw [Submodule.starProjection_eq_self_iff.mpr (P.dense x)] at h
  exact h

public theorem haveHC : HaveHC n F where
  std := by
    have : stdK n F = cartan := Subgroup.ext fun g => mem_cartan.symm
    rw [this]
    exact ⟨compact_cartan, maximal_cartan⟩
  conjugate := standard
  skew π X v w := by
    change ⟪π.rep.arch.sVal (π.rep.adρ X v).1, _⟫_ℂ =
      -⟪_, π.rep.arch.sVal (π.rep.adρ X w).1⟫_ℂ
    rw [π.rep.val_adρ, π.rep.val_adρ]
    exact skew (uni π) ..
  dense hk π := dense π hk
  lift hk π x hf hl := by
    obtain ⟨y, hy⟩ := lift_warm π hk x ⟨hf, hl⟩
    exact ⟨y.1, y.2, hy⟩
  simple hk π := simple π hk
  extend hk π σ := extend π σ hk
  represent {K} hk π l hcont hfin hlev := by
    let f (k : K) := l.comp (π.rep.aρ (ofArch k.val)).toLinearMap
    let U := Submodule.span ℂ (Set.range f)
    have : Module.Finite ℂ U := Module.Finite.iff_fg.mpr hfin
    let test := U.subtype.flip.comp (V π K).subtype
    obtain ⟨m, hm, fix⟩ := (basis_finLevel n F).eventually_iff.mp hlev
    let P := skeleton π hk hm
    obtain ⟨w, hw⟩ := Corner.represent P.unitary P.inj P.stable P.finite P.corner
      (l.comp (V π K).subtype) test (by
        intro x hx g y e
        have hy : y.1 = π.rep.aρ g.1 x.1 := π.rep.aVal_injective
          (e.trans (π.rep.aVal_aρ _ _).symm)
        change l y.1 = 0
        rw [hy, split g.1, π.rep.aρ_mul, fix (show MGL.finite g.1 ∈ finLevel n F m from g.2.2)]
        let k : K := ⟨_, g.2.1⟩
        exact LinearMap.congr_fun hx ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩)
    refine ⟨w.1, w.2, fun x => ?_⟩
    obtain ⟨a, ha, h⟩ := π.rep.exists_level x
    let : CompactSpace K := isCompact_iff_compactSpace.mp hk.compact
    let r (y : π.rep.aLevel a) := ⟪π.rep.aVal w.1, π.rep.aVal y.1⟫_ℂ
    have cont : Continuous r :=
      continuous_const.inner (π.rep.aVal.continuous.comp continuous_subtype_val)
    exact closure_minimal (fun y hy => hw ⟨y.1, hy⟩)
      (isClosed_eq (hcont a ha) cont) (Rapid.dense_level π.rep K ha ⟨x, h⟩)

end OAI.NumberTheory.Langlands.AEB.Hilb
