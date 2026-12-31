module

public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.AutRealization
public import OAI.NumberTheory.Langlands.AutoFamily.AutoModel
public import OAI.NumberTheory.Langlands.RS.Automorphic
public import OAI.NumberTheory.Langlands.RS.AutoFactorization.AutoFactorAPI
public import OAI.NumberTheory.Langlands.RS.Balance
public import OAI.NumberTheory.Langlands.RS.CuspGenericity.CuspGenericAPI
public import OAI.NumberTheory.Langlands.Spectral
import OAI.NumberTheory.Langlands.FlathSmooth
import OAI.NumberTheory.Langlands.AutCentral
import OAI.NumberTheory.Langlands.FlathBasic

/-!
# Pure packets

From an automorphic realization and Flath data, produce a packet indexed by
smooth local vectors, suitable for Whittaker factorization.
-/

public section
noncomputable section

open Function Filter

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

namespace RS

variable (F) in
class LevelRegular : Prop where
  levels {n : ℕ} [NeZero n] (π : HilbDual (MGL n (Adele F)))
      (x : π.rep.ASmooth) : ∃ m, m ≠ 0 ∧ x ∈ π.rep.aLevel m
  continuous {n : ℕ} [NeZero n] {π : HilbDual (MGL n (Adele F))}
      (r : AutoRealization π.rep) {m} (hm : m ≠ 0) :
      Continuous fun p : π.rep.aLevel m × MGL n (Adele F) => r.form p.1 p.2

end RS

namespace AutoFamily

variable (A : AutoFamily F n)

@[expose] def values (x : A.toFamily.Vec) : A.Vectors :=
  fun v => A.fiberVal v (x v)

lemma values_mem (x) (v) : A.values x v ∈ (A v).rep.localSmooth :=
  A.fiberVal_mem _ _

lemma exists_values {y} (h : ∀ v, y v ∈ (A v).rep.localSmooth) :
    ∃ x, A.values x = y := by
  choose x hx using fun v => A.range_fiberVal v ▸ h v
  exact ⟨x, funext hx⟩

lemma values_update [DecidableEq (Place F)] (x) (v) (y) :
    A.values (update x v y) = update (A.values x) v (A.fiberVal v y) := by
  funext w
  by_cases h : w = v
  · subst w
    simp [values]
  simp [values, h]

end AutoFamily

namespace FlathData
open RS
variable {π : HilbDual (MGL n (Adele F))} (d : FlathData π)

/-- Local pure tuples as automorphic smooth vectors. -/
def vector (x : π.loc.toFamily.Vec) : π.rep.ASmooth :=
  (d.pure_mem_aVal (π.loc.values_mem x)).choose

lemma val_vector (x) : π.rep.aVal (d.vector x) = d.pure (π.loc.values x) :=
  (d.pure_mem_aVal (π.loc.values_mem x)).choose_spec

lemma vector_act (g) (x) :
    d.vector (π.loc.toFamily.act g x) = π.rep.aρ g (d.vector x) := by
  apply π.rep.aVal_injective
  rw [val_vector, π.rep.aVal_aρ, val_vector, d.ρ_pure]
  exact congrArg d.pure (funext fun v => π.loc.fiberVal_act v _ _)

lemma good_of_vector_ne {x} (h : d.vector x ≠ 0) :
    d.Good (π.loc.values x) := by
  by_contra hn
  apply h
  apply π.rep.aVal_injective
  rw [map_zero, val_vector, d.pure_bad hn]

lemma exists_vector_ne : ∃ x, d.vector x ≠ 0 := by
  obtain ⟨y, _, hy, _, hn⟩ := d.exists_good_smooth
  obtain ⟨x, rfl⟩ := π.loc.exists_values hy
  exact ⟨x, fun he => hn (by rw [← val_vector, he, map_zero])⟩

lemma vacuum {x} (h : d.Good (π.loc.values x)) :
    π.loc.toFamily.IsVacuum x := by
  filter_upwards [h, d.eventually_base] with v hv he g hg
  apply π.loc.fiberVal_injective
  rw [π.loc.fiberVal_act]
  change (π.loc v).rep.ρ _ (π.loc.values x v) = π.loc.values x v
  rw [hv]
  exact he g hg

section
variable [DecidableEq (Place F)]

lemma vector_add (x) (v) (y z) :
    d.vector (update x v (y + z)) =
      d.vector (update x v y) + d.vector (update x v z) := by
  apply π.rep.aVal_injective
  rw [map_add]
  simp only [val_vector, AutoFamily.values_update, map_add]
  exact d.pure.map_update_add ..

lemma vector_smul (x) (v) (c : ℂ) (y) :
    d.vector (update x v (c • y)) = c • d.vector (update x v y) := by
  apply π.rep.aVal_injective
  rw [map_smul]
  simp only [val_vector, AutoFamily.values_update, map_smul]
  exact d.pure.map_update_smul ..

end

variable [NeZero n] [LevelRegular F] (r : AutoRealization π.rep)

lemma vector_continuous [DecidableEq (Place F)] (x) (v) :
    Continuous fun p : (π.loc.toFamily v).V × MGL n (Adele F) =>
      r.form (d.vector (update x v p.1)) p.2 := by
  cases v with
  | infinite v =>
    obtain ⟨m, hm, L, hL⟩ := d.exists_pure_update_aLevel (LevelRegular.levels π)
      (π.loc.values_mem x) v
    have he (y) : d.vector (update x (.infinite v) y) = (L y).val := by
      apply π.rep.aVal_injective
      rw [val_vector, AutoFamily.values_update]
      exact (hL y).symm
    simp only [he]
    have h : Continuous fun p : (π.loc.toFamily (.infinite v)).V × MGL n (Adele F) =>
        (L p.1, p.2) :=
      (L.continuous.comp continuous_fst).prodMk continuous_snd
    have hh := (LevelRegular.continuous (π := π) r hm).comp h
    exact hh
  | finite v =>
    let : DiscreteTopology (π.loc.toFamily (.finite v)).V := SmRep.fiber_discrete _
    apply continuous_prod_of_discrete_left.mpr
    intro y
    obtain ⟨m, hm, hy⟩ := LevelRegular.levels π (d.vector (update x (.finite v) y))
    have hh := (LevelRegular.continuous (π := π) r hm).comp
      ((continuous_const (y := ⟨_,hy⟩)).prodMk continuous_id)
    exact hh

def packet : Automorphic π.loc.toFamily where
  toFun x := r.form (d.vector x)
  rational x := r.rational _
  equivariant x g h := by rw [vector_act, r.form_mul]
  add x v y z g := by rw [vector_add, map_add]; rfl
  smul x v c y g := by rw [vector_smul, map_smul]; rfl
  continuous_update := d.vector_continuous r

lemma packet_apply (x) : d.packet r x = r.form (d.vector x) := by rfl

lemma packet_restricted {x} (h : d.Good (π.loc.values x)) :
    (d.packet r).Restricted x := by
  intro y g hn
  have hy : d.Good (π.loc.values y) := d.good_of_vector_ne (by
    intro he
    apply hn
    rw [packet_apply, he, map_zero]
    rfl)
  filter_upwards [h, hy] with v h₁ h₂
  exact π.loc.fiberVal_injective v (h₂.trans h₁.symm)

end FlathData
end OAI.NumberTheory.Langlands
end
end

/-!
# Factorization and cusp packets
-/

public section

open Filter

namespace OAI.NumberTheory.Langlands.RS

open Analysis.Langlands

open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

namespace Realization.WhFactors

variable {π : AutoFamily F n}
  {W : Realization π.toFamily} {ψ : AddCharacter (Adele F)}
  {x : π.toFamily.Vec}

theorem generic (l : W.WhFactors ψ.loc x) (h : ∀ v, ψ.loc v ≠ 1) :
    π.Generic := by
  intro v
  cases v with
  | finite v =>
    apply (HilbRep.generic_nonarch _).mpr
    refine ⟨_, h (.finite v), fun e => l.ne (.finite v) ?_⟩
    exact ContinuousLinearMap.coe_injective ((Submodule.mem_bot ℂ).mp
      (e.le (SmRep.isWh_iff.mp (l.isWh (.finite v)))))
  | infinite v =>
    apply (HilbRep.generic_arch _).mpr
    refine ⟨_, h (.infinite v), fun e => l.ne (.infinite v) ?_⟩
    exact (Submodule.mem_bot ℂ).mp (e.le (HilbRep.isWh_arch_iff.mp (l.isWh (.infinite v))))

lemma autoFactors (l : W.WhFactors ψ.loc x)
    (h : ∀ v, ψ.loc v ≠ 1) (hn : W x ≠ 0) :
    AutoFactors ψ π (π.values x) (W x) (l.coeff x) l.c := by
  have hw : Factored (W x) (l.coeff x) l.c := l.factored x (.of_forall fun _ => rfl)
  refine ⟨l.generic h, hw, ?_, l.c_ne, l.wh_coeff x, ?_, ?_⟩
  · intro v hv
    apply hn
    funext g
    change W x g = 0
    rw [hw.eq, finprod_eq_zero _ v (by rw [hv]; rfl)
        (eventually_cofinite.mp (hw.eventually g)), mul_zero]
  · intro v
    refine ⟨_, SmRep.isWh_iff.mp (l.isWh (.finite v)),
      fun e => l.ne _ (ContinuousLinearMap.coe_injective e), ?_⟩
    intro y hy
    have e : y = x (.finite v) := by
      apply π.fiberVal_injective (.finite v)
      exact hy
    rw [e]
    exact fun _ => rfl
  · intro v
    refine ⟨_, HilbRep.isWh_arch_iff.mp (l.isWh (.infinite v)),
      l.ne (.infinite v), ?_⟩
    intro y hy
    have e : y = x (.infinite v) := by
      apply π.fiberVal_injective (.infinite v)
      exact hy
    rw [e]
    exact fun _ => rfl

end Realization.WhFactors

variable (F) in
@[expose]
def UniquePacket : Prop := ∀ {n} (π : AutoFamily F n), π.toFamily.UniqueWh

theorem autoFactorization [HaveMirabolic F] [LevelRegular F]
    (hu : UniquePacket F)
    (hne : ∀ ψ : AddCharacter (Adele F), ψ.IsGlobal → ∀ v, ψ.loc v ≠ 1) :
    AutoFactorization F where
  factor {n} _ {ψ} {π} hψ d {y} hy {t} ht {r} hn := by
    obtain ⟨x, rfl⟩ := π.loc.exists_values hy
    have he : t = d.vector x := π.rep.aVal_injective (ht.trans (d.val_vector x).symm)
    subst t
    rw [← d.packet_apply, ← Automorphic.wh_apply] at hn ⊢
    have hx : d.Good (π.loc.values x) := by
      apply d.good_of_vector_ne
      intro e
      apply (d.packet r).ne_of_wh hn
      rw [d.packet_apply, e, map_zero]
    obtain ⟨l⟩ := (d.packet r).factors hψ (d.packet_restricted r hx) (d.vacuum hx)
      ⟨_, hn⟩ (fun v => hu _ v _ (hne ψ hψ v))
    exact ⟨_, _, l.autoFactors (hne ψ hψ) hn⟩


variable (F) in
@[expose]
def GoodWh : Prop :=
  ∀ {n} [NeZero n] (π : UCusp F n) (r : CuspRealization π.rep)
    (t) (ψ : AddCharacter (Adele F)), ψ.IsGlobal →
    IsGoodWhittaker ψ (whittakerCoeff ψ (r.form t))

lemma split_cusp (π : UCusp F n) (r : CuspRealization π.rep) :
    ∃ c : ℂ, c.re = 0 ∧ ∀ x, SplitEigen c (r.form x) := by
  refine ⟨π.central.param / n, by simp [Complex.div_natCast_re, π.re_central_param], ?_⟩
  intro x t g
  have hx : π.rep.aρ (split n F t) x =
      Complex.exp (π.central.param / n * t.toAdd) • x := by
    apply π.rep.aVal_injective
    rw [map_smul, π.rep.aVal_aρ]
    change π.rep.ρ (scalar _ (splitUnit n F t)) _ = _
    rw [π.ρ_scalar, π.central_splitUnit, ← coe_cpowHom_exp]
    rfl
  rw [(split_commute ..).eq, r.form_mul, hx, map_smul]
  rfl

variable [NeZero n] [LevelRegular F]

lemma cusp_bounded [CuspDecay] (π : UCusp F n) (r : CuspRealization π.rep) (t) :
    BddAbove (Set.range fun g => ‖r.form t g‖) := by
  obtain ⟨m, hm, ht⟩ := LevelRegular.levels π.base t
  obtain ⟨_, _, _, h⟩ := r.cusp_bound π.base.unitary r.cusp (Nat.pos_of_ne_zero hm)
  exact ⟨_, Set.forall_mem_range.mpr (h t ht)⟩

variable [HaveMirabolic F]

lemma exists_cusp_wh
    (π : UCusp F n) (d : FlathData π.base) (r : CuspRealization π.rep)
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal) :
    ∃ x, d.Good (π.loc.values x) ∧
      whittakerCoeff ψ (d.packet r.toAutoRealization x) 1 ≠ 0 := by
  obtain ⟨x, hx⟩ := d.exists_vector_ne
  let p := d.packet r.toAutoRealization
  have hu (y) : IsCuspidal (p y) := by
    rw [d.packet_apply]
    exact r.cusp _
  have hn : p x ≠ 0 := by
    rw [d.packet_apply, ← map_zero r.form]
    exact fun e => hx (r.form_injective e)
  have hwh := HaveMirabolic.coeff_ne_zero (NeZero.pos n) hψ
    (p.continuous x) (p.rational x) (hu x) hn
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hwh
  let y := π.loc.toFamily.act g x
  have hy : p.wh ψ y 1 ≠ 0 := by
    rw [← (p.wh ψ).equivariant, one_mul]
    exact hg
  refine ⟨y, d.good_of_vector_ne fun e => ?_, hy⟩
  have hv : p y ≠ 0 := p.ne_of_wh fun h => hy (congrFun h 1)
  rw [d.packet_apply, e, map_zero] at hv
  exact hv rfl

theorem cuspGenericity [HasFlath] [HaveCuspRealization] [AutoFactorization F]
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal) :
    CuspGenericity F where
  generic hn π := by
    have := NeZero.of_pos hn
    obtain ⟨d⟩ := HasFlath.data π.base
    obtain ⟨r⟩ := π.exists_realization
    obtain ⟨x, _, hx⟩ := exists_cusp_wh π d r hψ
    rw [d.packet_apply] at hx
    obtain ⟨_,_,h⟩ := AutoFactorization.factor hψ d (π.loc.values_mem x)
      (d.val_vector x) (r := r.toAutoRealization) (fun e => hx (congrFun e 1))
    exact h.generic

variable [CuspDecay]

private lemma cusp_packet (hw : GoodWh F)
    (π : UCusp F n) (d : FlathData π.base) (r : CuspRealization π.rep)
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal) :
    ∃ c, (d.packet r.toAutoRealization).Cusp ψ c ∧ ∀ x, SplitEigen c (r.form x) := by
  obtain ⟨c, hc, he⟩ := split_cusp π r
  obtain ⟨x, hx', hx⟩ := exists_cusp_wh π d r hψ
  let p := d.packet r.toAutoRealization
  have hu (y) : IsCuspidal (p y) := by
    rw [d.packet_apply]
    exact r.cusp _
  have hwh : whittakerCoeff ψ (p x) ≠ 0 := fun e => hx (congrFun e 1)
  refine ⟨c, ⟨⟨?_, ?_, ⟨_, d.vacuum hx', d.packet_restricted _ hx'⟩, ⟨x, hwh⟩⟩,
    hu, ?_, hc⟩, he⟩
  · intro y
    refine ⟨p.continuous _, p.rational _, ?_⟩
    obtain ⟨C, hC⟩ := cusp_bounded π r (d.vector y)
    refine ⟨0, max C 1, lt_of_lt_of_le one_pos (le_max_right ..), fun g => ?_⟩
    rw [d.packet_apply, pow_zero, mul_one]
    exact (hC ⟨g,rfl⟩).trans (le_max_left ..)
  · intro y
    rw [d.packet_apply]
    exact he _
  · intro y
    rw [d.packet_apply]
    exact hw π r _ ψ hψ

theorem buildPackets [HasFlath] [HaveCuspRealization]
    (hu : UniquePacket F) (hw : GoodWh F) :
    CuspPackets F where
  spherical π := Place.eventually_iff_finite.mp π.base.eventually_loc_spherical
  wh π := hu π.loc
  packet π _ hψ := by
    obtain ⟨d⟩ := HasFlath.data π.base
    obtain ⟨r⟩ := π.exists_realization
    obtain ⟨c,hc,he⟩ := cusp_packet hw _ d r hψ
    exact ⟨_, c, hc, r, fun x => ⟨_,d.packet_apply _ x⟩, he⟩

end OAI.NumberTheory.Langlands.RS
