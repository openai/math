module

public import OAI.NumberTheory.Langlands.Plaque.Calibration
import OAI.NumberTheory.Langlands.Plaque.Cal.CalibrationDonor
import OAI.NumberTheory.Langlands.LocalFieldBase
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Calibration for mark geometry

Take as donor the marking group times the away-level group, with
the latter of volume one. The level compact at the donor prime pulls
back to the prescribed compact in the marking group. The general
donor law applies directly. This proves calibration assuming the
finite volume theorem.
-/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Cal

open MeasureTheory.Langlands

open MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "T" => Multiplicative ℝ

section Principal

variable {p : Nat.Primes} {b : ℕ}

public lemma level_at (hb : ¬ p.val ∣ b) (v : FinPlace F) (hp : v.p = p) :
    levelAt n b v.toPlace = maxK n v.Comp := by
  subst p
  have norm := norm_natCast_one_of_coprime v.Comp
    (v.norm_p.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)))
    (v.p.property.coprime_iff_not_dvd.mpr hb)
  rw [← levelAt_one_finite]
  exact SetLike.ext fun g => by rw [mem_levelAt,mem_levelAt,norm,Nat.cast_one,norm_one]

public lemma max_level {g : G} (hg : g ∈ levelK n F b) :
    primePart p g ∈ AtPrime.maxK n F p :=
  (Subgroup.mem_pi _).mpr fun v _ =>
    levelAt_le_maxK v.1.toPlace (mem_levelK.mp hg _)

public lemma level_insert (hb : ¬ p.val ∣ b) {x} (hx : x ∈ AtPrime.maxK n F p) :
    insertPrime x ∈ levelK n F b := by
  rw [mem_levelK]
  intro v
  rw [eval_insertPrime]
  cases v with
  | infinite => exact Subgroup.one_mem _
  | finite v =>
    rw [factorsPrime]
    split
    · rename_i h
      rw [level_at hb v h]
      exact (Subgroup.mem_pi _).mp hx ⟨v,h⟩ trivial
    · exact Subgroup.one_mem _

public lemma _root_.OAI.NumberTheory.Langlands.MGL.primeOK_levelK (hb : ¬ p.val ∣ b) :
    PrimeOK (levelK n F b) p where
  toLevelOK := levelOK_levelK (fun e => hb (by rw [e]; exact dvd_zero _))
  max := max_level
  insert := level_insert hb

end Principal

variable {p : Nat.Primes} {b : Subgroup (MGL n (Adele F))}

local notation "V" => awayK n F p b

private lemma away_level (v : V) : v.val ∈ b := v.property.1

private lemma away_prime (v : V) : primePart p v.val = 1 := v.property.2

private lemma compact_away (hb : LevelOK b) : CompactSpace V := by
  have c : IsClosed {x : G | primePart p x = 1} :=
    isClosed_eq (continuous_primePart p) continuous_const
  exact isCompact_iff_compactSpace.mp (hb.compact.inter_right c)

local instance : SecondCountableTopology V :=
  (show IsInducing (fun v : V => v.val) from ⟨rfl⟩).secondCountableTopology

local instance [CompactSpace V] : IsProbabilityMeasure (awayProb n F p b) := by
  rw [awayProb,dite_eq_left (inferInstance : CompactSpace V)]
  infer_instance

local instance [CompactSpace V] : (awayProb n F p b).IsHaarMeasure := by
  rw [awayProb,dite_eq_left (inferInstance : CompactSpace V)]
  infer_instance

variable {J : Type} [Group J] (j : J →* AtPrime n F p)

private def convey (b : Subgroup (MGL n (Adele F))) (j : J →* AtPrime n F p) :
    J × awayK n F p b →* G where
  toFun z := insertPrime (j z.1) * z.2.val
  map_one' := by simp
  map_mul' z w := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,Subgroup.coe_mul,mul_assoc]
    rw [(insertPrime_commute (j w.1) (away_prime z.2)).left_comm]

private lemma convey_prime (x : J) (v : V) :
    primePart p (convey b j (x,v)) = j x := by
  change primePart p (insertPrime (j x) * v.val) = _
  rw [map_mul,primePart_insertPrime,away_prime,mul_one]

private lemma donor [TopologicalSpace J] (hj : IsHomeomorph j) (hb : PrimeOK b p) :
    Donor b (convey b j) where
  level := hb.toLevelOK
  inj := by
    rintro ⟨x,v⟩ ⟨y,w⟩ eq
    have k := congrArg (primePart p) eq
    rw [convey_prime,convey_prime] at k
    obtain rfl := hj.injective k
    change insertPrime (j x) * v.val = insertPrime (j x) * w.val at eq
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  continuous := (continuous_insertPrime.comp (hj.continuous.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)
  arch_one z := by
    change arch (insertPrime (j z.1) * z.2.val) = _
    rw [map_mul,arch_insertPrime,level_arch hb.toLevelOK (away_level z.2),one_mul]
  contains := by
    intro g hg
    obtain ⟨x,hx⟩ := hj.surjective (primePart p g)
    have m := hb.insert (show j x ∈ AtPrime.maxK n F p from hx.symm ▸ hb.max hg)
    have w : (insertPrime (j x))⁻¹ * g ∈ V :=
      ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ m) hg, by
        change primePart p _ = 1
        rw [map_mul,map_inv,primePart_insertPrime,hx,inv_mul_cancel]⟩
    exact ⟨(x,⟨_,w⟩), mul_inv_cancel_left _ _⟩

variable [MeasurableSpace J] (vol : Measure J)

private lemma donor_norm (hb : PrimeOK b p)
    (hnorm : vol (j ⁻¹' (AtPrime.maxK n F p : Set _)) = 1) :
    vol.prod (awayProb n F p b) (convey b j ⁻¹' (b : Set G)) = 1 := by
  have eq : convey b j ⁻¹' (b : Set G) =
      (j ⁻¹' (AtPrime.maxK n F p : Set _)) ×ˢ univ := by
    ext ⟨x,v⟩
    change convey b j (x,v) ∈ b ↔ j x ∈ AtPrime.maxK n F p ∧ True
    constructor
    · intro h
      refine ⟨?_, trivial⟩
      rw [← convey_prime j x v]
      exact hb.max h
    · exact fun h => Subgroup.mul_mem _ (hb.insert h.1) (away_level v)
  have : CompactSpace V := compact_away hb.toLevelOK
  rw [eq,prod_prod,hnorm,measure_univ,one_mul]

local notation "M" => markGeo n F p b vol

private lemma view (d : AutoSpace n F) (u : Offset n F) (x : J) (v : V) :
    letI := markAction j
    (M).view d (u,x,v) = (Offset.adel u * (insertPrime (j x) * v.val))⁻¹ • d := by
  change v.val⁻¹ • ((insertPrime (j x))⁻¹ • ((Offset.adel u)⁻¹ • d)) = _
  rw [mul_inv_rev,mul_inv_rev,mul_smul,mul_smul]

variable [NeZero n]

private lemma free_degree (hb : LevelOK b) (d : AutoSpace n F) (hj : Function.Injective j)
    (x : J) (hx : logDet (insertPrime (j x)) = 1) (v : V) :
    letI := markAction j
    (M).view d (1,x,v) = d → x = 1 := by
  let := markAction j
  intro h
  rw [view j vol,map_one,one_mul] at h
  have e := free_arch d _
    (by rw [map_mul,hx,degree_level hb (away_level v),one_mul])
    (by rw [map_mul,arch_insertPrime,level_arch hb (away_level v),one_mul]) h
  apply hj
  rw [← convey_prime j x v]
  change convey b j (x,v) = 1 at e
  rw [e,map_one,map_one]

private lemma free_offset (hb : LevelOK b) (d : AutoSpace n F) (u : Offset n F) (v : V) :
    letI := markAction j
    (M).view d (u,1,v) = d → u = 1 ∧ v = 1 := by
  let := markAction j
  intro h
  rw [view j vol,map_one,map_one,one_mul] at h
  have e : primePart p (Offset.adel u * v.val) = 1 := by
    rw [map_mul,away_prime,mul_one]
    exact primePart_ofArch _ _
  obtain ⟨w,hw⟩ := FinPlace.p_surjective (K := F) p
  have g := free_eval w.toPlace d _
    (by rw [map_mul,degree_offset,degree_level hb (away_level v),one_mul])
    (congrFun e ⟨w,hw⟩) h
  have a := congrArg arch g
  rw [map_mul,arch_adel,level_arch hb (away_level v),mul_one,map_one] at a
  have u1 : u = 1 := Subtype.ext a
  rw [u1,map_one,one_mul] at g
  exact ⟨u1,Subtype.ext g⟩

variable [TopologicalSpace J] [BorelSpace J] [IsTopologicalGroup J]

private lemma ok [HasFiniteVolume] (hj : IsHomeomorph j) [vol.IsHaarMeasure]
    (hnorm : vol (j ⁻¹' (AtPrime.maxK n F p : Set _)) = 1) (hb : PrimeOK b p) :
    letI := markAction j
    (M).OK := by
  let := markAction j
  have := hj.isEmbedding.t2Space
  have := hj.isEmbedding.isInducing.secondCountableTopology
  have := hj.isClosedEmbedding.locallyCompactSpace
  have : CompactSpace V := compact_away hb.toLevelOK
  have h := donor j hj hb
  have : Unimodular J := by
    have := h.frame_unimod
    constructor
    intro x
    have e := Unimodular.mod_eq_one ((1 : Offset n F),x,(1 : V))
    rwa [modularCharacter_prod,modularCharacter_prod,map_one,map_one,one_mul,mul_one] at e
  have := Measure.prod.instIsHaarMeasure vol (awayProb n F p b)
  have eq : (M).view = orbit h.frame :=
    funext fun d => funext fun z => view j vol d z.1 z.2.1 z.2.2
  exact {
    topGroup := (inferInstance : IsTopologicalGroup V)
    compact := (inferInstance : CompactSpace V)
    t2 := (inferInstance : T2Space V)
    countable := (inferInstance : SecondCountableTopology V)
    borel := (inferInstance : BorelSpace V)
    prob := mark_prob
    haar := (inferInstance : IsHaarMeasureForMapOrZero (Offset.Haar n F b))
    ν_right a := mapOrZero_eq_self_iff.mpr
      ⟨by fun_prop, (offset_right ..).map_mul_right_eq_self a⟩
    vol_haar := (inferInstance : IsHaarMeasureForMapOrZero vol)
    vol_right a := mapOrZero_eq_self_iff.mpr
      ⟨by fun_prop, (Unimodular.right vol).map_mul_right_eq_self a⟩
    noise_prob := (inferInstance : IsProbabilityMeasure (awayProb n F p b))
    noise_haar := (inferInstance : (awayProb n F p b).IsHaarMeasure)
    shift_one d := by simp [markGeo]
    blur_one d := by
      change (1:G)⁻¹ • d = d
      rw [inv_one,one_smul]
    act := by
      rw [eq]
      change ∀ d (z w : Offset n F × J × V),
        orbit h.frame (orbit h.frame d z) w = orbit h.frame d (z * w)
      intro d z w
      simp only [orbit,map_mul,mul_inv_rev,mul_smul]
    continuous := by
      rw [eq]
      exact (h.frame_continuous.comp continuous_snd).inv.smul continuous_fst
    invariant z := by
      rw [eq]
      exact mark_invariant _
    openMap d := by
      rw [eq]
      exact orbit_open h.thick_emb d
    chart d := by
      rw [eq]
      exact h.chart d
    calibration d := by
      have : SFinite (M).noiseMass := (inferInstance : SFinite (awayProb n F p b))
      have : SFinite (M).vol := (inferInstance : SFinite vol)
      rw [Plaque.Geo.frameMass_eq_prod, eq]
      intro U m inj
      exact h.calibration _ (donor_norm j vol hb hnorm) d m inj
    free_offset := free_offset j vol hb.toLevelOK
    free_compact := fun K k d x hx => free_degree j vol hb.toLevelOK d hj.injective x
      (degree_compact (insertPrime.comp j) (continuous_insertPrime.comp hj.continuous) k hx)
  }

end OAI.NumberTheory.Langlands.Plaque.Cal

namespace OAI.NumberTheory.Langlands.Plaque

/-- Calibration via finite volume. -/
public theorem calibration_of_volume [HasFiniteVolume] : Calibration where
  offset_calibrated n F _ _ _ b := Cal.offset_calibrated n F b
  offset_right := Cal.offset_right
  ok_markGeo j hj vol _ hnorm _ hb := Cal.ok j vol hj hnorm hb
  free_det j hj vol _ hb d := Cal.free_degree j vol hb d hj

end OAI.NumberTheory.Langlands.Plaque
