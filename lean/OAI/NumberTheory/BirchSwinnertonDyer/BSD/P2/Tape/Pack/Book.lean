module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pack.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# One prime at a time

Frobenius-weighted book and the sum-of-deficiencies estimate.
The book's conditions (`atom`) are viewed in the dual lattice.
Also: charge summation lemma for budgeting the prime scores
against global cost terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual Filter

namespace BSD.P2.Tape.Pack

open SharedCat H Common

variable {F : Level} {l : Nat.Primes}

section Arithmetic
open Real

lemma over (v : AbovePrime F l) : v.1.p = l :=
  v.1.below_rat.symm.trans v.2

private lemma point (h : F.Unram l) (v : AbovePrime F l) (n : ℤ) :
    v.1.frobDist ℚ n = Law.point (v.1.frobOver ℚ ^ n) := by
  classical
  have hbot : v.1.inertiaOver ℚ = ⊥ := by
    rw [← Subgroup.card_eq_one, FPlace.card_inertiaOver, ← Level.unram_iff_ramificationIdx]
    rwa [over]
  rw [FPlace.frobDist, hbot]
  ext
  simp [Law.coset_apply, Law.point_apply, inv_mul_eq_one]
  simp [eq_comm]

private lemma mass_v (v : AbovePrime F l) :
    F.mass (.finite v.1) = (Nat.card (AbovePrime F l) : ℝ)⁻¹ := by
  have h : (Place.finite v.1).below ℚ = Place.finite (ratPlace l) :=
    congrArg Place.finite v.2
  rw [Level.mass_eq_card, h]
  rw [← Nat.card_congr (Place.finiteFiberEquiv F (ratPlace l))]

private lemma term (hu : F.Unram l) {g : Profile} (hg : g.Phase F) (j : ℕ+) :
    primeBand F l j g g =
      ∑ v : AbovePrime F l, F.mass (.finite v.1) * logPeriod v.1.p *
        overlap (lift v.1) j g g := by
  rw [primeBand, expect_frobLaw, smul_eq_mul, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : F.jump v.1 j = (⟨(j : ℕ) * log l, v.1.frobOver ℚ ^ (j : ℤ)⟩ : F.Time) :=
    TimeType.ext (by simp [over, logPeriod]) rfl
  have hl := hg.level.pair (hg.level.right (lift v.1 ^ (j : ℤ))⁻¹)
  rw [point hu, Law.expect_point, over, mass_v, mul_comm (log _), overlap, hl.nu_eq]
  refine congrArg₂ _ rfl (MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_))
  change x.R * _ * _ = x.R * (g.down F x * (g.right _).down F x)
  rw [hg.level.down_right, map_inv, lift_pow, inv_inv, hj, mul_assoc]

private lemma sum_overlap {g : Profile} (hg : g.Phase F) (v : FPlace F) :
    Summable (fun j => overlap (lift v) j g g) := by
  have pos : 0 < (lift v).t := by rw [lift_t]; exact logPeriod_pos _
  obtain ⟨s⟩ := sheets (p := fun _ : Unit => g) _ pos (fun _ => hg)
  simpa using (s.score pos).summable

/-- The positive-jump score for one unramified prime is the sum of sector bills. -/
lemma sum_bill (hu : F.Unram l) {g : Profile} (hg : g.Phase F) :
    primeSum F l Set.univ g g / 2 = ∑ v : AbovePrime F l, bill v.1 g := by
  rw [primeSum_univ]
  simp_rw [← two_mul]
  rw [tsum_mul_left, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp_rw [term hu hg]
  apply HasSum.tsum_eq
  exact hasSum_sum fun v _ => (sum_overlap hg v.1).hasSum.mul_left _

end Arithmetic

variable {A : Arith}

/-- Prime score is chargeable at one reduction duration per sector. -/
def Claims (A : Arith) [Shifts A] (F : Level) (l : Nat.Primes)
    (f : Depth A → ℝ) (r : ℝ) : Prop :=
  ∃ D : AbovePrime F l → ℝ, r ≤ ∑ v, f (A.shiftAt F (.finite v.1) (D v))

lemma Claims.mono [Shifts A] {f : Depth A → ℝ} {r s : ℝ}
    (h : Claims A F l f r) (hs : s ≤ r) : Claims A F l f s :=
  let ⟨D,hD⟩ := h; ⟨D,hs.trans hD⟩

def Budget (f : Depth A → ℝ) (r : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (d : ι → Depth A),
    Pairwise (fun i j => (d i).Coprm (d j)) → ∑ i, f (d i) ≤ r

lemma sumClaims [Shifts A]
    {P : Set Nat.Primes} (f : ℝ → Depth A → ℝ) {r : ℝ} {g : P → ℝ}
    (budget : ∀ᶠ w in atTop, Budget (f w) r)
    (claims : ∀ l : P, ∀ᶠ w in atTop, Claims A F l (f w) (g l)) :
    (∑' l, g l) ≤ r := by
  suffices h : ∀ s : Finset P, ∑ l ∈ s, g l ≤ r by
    by_cases h' : Summable g
    · exact h'.tsum_le_of_sum_le h
    · simpa [tsum_eq_zero_of_not_summable h'] using h ∅
  intro s
  obtain ⟨w,hb,hc⟩ := (budget.and (eventually_all.mpr (fun l : s => claims l.1))).exists
  choose D hD using hc
  let ι := Σ l : s, AbovePrime F l.1
  let v (i : ι) := i.2.1
  have inj : Function.Injective v := by
    rintro ⟨l,x⟩ ⟨l',y⟩ h
    change x.1 = y.1 at h
    have : l = l' := Subtype.ext (Subtype.ext ((over x).symm.trans (h.symm ▸ over y)))
    subst l'
    cases Subtype.ext h; rfl
  let d (i : ι) := A.shiftAt F (.finite (v i)) (D i.1 i.2)
  refine le_trans ?_ (hb d (fun _ _ ne => A.shiftAt_finite_coprm F (inj.ne ne) _ _))
  rw [Fintype.sum_sigma, ← Finset.sum_attach]
  exact Finset.sum_le_sum fun i _ => hD i

abbrev Retained (F : Level) := {l | F.Unram l}

/-- Agreement with affine remainder at the level. -/
def Agreement (T : Tape A) (F : Level) (E : Profile → ℝ) : Prop :=
  ∀ {p : Profile}, p.Phase F → T.AffineSlot p (E p)

def atom (T : Tape A) (w : ℝ) (d : Depth A) (p : Profile) :=
  toDual (d.spec (T.kernel w p))

namespace Agreement

variable {T : Tape A} {E : Profile → ℝ} (h : Agreement T F E)
include h

variable [Shifts A] [T.Good]

lemma atom_mono {p q : Profile} (hp : p.Phase F) (hq : q.Phase F) (le : p ≤ q) (w d) :
    atom T w d p ≤ atom T w d q :=
  d.spec_mono ((h hq).rational _) ((h hp).rational _) (T.kernel_antitone _ hp.nonneg le)

lemma size_atom {p : Profile} (hp : p.Phase F)
    {w : ℝ} (hw : p.mu ≤ w) (d : Depth A) :
    size (atom T w d p) = p.mu * d.cost := by
  rw [atom,size_toDual,← colen_eq,d.colen_spec ((h hp).rational _),
    T.size_kernel _ hp.nonneg, posPart_of_nonneg (sub_nonneg.mpr hw), T.mass_obj,
    posPart_of_nonneg (hp.mu_nonneg.trans hw), sub_sub_cancel]

/-- One prime. At sufficiently large widths the joint saving takes its
due from the score. Further, any subfamily with disjoint time supports
whose union is deck-free has its atoms jointly filling the corresponding total atom.
This is how we ensure the survival needed in the mixed estimate. -/
lemma book [H.Good A]
    {ι : Type} [Fintype ι] {p : ι → Profile} {t : ι → Set ℝ}
    (hp : ∀ i, (p i).Phase F)
    (hu : F.Unram l) (sp : Spaced p (logPeriod l) t) :
    ∃ D : AbovePrime F l → ℝ, ∀ᶠ w in atTop,
      let g := ∑ i, p i
      let atV := fun v : AbovePrime F l =>
        atom T w (A.shiftAt F (.finite v.1) (D v))
      primeSum F l Set.univ g g / 2 ≤ ∑ v, saving (fun i => atV v (p i)) ∧
        ∀ v r, Clear (logPeriod l) t r →
          atV v (∑ i ∈ r, p i) = r.sup (fun i => atV v (p i)) := by
  choose D _ hD using (fun v : AbovePrime F l =>
    sector T (v := v.1) hp (by rwa [over]) (by rwa [over]))
  refine ⟨D,?_⟩
  filter_upwards [eventually_all.mpr hD, eventually_all.mpr
    (fun r : Finset ι => eventually_ge_atTop (∑ i ∈ r, p i).mu)] with w hh hw
  have hh v := hh v (fun i => (h (hp i)).rational _)
  intro g atV
  constructor
  · rw [sum_bill hu (show g.Phase F from .sum fun i _ => hp i)]
    exact Finset.sum_le_sum (fun v _ => (hh v).1)
  · intro v r hc
    have hr : (∑ i ∈ r, p i).Phase F := .sum fun i _ => hp i
    have le : r.sup (fun i => atV v (p i)) ≤ atV v (∑ i ∈ r, p i) :=
      Finset.sup_le fun i hi => h.atom_mono (hp i) hr
        (Finset.single_le_sum (fun j _ => (hp j).nonneg) hi) _ _
    symm
    refine eq_of_le_of_size_eq le (le_antisymm (size_mono le) ?_)
    unfold atV
    rw [h.size_atom hr (hw r),Profile.mu_sum,Finset.sum_mul]
    exact (hh v).2 r (by rwa [over])

end Agreement

lemma score_add {p q : Profile} (hp : p.Phase F) (hq : q.Phase F)
    (l : Nat.Primes) :
    primeSum F l Set.univ (p+q) (p+q) / 2 =
    primeSum F l Set.univ p p / 2 + primeSum F l Set.univ p q +
      primeSum F l Set.univ q q / 2 := by
  have e := fun {r : Profile} (hr : r.Phase F) =>
    primeSum_add_left F l Set.univ hp.compact hq.compact hr.compact
  rw [e (hp.add hq), primeSum_comm F l _ p (p+q), primeSum_comm F l _ q (p+q),
    e hp,e hq,primeSum_comm F l _ q p]
  ring

end BSD.P2.Tape.Pack

end OAI.NumberTheory.BirchSwinnertonDyer
