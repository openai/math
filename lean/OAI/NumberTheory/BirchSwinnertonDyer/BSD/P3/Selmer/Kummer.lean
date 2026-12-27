module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Condition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Unramified
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible

/-!
# Classical Selmer group as a special case

Fix an abelian variety, a prime power p^n, and S containing
2, p, the ramified primes and the primes below bad reduction. Construct
discrete finite GalS-coefficients A[p^n] and local Kummer conditions
at places above S (and at infinity).

Use `Common.Selmer` to identify the resulting subgroup with the
classical Selmer group by inflation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Raw Common


variable {K : Type} [Field K] [NumberField K] [Places K]

structure Ready (A : AV K) (p : Nat.Primes) (S : Finset Nat.Primes) : Prop where
  two : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ S
  unram : FieldUnram ℚ K S
  mem : p ∈ S
  good (v : FPlace K) : v.p ∉ S → A.GoodAt v

namespace Ready

open Filter in
theorem eventually (A : AV K) (p : Nat.Primes) :
    ∀ᶠ S in atTop, Ready A p S := by
  obtain ⟨T, hT⟩ := exists_fieldUnram ℚ K
  have hbad := mem_cofinite.mp A.eventually_goodAt
  have hpr := hbad.image FPlace.p
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop hpr.toFinset,
    eventually_finset_mem_atTop p,
    eventually_finset_mem_atTop (⟨2, Nat.prime_two⟩ : Nat.Primes)] with S h h' hp h2
  refine ⟨h2, hT.mono h, hp, fun v hv => of_not_not fun bad => ?_⟩
  exact hv (h' (hpr.mem_toFinset.mpr ⟨v, bad, rfl⟩))

variable {A : AV K} {p : Nat.Primes} {S : Finset Nat.Primes}
variable (h : Ready A p S) (n : ℕ) (r : Ref K)
include h

lemma unram_tp : (A.TpRep p).UnramOutside S := by
  intro v hv
  exact A.unram_ρT v (h.good v hv) p (by rintro e; exact hv (e ▸ h.mem))

lemma unram_tors : (A.torsGalP p n).UnramOutside S := by
  intro v hv σ hσ
  rw [MonoidHom.mem_ker]
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := A.galProj_surjective p n x
  have ha := MonoidHom.mem_ker.mp (h.unram_tp v hv hσ)
  change _ = A.galProj p n t
  rw [← (A.galProj p n).comm, ha]
  rfl

/-- A[pⁿ] over GalS. Its inflation is definitionally A[pⁿ]. -/
abbrev tors : CRep ℤ_[p] (GalS K S) :=
  (A.torsGalP p n).descend (h.unram_tors n)

/-- The same coefficient as a finite abelian group with GalS action. -/
def coeff : FRep (GalS K S) :=
  FRep.of (h.tors n).ab

lemma admissible : Admissible S (h.coeff n).obj := by
  apply KilledBy.admissible _ ((SupportedOn.prime h.mem).pow n)
  exact fun x => ntors.smul x

def inflateIso : (h.tors n).absGal ≅ A.torsGalP p n := Iso.refl _

/-- Forget scalar comparison at all places. -/
def abLoc (w : Place K) :
    ((h.coeff n).obj.loc r w).H1 ≃+
    ((h.tors n).loc r w).H1 :=
  ((h.tors n).loc r w).abH1

/-- Local Kummer images. -/
def kummer : Condition r (h.coeff n) where
  U w := ((h.tors n).kummerPowLoc (h.inflateIso n) r w).range.toAddSubgroup.comap
    (h.abLoc n r w).toAddMonoidHom
def ab : (h.coeff n).obj.H1 ≃+ (h.tors n).H1 :=
  (h.tors n).abH1

lemma abLoc_rest (w : Place K) (x : (h.coeff n).obj.H1) :
    h.abLoc n r w ((h.coeff n).obj.restH1 (GalS.loc S r w) x) =
      (h.tors n).locH1 r w (h.ab n x) :=
  (h.tors n).abH1_rest _ _

lemma mem_sel (x : (h.coeff n).obj.H1) :
    x ∈ (h.kummer n r).sel ↔
      h.ab n x ∈ (h.tors n).selmerPow (h.inflateIso n) r := by
  rw [Condition.mem_sel, A.mem_selmerPow_av p n]
  change (∀ w : SPlace K S,
    h.abLoc n r w ((h.coeff n).obj.restH1 (GalS.loc S r w) x) ∈
      ((h.tors n).kummerPowLoc (h.inflateIso n) r w).range) ↔ _
  simp only [abLoc_rest]
  constructor
  · exact fun hw => ⟨fun v hv => hw (.finite v hv), fun v => hw (.infinite v)⟩
  · rintro ⟨hf, hi⟩ (⟨v|v, hv⟩)
    · exact hf v hv
    · exact hi v

/-- Inflation to absolute classes. -/
def inflate : (h.coeff n).obj.H1 →+ (A.torsGalP p n).H1 :=
  ((h.tors n).inflateH1 (h.inflateIso n)).toAddMonoidHom.comp
    (h.ab n).toAddMonoidHom

lemma injective_inflate : Function.Injective (h.inflate n) :=
  ((h.tors n).inflateH1_injective (h.inflateIso n)).comp (h.ab n).injective

theorem range_inflate (y : (A.torsGalP p n).H1) :
    y ∈ A.selmerPowAbs p n r ↔
      ∃ x ∈ (h.kummer n r).sel, h.inflate n x = y := by
  rw [← (h.tors n).selmerPow_map (h.inflateIso n) r h.mem h.unram_tp]
  simp only [mem_sel]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := (h.ab n).surjective z
    exact ⟨x, hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩

end Ready

/-- Classical pⁿ-Selmer group, as abelian group. The defining subgroup
of absolute H¹ is characterized by `AV.mem_selmerPowAbs_av`: localization
at every place lies in the local Kummer image. -/
abbrev classicalSel (A : AV K) (p : Nat.Primes) (n : ℕ) (r : Ref K) :
    ModuleCat ℤ := ModuleCat.of ℤ (A.selmerPowAbs p n r)

namespace Ready

variable {A : AV K} {p : Nat.Primes} {S : Finset Nat.Primes}
variable (h : Ready A p S) (n : ℕ) (r : Ref K)

def inflateSel :
    (h.kummer n r).selObj ⟶ classicalSel A p n r :=
  Condition.fromAdd <|
    ((h.inflate n).comp (h.kummer n r).sel.subtype).codRestrict
      (A.selmerPowAbs p n r)
      (fun x => (h.range_inflate n r _).mpr ⟨_, x.property, rfl⟩)

lemma inflateSel_apply (x : (h.kummer n r).selObj) :
    (h.inflateSel n r x).val = h.inflate n x.val := rfl

instance : IsIso (h.inflateSel n r) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y e
    refine Subtype.ext (h.injective_inflate n ?_)
    rw [← inflateSel_apply, ← inflateSel_apply, e]
  · intro y
    obtain ⟨x, hx, e⟩ := (h.range_inflate n r _).mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
