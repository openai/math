module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Kummer


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open Common Filter Function Topology
open scoped Nat

namespace Song

open CRep
variable [Palette] {p : Nat.Primes}
    {K : Type} [Field K] [CharZero K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "β" g:max => Units.val (beta p (rest g))
local notation "O" => Gauss ℤ_[p]
local notation "drop" => gRed p
local notation "T" => P4.MatRep.toCRep (refE.cof.over p e)
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)
local notation "extPts" => refE.extend K Ka
local notation "alp" => alpha ℤ_[p]

omit [Palette] in
lemma gal_e (g : G) (x) : g (e x) = e (rest g x) :=
  (GalAbs.restrict_apply e.toRatAlgHom g x).symm

variable (p e) in
omit [Palette] in
lemma cyc_rest (g : G) : cyc ℚ p (rest g) = cyc K p g :=
  (cyc_restrict p g _ e (gal_e g)).symm

variable (p e)

/-- Local realization of the CM torsion coordinates. -/
def note (n : ℕ) : O →+ refE.pts Ka :=
  (refE.mapPts e.toRatAlgHom).comp ((tor _).comp (drop n).toAddMonoidHom)

lemma note_def (n : ℕ) (a : O) :
    note p e n a = refE.mapPts e.toRatAlgHom (tor _ (drop n a)) := by rfl

lemma note_inj (n : ℕ) {a b : O} :
    note p e n a = note p e n b ↔ drop n a = drop n b := by
  rw [note_def, note_def, (refE.mapPts_injective _).eq_iff,
      (tor_injective (NeZero.ne _)).eq_iff]

lemma note_range (n : ℕ) (P : refE.pts Ka) :
    (∃ a, note p e n a = P) ↔ (p.val ^ n) • P = 0 := by
  have hn : p.val ^ n ≠ 0 := NeZero.ne _
  constructor
  · rintro ⟨a,rfl⟩
    rw [note_def, ← map_nsmul, smul_tor, map_zero]
  · intro h
    obtain ⟨Q,rfl⟩ := lift_division hn e.toRatAlgHom 0 P (by rw [h, map_zero])
    rw [← map_nsmul, ← map_zero (refE.mapPts e.toRatAlgHom), (refE.mapPts_injective _).eq_iff] at h
    obtain ⟨a,rfl⟩ := (tor_range hn Q).mpr h
    obtain ⟨b,rfl⟩ := gRed_surjective p n a
    exact ⟨b,note_def ..⟩

lemma smul_note {k m n : ℕ} (h : k + m = n) (a : O) :
    (p.val ^ k) • note p e n a = note p e m a := by
  subst n
  rw [note_def, ← map_nsmul, tor_drop (pow_add _ _ _) (NeZero.ne _), gMod_red, note_def]

lemma gal_note {g : G} (hg : rest g ∈ gSub) (n : ℕ) (a : O) :
    gal g • note p e n a = note p e n (β g * a) := by
  rw [note_def]
  refine Eq.trans (refE.mapPts_galRestrict e.toRatAlgHom g _).symm ?_
  rw [gal_tor (NeZero.ne _), skew_pos hg,
      note_def, map_mul (drop n), gRed_beta]

lemma alp_act {g : G} (hg : rest g ∈ gSub) (v : T) :
    alp ((T).ρ g v) = β g * alp v :=
  (alpha_act p (rest g) v).trans (by rw [skew_pos hg])

variable {p e}

lemma note_kummer {P : refE.pts K} {z : (T).Z1}
    (hz : refE.kummerCofZ p e P = H1.mk z) (h : ℕ) :
    ∃ q : refE.pts Ka, (p.val^h) • q = extPts P ∧
      ∀ g : G, note p e h (alp (z g)) = gal g • q - q := by
  obtain ⟨q,hq,hz'⟩ := ((refE.kummerCofZ_eq_mk_iff ..).mp hz).proj h
  exact ⟨q, hq, fun g => by rw [note_def, ← tate_eval]; exact hz' g⟩

variable (p e)

lemma cm_note (n : ℕ) (z : Gauss ℤ) (v : O) :
    cmEt e.toRatAlgHom z (note p e n v) = note p e n (gCast _ z * v) := by
  rw [note_def, cmEt_mapPts, cm_tor, note_def, map_mul (drop n), gRed_cast]

lemma cmEt_gal {g : G} (hg : rest g ∈ gSub) (z : Gauss ℤ) (P : refE.pts Ka) :
    gal g • cmEt e.toRatAlgHom z P = cmEt e.toRatAlgHom z (gal g • P) := by
  refine (map_cmEt_gal _ (gal g).toAlgHom e.toRatAlgHom (rest g) (gal_e g) ..).trans ?_
  rw [skew_pos hg]; rfl

lemma kummer_in (H : AddSubgroup (refE.pts Ka)) (hh : ∀ x ∈ H, ∃ y ∈ H, p.val • y = x)
    (P : refE.pts K) (hx : extPts P ∈ H) :
    ∃ z : (T).Z1, refE.kummerCofZ p e P = H1.mk z ∧
      ∀ n, ∃ q ∈ H, (p.val^n) • q = extPts P ∧
        ∀ g : G, note p e n (alp (z g)) = gal g • q - q := by
  have surj : Function.Surjective (fun y : H => p.val • y) := by
    intro x
    obtain ⟨y,hy,e⟩ := hh x x.prop
    exact ⟨⟨y,hy⟩, Subtype.ext e⟩
  obtain ⟨s,hs,hp⟩ := Tate.division_sequence surj ⟨_,hx⟩
  let t (n) : refE.pts Ka := s n
  have h0 : t 0 = extPts P := congrArg Subtype.val hs
  have ht (n) : p.val • t (n+1) = t n := congrArg Subtype.val (hp n)
  obtain ⟨z,hz⟩ := (refE.toGS.bc (algebraMap ℚ K)).exists_kummer_cocycle p P t h0 ht
  obtain ⟨z,rfl⟩ := (z1Congr (refE.tpCofIsoOver p e.toRatAlgHom)).surjective z
  refine ⟨z, (refE.kummerCofZ_eq_mk_iff ..).mpr ⟨t,h0,ht,hz⟩, fun n =>
    ⟨t n,(s n).prop,?_, fun g => by rw [note_def, ← tate_eval]; exact hz g n⟩⟩
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ,mul_smul,ht,ih]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
