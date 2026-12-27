module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel.Divide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# The reduction kernel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace BowModel
open CategoryTheory IsLocalRing
open scoped LocalNorm LocalIntAlgebra

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
local notation "L" => AlgebraicClosure K
local notation "R" => LocalInt K
local notation "O" => LocalInt L
local notation "a" => algebraMap R O
local notation "b" => algebraMap K L

variable {A : AV K} (h : A.Good)
local notation "G" => A.localNeron.scheme

variable (K) in
lemma coe_square : (algebraMap O L).comp a = (b).comp (algebraMap R K) := rfl

variable (A) in
def shed : (G).pt a →+ A.pts L :=
  (A.localNeron.generic.app b).comp ((G).map _ (coe_square K))

include h in
theorem shed_bijective : Function.Bijective (shed A) :=
  have := h.proper
  (GS.isoPt (asIso A.localNeron.generic) b).bijective.comp
    ((G).map_bijective_valuation (coe_square K))

@[no_expose] def cast : A.pts L ≃+ (G).pt a :=
  (AddEquiv.ofBijective _ (shed_bijective h)).symm

lemma shed_cast (x) : shed A (cast h x) = x := by
  exact (AddEquiv.ofBijective _ (shed_bijective h)).apply_symm_apply x

def fog : AddSubgroup (A.pts L) :=
  (((G).map (residue O) (g := (residue O).comp a) rfl).comp
    (cast h).toAddMonoidHom).ker

lemma mem_fog (x) : x ∈ fog h ↔ (G).map (residue O) rfl (cast h x) = 0 := Iff.rfl

lemma div_fog {x} (hx : x ∈ fog h) {n : ℕ} (hn : 0 < n) :
    ∃ y ∈ fog h, n • y = x := by
  have := h.proper
  have := GS.IsAV.of_iso (asIso A.localNeron.generic)
  have : ((G).bc (residue R)).IsAV := h.isAV
  obtain ⟨z,hz1,hz2⟩ := lift K G (GS.IsAV.finiteHeight _) (GS.IsAV.finiteHeight _) hn L
    (cast h x) ((mem_fog ..).mp hx)
  obtain ⟨y,rfl⟩ := (cast h).surjective z
  exact ⟨y, (mem_fog ..).mpr hz2, (cast h).injective (by rw [map_nsmul,hz1])⟩

lemma tors_fog {x} (hx : x ∈ fog h) {n : ℕ} (hn : IsUnit (n : R))
    (ht : n • x = 0) : x = 0 := by
  apply (cast h).injective
  refine (G).nsmul_ext_residue n (by simpa using hn.map a) ?_ ?_
  · rw [map_zero,map_zero]; exact (mem_fog ..).mp hx
  · rw [← map_nsmul,ht,map_zero,smul_zero]

lemma map_fog {x} (hx : x ∈ fog h) (u : A.toGS ⟶ A.toGS) :
    u.app b x ∈ fog h := by
  let v := GS.neronMap R u
  have hu := GS.extends_neronMap R u
  have hv (y : (G).pt a) : shed A (v.app a y) = u.app b (shed A y) :=
    (congrArg (A.localNeron.generic.app b)
      (v.naturality _ (coe_square K) y).symm).trans
      congr($(hu).app b ((G).map _ (coe_square K) y))
  have e : cast h (u.app b x) = v.app a (cast h x) :=
    (shed_bijective h).1 (by rw [shed_cast,hv,shed_cast])
  rw [mem_fog,e,← v.naturality,(mem_fog ..).mp hx,map_zero]

private abbrev gi (g : GalAbs K) := LocalInt.map g.toRingHom g.norm_apply

private lemma commutes (g : GalAbs K) : (gi g).comp a = a :=
  RingHom.ext fun x => Subtype.ext (g.commutes x)

private lemma cast_gal (g : GalAbs K) (x : A.pts L) :
    cast h (g • x) = (G).map _ (commutes g) (cast h x) := by
  apply (shed_bijective h).1
  conv_lhs =>
    rw [shed_cast,← shed_cast h x]
  let m := A.localNeron.generic
  exact (m.naturality _ g.toAlgHom.comp_algebraMap ((G).map _ (coe_square K) _)).symm.trans
    (congrArg _ (((G).map_map ..).trans ((G).map_map _ (commutes g) _ (coe_square K) _).symm))

lemma gal_fog {x} (hx : x ∈ fog h) (g : GalAbs K) : g • x ∈ fog h := by
  let i := ResidueField.map (gi g)
  have hi : i.comp ((residue O).comp a) = (residue O).comp a := by
    rw [← RingHom.comp_assoc, ResidueField.map_comp_residue, RingHom.comp_assoc, commutes]
  rw [mem_fog, cast_gal,(G).map_map]
  exact ((G).map_map_eq (hj := hi) (hi := rfl) (ResidueField.map_comp_residue _) _).symm.trans
    ((congrArg _ ((mem_fog ..).mp hx)).trans (map_zero _))

lemma inertia_fog (x : A.pts L) {g : GalAbs K} (hg : g ∈ localInertia K) :
    g • x - x ∈ fog h := by
  have : (residue O).comp (gi g) = residue O :=
    RingHom.ext fun s => LocalInt.residue_eq.mpr (hg s s.prop)
  rw [mem_fog,map_sub,cast_gal,map_sub, sub_eq_zero]
  exact (G).map_map_eq this _

private lemma cast_base (x : (G).pt (.id R)) :
    cast h (A.extend K L (A.localNeron.points x)) = (G).map a rfl x := by
  apply (shed_bijective h).1
  rw [shed_cast]
  exact (A.localNeron.generic.naturality (f:= .id K) b rfl ((G).map (algebraMap R K) rfl x)).symm.trans
    (congrArg _ (((G).map_map (algebraMap R K) rfl b rfl _).trans
      ((G).map_map a rfl _ (coe_square K) x).symm))

private lemma finite_level {T : Type} [CommRing T] [IsLocalRing T]
    (i : O →+* T) (hi : RingHom.ker (i.comp a) ≠ ⊥) (x : A.pts K) :
    ∃ n : ℕ, 0 < n ∧ n • (G).map i rfl (cast h (A.extend K L x)) = 0 := by
  obtain ⟨x,rfl⟩ := A.localNeron_spec.bijective_points.2 x
  let j := i.comp a
  let I := RingHom.ker j
  have : Finite (R ⧸ I) := LocalInt.finite_quotient hi
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top j)
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let y := (G).map (Ideal.Quotient.mk I) rfl x
  refine ⟨_,addOrderOf_pos y,?_⟩
  erw [cast_base,(G).map_map]
  erw [show (G).map (i.comp a) rfl x = (G).map (g := i.comp a) (RingHom.kerLift j) rfl y from
    ((G).map_map (Ideal.Quotient.mk I) rfl j.kerLift rfl x).symm]
  erw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]

variable (p : Primes) [NormedAlgebra ℚ_[p] K]

variable (K) in
lemma prime_unit (n : ℕ) (hn : ¬ p.val ∣ n) : IsUnit (n : R) := by
  rw [LocalInt.isUnit_iff]
  change ‖algebraMap R K n‖ = _
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr (p.prop.coprime_iff_not_dvd.mpr hn)

include p in
lemma exists_mem_fog (x : A.pts K) :
    ∃ n : ℕ, 0 < n ∧ A.extend K L (n • x) ∈ fog h := by
  have kp : RingHom.ker ((residue O).comp a) ≠ ⊥ := by
    have hi : ((residue O).comp a) p.val = 0 := by
      rw [RingHom.comp_apply, map_natCast, LocalInt.residue_eq_zero]
      change ‖algebraMap O L p.val‖ < _
      rw [map_natCast, ← map_natCast b, norm_algebraMap',
        ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
      exact Padic.norm_p_lt_one
    intro hz
    exact (Nat.cast_ne_zero.mpr p.prop.ne_zero) (hz.le hi)
  obtain ⟨n,hn,he⟩ := finite_level h (residue O) kp x
  exact ⟨n,hn, by rw [mem_fog,map_nsmul,map_nsmul,map_nsmul,he]⟩

lemma eventually_zero {T : Type} [CommRing T] [IsLocalRing T]
    (i : O →+* T) [IsLocalHom i] (hi : RingHom.ker (i.comp a) ≠ ⊥)
    (x : A.pts K) (hx : A.extend K L x ∈ fog h) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (G).map i rfl (cast h ((p.val ^ n) • A.extend K L x)) = 0 := by
  obtain ⟨m,hm,e⟩ := finite_level h i hi x
  obtain ⟨k,l,hl,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p.val p.prop.ne_one
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  apply (G).nsmul_ext_residue l (by simpa using (prime_unit K p l hl).map (i.comp a))
  · have c : (ResidueField.map i).comp ((residue O).comp a) =
        (residue T).comp (i.comp a) := by
      rw [← RingHom.comp_assoc,ResidueField.map_comp_residue,RingHom.comp_assoc]
    rw [map_zero,(G).map_map]
    rw [← (G).map_map_eq (hi := rfl) (hj := c) (ResidueField.map_comp_residue _)]
    rw [(mem_fog ..).mp ((fog h).nsmul_mem hx _),map_zero]
  · obtain ⟨j,rfl⟩ : ∃ j, n = j + k := ⟨_,(Nat.sub_add_cancel hn).symm⟩
    rw [smul_zero,map_nsmul,map_nsmul,smul_comm,pow_add,mul_smul,← mul_smul (p.val ^ k),e,smul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel
