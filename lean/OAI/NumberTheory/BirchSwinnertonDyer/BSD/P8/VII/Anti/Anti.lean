module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExtResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ValLift

/-!
# Anti-invariants, ramified character and no residual two torsion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open CategoryTheory Function Common IsLocalRing
open scoped LocalNorm

namespace Anti

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

local notation "Ω" => AlgebraicClosure F
local notation "R" => LocalInt F
local notation "S" => LocalInt Ω
local notation "κ" => LocalRes Ω

variable {A : AV F}
local notation "N" => A.localNeron.scheme

variable (g : A.Good)

lemma tower : (algebraMap S Ω).comp (algebraMap R S) =
    (algebraMap F Ω).comp (algebraMap R F) := by ext; rfl

/-- Viewing OΩ-points as geometric points. -/
def up (A : AV F) : A.localNeron.scheme.pts S →+ A.galPts :=
  (A.localNeron.generic.onPts Ω).comp (A.localNeron.scheme.map _ tower)

include g in
lemma bij : Bijective (up A) := by
  have := g.proper
  exact (GS.isoPt (asIso A.localNeron.generic) _).bijective.comp
    ((N).map_bijective_valuation tower)

def ext : A.galPts ≃+ (N).pts S :=
  (AddEquiv.ofBijective _ (bij g)).symm

local notation "ρ" => RingHom.comp (residue S) (algebraMap R S)

def red : A.galPts →+ (N).pt ρ :=
  ((N).map (residue S) rfl).comp (ext g).toAddMonoidHom

private lemma red_action (σ : GalAbs F) :
    ∃ τ : (N).pt ρ →+ (N).pt ρ,
      (σ ∈ localInertia F → ∀ w, τ w = w) ∧
      ∀ x, red g (A.galPts.ρ σ x) = τ (red g x) := by
  let s := MulSemiringAction.toAlgEquiv R S σ
  let si := s.toAlgHom.toRingHom
  have si_a : si.comp (algebraMap R S) = algebraMap R S := RingHom.ext s.commutes
  let k := (residueGal F σ).toAlgHom.toRingHom
  have kk : k.comp (residue S) = (residue S).comp si := by ext; rfl
  have k_a : k.comp ρ = ρ := by rw [← RingHom.comp_assoc, kk, RingHom.comp_assoc, si_a]
  refine ⟨(N).map k k_a, fun hs w => ?_, fun x => ?_⟩
  · rw [← ker_residueGal] at hs
    have h : k = RingHom.id κ := RingHom.ext fun x => DFunLike.congr_fun
      (show residueGal F σ = 1 from hs) x
    exact ((N).map_congr (hj := rfl) h w).trans ((N).map_id w)
  have he : ext g (A.galPts.ρ σ x) = (N).map si si_a (ext g x) := by
    refine (ext g).symm.injective ?_
    rw [AddEquiv.symm_apply_apply]
    obtain ⟨y, rfl⟩ := (ext g).symm.surjective x
    rw [AddEquiv.apply_symm_apply]
    let r := σ.toAlgHom.toRingHom
    have r_f : r.comp (algebraMap F Ω) = algebraMap F Ω := RingHom.ext σ.commutes
    have r_a : r.comp ((algebraMap F Ω).comp (algebraMap R F)) = _ :=
      (RingHom.comp_assoc ..).symm.trans
        (congrArg (fun t => RingHom.comp t (algebraMap R F)) r_f)
    refine (A.localNeron.generic.naturality r r_f ((N).map _ tower y)).symm.trans
      (congrArg (A.localNeron.generic.app (algebraMap F Ω)) ?_)
    change (N).map r r_a _ = (N).map _ tower ((N).map si si_a y)
    rw [GS.map_map, GS.map_map]
    exact (N).map_congr (RingHom.ext fun _ => rfl) _
  change (N).map (residue S) rfl (ext g _) = (N).map k k_a ((N).map (residue S) rfl _)
  rw [he, GS.map_map, GS.map_map]
  exact (N).map_congr kk.symm _

private lemma div (n : ℕ) (hn : (n : LocalRes F) ≠ 0)
    (x : A.galPts) (z : (N).pt ρ) (h : red g x = n • z) :
    ∃! y, n • y = x ∧ red g y = z := by
  have nu : IsUnit (n : R) := (residue_ne_zero_iff_isUnit _).mp (by rw [map_natCast]; exact hn)
  let f := (GS.forgetSpace R).map (n • 𝟙 (N))
  have : AlgebraicGeometry.Etale f.scheme.left := (N).nsmul_etale _ nu
  obtain ⟨t, a, b⟩ := f.val_lift Ω (f := algebraMap R S) (residue S) rfl (ext g x) z h
  obtain ⟨y, rfl⟩ := (ext g).surjective t
  have yx : n • y = x := (ext g).injective ((map_nsmul _ n y).trans a)
  refine ⟨y, ⟨yx, b⟩, fun w hw => ?_⟩
  refine (ext g).injective ((N).nsmul_ext_residue n ?_ (hw.2.trans b.symm) ?_)
  · simpa using nu.map (algebraMap R S)
  rw [← map_nsmul, ← map_nsmul, hw.1, yx]

variable (odd : ((2 : ℕ) : LocalRes F) ≠ 0)
variable (hush : ∀ x : A.pts F, (2 : ℕ) • x = 0 → x = 0)

include odd hush

lemma red_zero (x : A.galPts) (h : ∀ σ, A.galPts.ρ σ x = x ∨ A.galPts.ρ σ x = -x)
    (hr : ∃ σ ∈ localInertia F, A.galPts.ρ σ x = -x) : red g x = 0 := by
  -- Negative inertia gives two-torsion reduction.
  have hx : - red g x = red g x := by
    obtain ⟨σ, hs, e⟩ := hr
    obtain ⟨τ, a, b⟩ := red_action g σ
    rw [← map_neg, ← e, b, a hs]
  -- It lifts uniquely to two-torsion.
  have d := div g 2 odd 0 (red g x) (by rw [map_zero, two_smul]; exact
    ((congrArg (· + red g x) hx.symm).trans (neg_add_cancel _)).symm)
  obtain ⟨y, hy⟩ := d.exists
  -- This torsion point must be rational.
  have fix (σ) : A.galPts.ρ σ y = y := by
    refine d.unique ⟨by rw [← map_nsmul, hy.1, map_zero], ?_⟩ hy
    obtain ⟨τ, -, b⟩ := red_action g σ
    rw [b, hy.2, ← b]
    rcases h σ with e|e <;> simp only [e, map_neg, hx]
  let t : A.galPts.invariants := ⟨y, fix⟩
  have ht : (2 : ℕ) • t = 0 := Subtype.ext hy.1
  have tz : t = 0 := by
    apply A.galPointEquiv.symm.injective
    rw [map_zero]
    exact hush _ (by rw [← map_nsmul, ht, map_zero])
  rw [← hy.2, show y = 0 from congrArg Subtype.val tz, map_zero]

variable (χ : GalAbs F → ℤˣ)

def Negative (x : A.galPts) : Prop :=
  ∀ σ, A.galPts.ρ σ x = (χ σ : ℤ) • x

include g in
lemma div_unique (hr : ∃ σ ∈ localInertia F, χ σ = -1)
    (n : ℕ) (hn : (n : LocalRes F) ≠ 0)
    (x : A.galPts) (hx : Negative χ x) :
    ∃! y, n • y = x ∧ Negative χ y := by
  have hz (z : A.galPts) (h : Negative χ z) : red g z = 0 := by
    apply red_zero g odd hush
    · intro σ
      rw [h σ]
      rcases Int.units_eq_one_or (χ σ) with e|e <;> simp [e]
    obtain ⟨σ, hs, e⟩ := hr
    exact ⟨σ, hs, by rw [h σ, e]; simp⟩
  have d := div g n hn x 0 (by rw [smul_zero, hz _ hx])
  obtain ⟨y, hy⟩ := d.exists
  refine ⟨y, ⟨hy.1, fun σ => ?_⟩, fun z h => d.unique ⟨h.1, hz _ h.2⟩ hy⟩
  obtain ⟨τ, -, b⟩ := red_action g σ
  exact (div g n hn ((χ σ : ℤ) • x) 0 (by rw [map_zsmul, hz _ hx]; simp)).unique
    ⟨by rw [← map_nsmul, hy.1, hx σ], by rw [b, hy.2, map_zero]⟩
    ⟨by rw [smul_comm, hy.1], by rw [map_zsmul, hy.2, smul_zero]⟩

include g in
lemma div_transfer (hr : ∃ σ ∈ localInertia F, χ σ = -1)
    (B : AV F) (e : B.galPts ≃+ A.galPts)
    (he : ∀ σ x, A.galPts.ρ σ (e x) = (χ σ : ℤ) • e (B.galPts.ρ σ x))
    (n : ℕ) (hn : (n : LocalRes F) ≠ 0) :
    Bijective (fun x : B.pts F => n • x) := by
  let f : B.pts F →+ A.galPts := e.toAddMonoidHom.comp
    ((B.galPts.invariants.subtype).toAddMonoidHom.comp B.galPointEquiv.toAddMonoidHom)
  have fi : Injective f := e.injective.comp (Subtype.val_injective.comp B.galPointEquiv.injective)
  have neg (x : B.pts F) : Negative χ (f x) := by
    intro σ
    change A.galPts.ρ σ (e (B.galPointEquiv x).val) =
      (χ σ : ℤ) • e (B.galPointEquiv x).val
    rw [he, (B.galPointEquiv x).property σ]
  refine (bijective_iff_existsUnique _).mpr fun x => ?_
  have d := div_unique g odd hush χ hr n hn _ (neg x)
  obtain ⟨y, hy⟩ := d.exists
  obtain ⟨z, rfl⟩ := e.surjective y
  have hz : z ∈ B.galPts.invariants := by
    intro σ
    apply e.injective
    have w := (he σ z).symm.trans (hy.2 σ)
    rcases Int.units_eq_one_or (χ σ) with h|h <;> simpa [h] using w
  obtain ⟨u, hu⟩ := B.galPointEquiv.surjective ⟨z, hz⟩
  have eq : f u = e z := congrArg (fun t : B.galPts.invariants => e t.val) hu
  rw [← eq] at hy
  exact ⟨u, fi ((map_nsmul _ n u).trans hy.1), fun w hw =>
    fi (d.unique ⟨((map_nsmul _ n w).symm.trans (congrArg f hw)), neg w⟩ hy)⟩

end Anti
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
