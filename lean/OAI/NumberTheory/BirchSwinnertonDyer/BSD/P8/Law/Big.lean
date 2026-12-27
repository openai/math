module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Ground

/-!
# Comparing the full image hypothesis
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

variable (A : AV ℚ) (p : Nat.Primes)

abbrev Space := A.Short p.val
abbrev Auto := Space A p ≃ₗ[ZMod p.val] Space A p

@[expose] def splitImage : Subgroup (Auto A p) :=
  (cycMod ℚ p.val).ker.map (A.ρₙ p.val)

theorem mem_splitImage (L) :
    L ∈ splitImage A p ↔ ∃ σ ∈ split p, A.ρₙ p.val σ = L :=
  exists_congr fun σ => and_congr_left fun _ => (mem_split p σ).symm

structure Big where
  pairing : LinearMap.BilinForm (ZMod p.val) (Space A p)
  alt : LinearMap.IsAlt pairing
  perfect : LinearMap.Nondegenerate pairing
  full (L : Auto A p) : (∀ x y, pairing (L x) (L y) = pairing x y) ↔ L ∈ splitImage A p

private theorem spec_isometry (L : Auto A p) :
    (∃ σ, FixesMu p σ ∧ ∀ x, A.spec.act σ x.val = (L x).val) ↔ L ∈ splitImage A p := by
  rw [mem_splitImage]
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  rw [LinearEquiv.ext_iff]
  refine forall_congr' fun _ => ?_
  symm
  exact Subtype.ext_iff

theorem fullImage_spec :
    FullImage A.spec p ↔ Nonempty (Big A p) := by
  let e := AddMonoidHom.toZModLinearMapEquiv (M := Space A p) (M₁ := ZMod p.val) p.val
  constructor
  · rintro ⟨b,ha,hn,hg⟩
    change Space A p →+ Space A p →+ ZMod p.val at b
    let c := (e.toAddMonoidHom.comp b).toZModLinearMap p.val
    refine ⟨⟨c, ha, ⟨hn, ?_⟩, fun L =>
      (hg L.toAddEquiv).trans (spec_isometry A p L)⟩⟩
    change ∀ x, c x x = 0 at ha
    intro y hy
    change ∀ y : Space A p, (∀ x, c y x = 0) → y = 0 at hn
    apply hn y
    intro x
    change ∀ x, c x y = 0 at hy
    have := ha (y+x)
    rw [map_add, hy, map_add c, LinearMap.add_apply, ha] at this
    simpa using this
  · rintro ⟨d⟩
    refine ⟨e.symm.toAddMonoidHom.comp d.pairing.toAddMonoidHom, d.alt, d.perfect.1, fun g => ?_⟩
    change Space A p ≃+ Space A p at g
    let L := LinearEquiv.ofBijective (g.toAddMonoidHom.toZModLinearMap p.val) g.bijective
    exact (d.full L).trans (spec_isometry A p L).symm

variable {A p} {P : Biext A.toGS A.toGS}

theorem Big.scalar (d : Big A p) (hp : Odd p.val) : Scalar A p := by
  let L : Auto A p := LinearEquiv.neg _
  obtain ⟨σ, _, h⟩ := (mem_splitImage A p L).mp <|
    (d.full L).mp fun x y => by simp [L]
  exact ⟨-1, fun e => two_ne hp (by rw [one_add_one_eq_two.symm, ← neg_eq_iff_add_eq_zero]; exact e),
    σ, fun x => by rw [h, neg_smul, one_smul]; rfl⟩

theorem hypotheses_spec :
    Hypotheses A.spec p P.spec ↔ 0 < A.dim ∧ Ground P p ∧ Nonempty (Big A p) := by
  rw [← fullImage_spec]
  constructor
  · intro h
    obtain ⟨d⟩ := (fullImage_spec A p).mp h.image
    obtain ⟨hd,hs⟩ := autoDual_spec.mp h.dual
    exact ⟨A.spec_dim ▸ h.pos, ⟨h.odd, hd, hs, (A.spec_componentUnit_iff _).mp h.components,
      (shaClean_spec A p).mp h.sha, d.scalar h.odd⟩, h.image⟩
  · rintro ⟨ha,h,e⟩
    exact ⟨A.spec_isAV, A.spec_dim.symm ▸ ha, autoDual_spec.mpr ⟨h.dual,h.symm⟩, h.odd,
      (A.spec_componentUnit_iff _).mpr h.tame, (shaClean_spec A p).mpr h.sha, e⟩

/-- The image hypothesis follows from a symmetric autoduality if
the representation contains all isometries for its Weil pairing. -/
theorem fullImage_of_isometries (ha : 0 < A.dim) (hd : P.IsDuality)
    (hs : P.IsAdjoint P.flip (𝟙 _) (𝟙 _))
    (hi : ∀ L : Auto A p, (∀ x y, P.eP p.val (L x) (L y) = P.eP p.val x y) →
      ∃ σ, A.ρₙ p.val σ = L) :
    FullImage A.spec p := by
  have h := Biext.Universal.eP_nondegenerate p.val hd.1
  refine (fullImage_spec A p).mpr ⟨⟨P.eP p.val, P.eP_isAlt _ hs, h, fun L => ?_⟩⟩
  rw [mem_splitImage]
  constructor
  · intro e
    obtain ⟨σ,rfl⟩ := hi L e
    have := short_nontrivial p A ha
    obtain ⟨x,hx⟩ := exists_ne (0 : A.Short p.val)
    obtain ⟨y,hy⟩ : ∃ y, P.eP p.val x y ≠ 0 := not_forall.mp fun a => hx (h.1 x a)
    refine ⟨σ, (mem_split p σ).mpr (Units.ext <| mul_right_cancel₀ hy ?_), rfl⟩
    rw [← P.eP_galois, e, Units.val_one, one_mul]
  · rintro ⟨σ,hσ,rfl⟩ x y
    rw [P.eP_galois, (mem_split ..).mp hσ, Units.val_one, one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
