module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalMackey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open Common Ref

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)

namespace Geo
abbrev H : Subgroup G := (GalAbs.restrict i).toMonoidHom.range

section
omit [Places K]

theorem isOpen : IsOpen (H i : Set G) :=
  (GalAbs.restrict_isOpenEmbedding i).isOpen_range

def equiv : GalAbs K ≃* H i :=
  MonoidHom.ofInjective (GalAbs.restrict_injective i)

theorem equiv_aux (x : H i) :
    GalAbs.restrict i ((equiv i).symm x) = x :=
  congrArg Subtype.val ((equiv i).apply_symm_apply x)

def inverse : H i →ₜ* GalAbs K where
  toMonoidHom := (equiv i).symm.toMonoidHom
  continuous_toFun :=
    (GalAbs.restrict_isOpenEmbedding i).isEmbedding.continuous_iff.mpr
      (show Continuous (fun x => GalAbs.restrict i ((equiv i).symm x)) from by
        simp_rw [equiv_aux]
        exact continuous_subtype_val)

theorem restrict_inverse (x : H i) :
    GalAbs.restrict i (inverse i x) = x :=
  equiv_aux i x

end

theorem restrict_proj_inverse (x : H i) :
    GalS.restrict S i (GalS.proj K S (inverse i x)) = GalS.proj ℚ S x :=
  congrArg _ (restrict_inverse i x)

include h in
theorem mem_iff (x : G) :
    x ∈ H i ↔ ∃ a, GalS.restrict S i a = GalS.proj ℚ S x := by
  constructor
  · intro hx
    exact ⟨_, restrict_proj_inverse i ⟨x,hx⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, hg, -⟩ := GalRam.restrict_lift i h x a ha.symm
    exact ⟨g, hg⟩

end Geo

open Geo

/-- Global seat. -/
abbrev geoGlob (h : FieldUnram ℚ K S) :
    Seat (.glob S) (ContinuousMonoidHom.id (GalS K S)) where
  K := H i
  t := 1
  q := (GalS.proj K S).comp (inverse i)
  isOpen := Geo.isOpen i
  ker_le := by
    intro x hx
    refine (Geo.mem_iff i h x).mpr ⟨1, (map_one _).trans (Eq.symm ?_)⟩
    exact (GalRam.proj_ker ℚ S).ge hx
  q_ker x hx := GalRam.restrict_injective i h
    ((restrict_proj_inverse i x).trans
      ((show GalS.proj ℚ S x = 1 from (GalRam.proj_ker ℚ S).ge hx).trans (map_one _).symm))
  hit_stab _ _ := ⟨_, rfl⟩
  full := false
  full_top e := by cases e

/-- Laurent seat. -/
abbrev geoLaur (w : Place K) :
    Seat (.laur (w.below ℚ)) (r.loc w) where
  K := H i
  t := translator i (canon ℚ) r (w := w) rfl
  q := inverse i
  isOpen := Geo.isOpen i
  ker_le := bot_le
  q_ker x hx := (congrArg (inverse i) (show x = 1 from Subtype.ext hx)).trans (map_one _)
  hit_stab x hx := by
    obtain ⟨d, hd⟩ := hx
    let t := translator i (canon ℚ) r (w := w) rfl
    change (w.below ℚ).loc d = t⁻¹ * x.val * t at hd
    have he : GalAbs.restrict i (inverse i x) * t = t * (w.below ℚ).loc d := by
      rw [hd, restrict_inverse, ← mul_assoc, mul_inv_cancel_left]
    obtain ⟨e, he, -⟩ := ((Above.fiber K (w.below ℚ)).mackey i (canon ℚ) r).lift
      (inverse i x) ⟨w, rfl⟩ d he
    exact ⟨e, he⟩
  full := false
  full_top e := by cases e

/-- Atlas for a number field over ℚ. -/
abbrev geographic : Atlas K S where
  ref := r
  down := fun w => w.below ℚ
  glob := geoGlob i h
  laur := geoLaur i r
  tags _ _ _ _ hx :=
    hx.change₀ (Node.toLaur _ _) (GalS.proj K S) le_rfl trivial (fun _ => rfl)

namespace geographic

variable {v : Place ℚ} {w : Place K} {F : Finset ℝ} {j : ℝ} {x : Paint}

theorem hit_glob_of_laur (hx : (geoLaur i r w).Hit F x) :
    (geoGlob i h).Hit F x :=
  ((geographic i h r).locChange w).hit hx

/-- Global sector: all colors relative to the root are in H. -/
theorem hit_glob_iff (hj : j ∈ F) :
    (geoGlob i h).Hit F x ↔ ∀ a ∈ F, x a * (x j)⁻¹ ∈ H i := by
  rw [Seat.hit_iff]
  constructor
  · rintro ⟨u, -, hu⟩ a ha
    simpa using (H i).mul_mem (hu a ha) ((H i).inv_mem (hu j hj))
  · exact fun hh => ⟨_, trivial, hh⟩

/-- Laurent sector: additionally, root place is the given one. -/
theorem hit_laur_iff (hw : w.below ℚ = v) (hj : j ∈ F) :
    (geoLaur i r w).Hit F x ↔
      (∀ a ∈ F, x a * (x j)⁻¹ ∈ H i) ∧ placeOver i v (x j) = w := by
  let t := translator i (canon ℚ) r hw
  have te : (geoLaur i r w).t = t := by subst v; rfl
  rw [Seat.hit_iff, placeOver_eq_iff i r hw, te]
  change (∃ u, u * t ∈ (w.below ℚ).decomp ∧ _) ↔ _
  rw [congrArg Place.decomp hw]
  constructor
  · rintro ⟨u, ⟨d, hd⟩, hu⟩
    obtain ⟨g, hg⟩ := hu j hj
    refine ⟨fun a ha => ?_, g, d⁻¹, ?_⟩
    · simpa using (H i).mul_mem (hu a ha) ((H i).inv_mem (hu j hj))
    · change GalAbs.restrict i g = x j * u at hg
      change v.loc d = u * t at hd
      change x j = _ * t * _
      rw [hg, mul_assoc (x j), map_inv, hd, mul_inv_cancel_right]
  · rintro ⟨hx, g, d, hd⟩
    refine ⟨(x j)⁻¹ * GalAbs.restrict i g, ⟨d⁻¹, ?_⟩, fun a ha => ?_⟩
    · change v.loc _ = _
      change x j = _ * t * _ at hd
      rw [hd, map_inv, mul_assoc, mul_inv_rev, inv_mul_cancel_right]
    · rw [← mul_assoc]
      exact (H i).mul_mem (hx a ha) ⟨_, rfl⟩

theorem hit_partition {I : Type} {w : I → Place K} (ha : Above v w) (hf : F.Nonempty)
    (hx : (geoGlob i h).Hit F x) :
    ∃! a, (geoLaur i r (w a)).Hit F x := by
  obtain ⟨j, hj⟩ := hf
  obtain ⟨a, ea⟩ := ha.cover (placeOver_below i v (x j))
  exact ⟨a, (hit_laur_iff i r (ha.below a) hj).mpr
      ⟨(hit_glob_iff i h hj).mp hx, ea.symm⟩,
    fun a' ha' => ha.inj ((((hit_laur_iff i r (ha.below a') hj).mp ha').2).symm.trans ea.symm)⟩

theorem hit_glob_iff_proj (hj : j ∈ F) :
    (geoGlob i h).Hit F x ↔ ∀ a ∈ F,
      GalS.proj ℚ S (x a) * (GalS.proj ℚ S (x j))⁻¹ ∈ (GalS.restrict S i).range := by
  rw [hit_glob_iff i h hj]
  refine forall₂_congr fun a _ => ?_
  rw [Geo.mem_iff i h, map_mul, map_inv]
  rfl

/-- Passage to global sector. -/
abbrev globChange : (ratGlob S).Change (geoGlob i h) where
  le := le_rfl
  φ := GalS.restrict S i
  ψ := ⟨_, (GalS.restrict S i).continuous⟩
  comm := map_mul (GalS.restrict S i)
  tags hx := hx.change₀ le_rfl _ le_top trivial (fun k => (restrict_proj_inverse i k).symm)

/-- Passage to Laurent sector. -/
abbrev locChange (hw : w.below ℚ = v) : (ratLaur v).Change (geoLaur i r w) where
  le := (congrArg Node.laur hw).symm.le
  φ := localRestrict hw
  ψ := ⟨fun g => GalAbs.restrict i g * translator i (canon ℚ) r hw,
    (GalAbs.restrict i).continuous.mul continuous_const⟩
  comm g d := by
    dsimp
    rw [map_mul, mul_assoc, translator_comm i, ← mul_assoc]
    rfl
  tags hx := by
    apply hx.change (s := ratLaur v) (congrArg Node.laur hw).symm.le _ le_top
      ⟨translator i (canon ℚ) r hw, trivial⟩
    · have te : (geoLaur i r w).t = translator i (canon ℚ) r hw := by subst v; rfl
      change _ * translator _ _ _ _ * 1 ∈ _
      rw [te, inv_mul_cancel, mul_one]
      exact Subgroup.one_mem _
    · intro k
      change k.val * _ = GalAbs.restrict i (inverse i k) * _
      rw [restrict_inverse]
      rfl

theorem tags_glob_relative {g} (hg : (geoGlob i h).Tags F x g)
    {a} (ha : a ∈ F) (hj : j ∈ F) :
    GalS.restrict S i (g a * (g j)⁻¹) = GalS.proj ℚ S (x a * (x j)⁻¹) := by
  obtain ⟨u, -, hu⟩ := hg
  have he b (hb : b ∈ F) : GalS.restrict S i (g b) = GalS.proj ℚ S (x b * u) := by
    obtain ⟨hu, eq⟩ := hu b hb
    rw [← eq]
    exact restrict_proj_inverse i ⟨_, hu⟩
  rw [map_mul, map_inv, he a ha, he j hj, ← map_inv, ← map_mul]
  simp

theorem tags_laur_relative {g} (hg : (geoLaur i r w).Tags F x g)
    {a} (ha : a ∈ F) (hj : j ∈ F) :
    GalAbs.restrict i (g a * (g j)⁻¹) = x a * (x j)⁻¹ := by
  obtain ⟨u, -, hu⟩ := hg
  have he b (hb : b ∈ F) : GalAbs.restrict i (g b) = x b * u := by
    obtain ⟨hu, eq⟩ := hu b hb
    rw [← eq]
    exact restrict_inverse i ⟨_, hu⟩
  rw [map_mul, map_inv, he a ha, he j hj]
  simp

end geographic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
