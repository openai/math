module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board.PriceDisk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Test

/-!
# Nuclear test independence
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open Probe RAb P3 Vol Det _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {𝕜 : Type} [RCLike 𝕜]
variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} {q : B.Privacy} {X : Ban 𝕜 P}

variable (T : (gBoard q 𝕜).Test X)

private abbrev part : X.obj.Part where
  has := T.contains
  zero := T.zero
  res a := T.restrict a
  of_loc h := by
    obtain ⟨s,hs,e⟩ := P3.Spec.loc_sieve _ h
    exact T.local_ s hs e

private lemma width_eq (f : X ⟶ X) (r : ℝ) :
    T.width f r = diskH X ((part T).image f.hom) r := by
  rw [diskH, Ban.dilate, ← Part.image_comp, h_image]
  unfold h
  simp only [Part.cost_preimage]
  rfl

omit [P.Saturated] in
private lemma dilate_hit (W : X.obj.Part) (r : ℝ) {U} {x : X.obj U}
    (hx : X.dilate r W x) : ∃ y, W y ∧ X.scalar r y = x := by
  by_cases hr : r = 0
  · subst r
    rw [Ban.dilate_zero] at hx
    exact ⟨0, W.zero, (X.scalar _).app_zero.trans (show x = 0 from hx).symm⟩
  rw [Ban.dilate_eq_preimage _ _ hr, Part.preimage_apply] at hx
  refine ⟨_, hx, ?_⟩
  rw [← comp_apply, ← Scalars.mul]
  simp [hr]

private lemma disk : X.IsDisk (part T) where
  neg := by
    ext U x
    exact ⟨fun h => neg_neg x ▸ T.neg (x := -x) h, T.neg⟩
  convex {r s} hr hs := by
    apply Part.add_le_iff.mpr
    intro U x y hx hy
    obtain ⟨x,hx',rfl⟩ := dilate_hit _ _ hx
    obtain ⟨y,hy',rfl⟩ := dilate_hit _ _ hy
    obtain ⟨z,hz,(he :
      X.scalar (r+s : ℝ) z = X.scalar r x + X.scalar s y)⟩ := T.convex r s hx' hy' hr hs
    rw [← he]
    exact X.mem_dilate _ _ hz

private abbrev test (W : X.obj.Part) (h : X.IsDisk W) : (gBoard q 𝕜).Test X where
  contains := W.has
  zero := W.zero
  restrict a := W.res a
  local_ _ hs e := W.of_loc (((mem_top _).mp hs).mono fun a => e _ a)
  neg hx := (Part.neg_apply ..).mp (h.neg.symm ▸ hx)
  convex r s hx hy hr hs :=
    dilate_hit _ _ (h.convex hr hs (Part.mem_add (X.mem_dilate _ r hx) (X.mem_dilate _ s hy)))

private lemma width_id (r : ℝ) : T.width (𝟙 X) r = diskH X (part T) r := by
  rw [width_eq, Ban.id_hom, Part.image_id]

private lemma nuc : T.IsNuclear ↔ NuclearDisk X (part T) := by
  simp only [Board.Test.IsNuclear, width_id]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨disk T, (2 + Growth.id)^m,
      fun t ht => by simpa [ht] using hm t ht⟩
  · rintro ⟨-,g,hg⟩
    obtain ⟨n,hn⟩ := g.power
    exact ⟨n, fun t ht => (hg t ht).trans (ENNReal.ofReal_le_ofReal (hn t ht))⟩

private lemma captures (f : X ⟶ X) [IsIso f] :
    T.Captures f ↔
      (X.ball 1).image (f - 𝟙 X).hom ≤ (part T).image f.hom := by
  have e : T.Captures f ↔
      ((X.ball 1).image (f - 𝟙 X).hom).image (inv f).hom ≤ part T := by
    rw [← Part.image_comp, ← Ban.comp_hom, Part.image_le_iff]
    rfl
  rw [e]
  constructor
  · intro h
    replace h := Part.image_mono f.hom h
    rwa [← Part.image_comp, ← Ban.comp_hom, IsIso.inv_hom_id, Ban.id_hom, Part.image_id] at h
  · intro h
    replace h := Part.image_mono (inv f).hom h
    rw [← Part.image_comp (A := part T), ← Ban.comp_hom, IsIso.hom_inv_id, Ban.id_hom, Part.image_id] at h
    exact h

theorem fromTest (f : X ⟶ X) [IsIso f] (hn : T.IsNuclear) (hc : T.Captures f) :
    ∃ U, Qualifies f U ∧ (∀ r, T.width (𝟙 X) r = diskH X U r) ∧
      (∀ r, T.width f r = diskH X (U.image f.hom) r) :=
  ⟨_, ⟨(nuc T).mp hn, (captures _ _).mp hc⟩, width_id T, width_eq T f⟩

theorem widthRule (q : B.Privacy) : (gBoard q 𝕜).WidthRule := by
  intro X f _ hf
  have hp : Det.Pivot f := (nuclear_iff q).mp hf
  refine ⟨(priceable_iff q).mpr hp, ?_, fun T hn hc => ?_⟩
  · obtain ⟨hn,hc⟩ := NuclearDisk.reference hp
    exact ⟨test _ hn.disk, (nuc _).mpr hn, (captures _ _).mpr hc⟩
  · obtain ⟨U,⟨h,hc⟩,h₁,h₂⟩ := fromTest T f hn hc
    constructor
    · intro r hr
      rw [h₁, h₂]
      exact ⟨lt_top_iff_ne_top.mpr (h.h_ne_top hr),
        lt_top_iff_ne_top.mpr ((h.image f).h_ne_top hr)⟩
    · rw [logDet_eq]
      refine (h.avg_tendsto hp hc).congr fun R => ?_
      simp only [Board.Test.average, avg, h₁, h₂]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
