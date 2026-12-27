module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Ferry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Seabed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Nakayama
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Product
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# Local depth at the limit

Using the integral towers of local arithmetic evaluations `wave` and depths
`shingle`, we take depths at the limit (`beach`). When equipped with a
roll operation, this gives the slots of the finite-place argument. We also
record the principles of excision and density at these depths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits Category Opposite
open Subobject SharedCat
open P2

namespace Splice
section
variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
  [Replete C] [SubobjectComplete C]
variable {p : ℕ} {X : ℕᵒᵖ ⥤ C} {U V : Levels X}
open Adic FM

/-- Check surjectivity onto a bed at coefficient precision 1. -/
lemma Paved.full (hu : Paved p U) {B : C} (hB : Complete p B)
    (f : B ⟶ limit X) (le : imageSubobject f ≤ bed U)
    (base : U (op 1) ≤ imageSubobject (f ≫ limit.π X (op 1))) :
    imageSubobject f = bed U := by
  obtain ⟨Y,hY,g,hg⟩ := hu
  rw [← image_lim g hg] at le ⊢
  have m : ∀ n, Mono (g.app n) := fun n => (hg n).1
  have := mono_lim g m
  rw [image_le_iff, imageSubobject_mono, mk_factors_iff] at le
  change ∃ k, k ≫ limMap g = f at le
  obtain ⟨k,rfl⟩ := le
  suffices Epi k by
    rw [image_comp, image_eq_top_iff.mpr this, push_top]
  refine hB.epi_of_joint hY.complete.separated k ((FM.epi_iff_surjective _).mpr fun y => ?_)
  let a := ap (limit.π Y (op 1)) y
  obtain ⟨b,hb⟩ := (mem_imageSubobject _ (ap (g.app (op 1)) a)).mp (mem_of_le base (by
    rw [← (hg (op 1)).2, mem_imageSubobject]; exact ⟨a,rfl⟩))
  have r : ap (limit.π Y (op 1)) (y - ap k b) = 0 := by
    rw [map_sub, sub_eq_zero]
    apply injective_ap (g.app (op 1))
    simpa only [assoc, limMap_π, ap_comp] using hb.symm
  obtain ⟨y',hy⟩ : ∃ y', ap (p^1 • 𝟙 (limit Y)) y' = y - ap k b :=
    (exact_iff _).mp (hY.exact_limit 1) _ r
  rw [pow_one] at hy
  refine ⟨biPair b y', ?_⟩
  rw [ap_biprod_desc, ap_fst_biPair, ap_snd_biPair, hy, add_sub_cancel]

omit [HasLimitsOfShape ℕᵒᵖ C] [Replete C] [SubobjectComplete C] in
private lemma image_desc {A B D : C} (f : A ⟶ D) (g : B ⟶ D) :
    imageSubobject (biprod.desc f g) = imageSubobject f ⊔ imageSubobject g := by
  rw [FM.ext_iff]
  intro x
  simp only [mem_sup, mem_imageSubobject]
  constructor
  · rintro ⟨b,rfl⟩
    rw [ap_biprod_desc]
    exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact ⟨biPair u v, by simp⟩

variable [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]

/-- To cover modulo a deeper bed, test at precision 1. -/
lemma Paved.span (hu : Paved p U) (hv : Paved p V) (vu : V ≤ U)
    {B : C} (hB : Complete p B) (f : B ⟶ limit X)
    (le : imageSubobject f ≤ bed U)
    (base : U (op 1) ≤ imageSubobject (f ≫ limit.π X (op 1)) ⊔ V (op 1)) :
    imageSubobject f ⊔ bed V = bed U := by
  have ep := hv.push (op 1)
  obtain ⟨Y,hY,g,hg⟩ := hv
  have im := image_lim g hg
  have cb : Complete p (B ⊞ limit Y) := Complete.of_isLimit
    (BinaryBiproduct.isLimit _ _) (by rintro ⟨_|_⟩; exact hB; exact hY.complete)
  rw [← im, ← image_desc]
  apply hu.full cb
  · rw [image_desc, im]
    exact sup_le le (bed.mono vu)
  · rw [image_comp, image_desc, im, push_sup, ep, ← image_comp]
    exact base

end
end Splice

namespace Wide
open FM
variable {C : Type*} [Category* C] [Abelian C]
  [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]

lemma Band.depth_span (X : Band C) {b d : ℝ} (h : b ≤ d)
    {A : C} (f : A ⟶ X.J b) (e : Epi (f ≫ X.jetπ b d)) :
    X.depth b ≤ imageSubobject (f ≫ X.jetι b) ⊔ X.depth d := by
  rw [FM.le_iff]
  intro x hx
  rw [X.depth_eq_image, mem_imageSubobject] at hx
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨a,ha⟩ := surjective_ap (f ≫ X.jetπ b d) (ap (X.jetπ b d) y)
  have t : ap (X.jetπ b d) (y - ap f a) = 0 := by rw [map_sub, ← ap_comp, ha, sub_self]
  obtain ⟨z,hz⟩ : ∃ z, ap (X.jetInc h) z = y - ap f a :=
    (exact_iff _).mp (X.jet_exact h) _ t
  simp only [mem_sup, X.depth_eq_image, mem_imageSubobject]
  refine ⟨_,⟨a,rfl⟩,_,⟨z,rfl⟩, ?_⟩
  rw [← X.jetInc_ι h, ap_comp, ap_comp, hz, map_sub, add_sub_cancel]

end Wide

namespace Shore
open Adic Splice

variable {R : Realization} (X : Shore R) (p q : Nat.Primes)

/-- Cut at cutoff `r` and absolute depth `d`, at the limit. -/
def beach (r d : ℝ) : Subobject (limit (X.wave p (.finite q))) :=
  bed (X.shingle p (.finite q) r d)

lemma beach_mono {r s : ℝ} (h : r ≤ s) (d : ℝ) :
    X.beach p q r d ≤ X.beach p q s d :=
  bed.mono (X.shingle_mono _ _ h _)

lemma beach_anti (r : ℝ) : Antitone (X.beach p q r) :=
  fun _ _ e => bed.mono <| fun n => X.shingle_anti _ _ _ n e

lemma factors_beach (r d : ℝ) {A : R.sat.RAb}
    (f : A ⟶ limit (X.wave p (.finite q))) :
    (X.beach p q r d).Factors f ↔
      ∀ n, (X.shingle p (.finite q) r d n).Factors (f ≫ limit.π _ n) :=
  bed.factors ..

/-- An object with good movement and a local shift. -/
structure Mobile where
  buoyant : X.Buoyant p
  roll : Roll p (X.shingle p (.finite p))

namespace Buoyant
variable {X p} (b : X.Buoyant p)
include b

lemma beach_shoal : Shoal p (X.shingle p (.finite q)) := b.shoal _

lemma beach_still (ne : q ≠ p) (r s d : ℝ) :
    X.beach p q r d = X.beach p q s d :=
  congrArg bed <| funext (b.shingle_still (fun e => ne (Place.finite.inj e)) r s d)

lemma beach_fill (r : ℝ) : Fill (fun n => X.beach p q r n) :=
  (b.beach_shoal q).bed_fill _

lemma submerge_beach (ne : q ≠ p) (r : ℝ) :
    imageSubobject (limMap (X.submerge p (.finite q))) = X.beach p q r 0 :=
  image_lim _ fun n =>
    ⟨inferInstance, b.submerge_range (fun e => ne (Place.finite.inj e)) r n⟩

lemma beach_ferry {S : Set (Place ℚ)} {ι : Type} [Finite ι] (v : ι → Nat.Primes)
    (inj : Function.Injective v) (open_ : Set.range (fun i => Place.finite (v i)) ⊂ S)
    (r : ℝ) (d : ι → ℝ) :
    Ferries (fun i => limMap (X.loc p S (.finite (v i))))
      (fun i => X.beach p (v i) r (d i)) := by
  have : Nonempty S := by
    obtain ⟨i,hi,_⟩ := Set.exists_of_ssubset open_
    exact ⟨⟨i,hi⟩⟩
  exact Ferries.limit (X.flat_bay _ _) (fun i => X.flat_wave _ _)
    (fun i => (b.beach_shoal (v i)).paved _ _)
    (b.ferries _ (fun _ _ e => inj (Place.finite.inj e)) open_ _ _ _)

open Wide

/-- A density test at an expanded finite window. If, at precision one, the
arrow reads through the jets with enough image to cover a band, then
already its range at the limit covers the corresponding cut modulo
the deeper cut. -/
lemma beach_span_jet {r u v : ℝ} (uv : u ≤ v) {A : R.sat.RAb}
    (hA : Complete p.val A)
    (f : A ⟶ limit (X.wave p (.finite q)))
    (hle : imageSubobject f ≤ X.beach p q r u)
    (g : A ⟶ (((X.test p (op 1)).X r).band (.finite q)).J u)
    (hg : g ≫ (((X.test p (op 1)).X r).band (.finite q)).jetι u ≫
       (X.waveι p (.finite q) r).app (op 1) = f ≫ limit.π _ (op 1))
    (epi : Epi (g ≫ (((X.test p (op 1)).X r).band (.finite q)).jetπ u v)) :
    imageSubobject f ⊔ X.beach p q r v = X.beach p q r u := by
  have h := b.beach_shoal q
  apply (h.paved _ _).span (h.paved _ _) (h.anti _ uv) hA f hle
  rw [← hg, ← assoc, image_comp, shingle, shingle, ← push_sup]
  exact push_mono _ (Band.depth_span _ uv g epi)

lemma beach_span_high {r v : ℝ} (hv : 0 ≤ v) {A : R.sat.RAb}
    (hA : Complete p.val A)
    (f : A ⟶ limit (X.wave p (.finite q)))
    (hle : imageSubobject f ≤ X.beach p q r 0)
    {a : Pole (Place ℚ)} (ha : (X.X r).High a) (aq : a (.finite q) = 0)
    (wide : (X.X r).ceil + v ≤ deg a)
    (g : A ⟶ ((X.test p (op 1)).X r).E a) [Epi g]
    (hg : g ≫ ((X.test p (op 1)).X r).intoTotal ha ≫
       ((X.test p (op 1)).X r).expand (.finite q) ≫
       (X.waveι p (.finite q) r).app (op 1) = f ≫ limit.π _ (op 1)) :
    imageSubobject f ⊔ X.beach p q r v = X.beach p q r 0 := by
  let W := (X.test p (op 1)).X r
  have e : (0 : ℝ) = -a (.finite q) := by rw [aq, neg_zero]
  refine b.beach_span_jet q hv hA f hle (g ≫ W.jetRead _ ha e.le) ?_ ?_
  · rw [assoc, ← assoc (W.jetRead ..), ← intoTotal_expand, assoc (W.intoTotal ha)]
    exact hg
  · have h : W.High (a.update (.finite q) (-v)) := by
      change (X.X r).ceil ≤ _
      rw [deg_update, aq]
      linarith
    have := W.epi_read _ ha e h
    rw [assoc, W.jetRead_π]
    infer_instance

end Buoyant

namespace Mobile

variable {X p} (m : X.Mobile p)

def slot (β : ℝ) : Local.Slot p (limit (X.wave p (.finite p))) :=
  (m.buoyant.beach_shoal p).slot m.roll β

lemma slot_U (β r t : ℝ) :
    (m.slot β).U r t = X.beach p p r (depth p β t) := rfl

lemma slot_base (β r : ℝ) :
    (m.slot β).U r 0 = X.beach p p r β := by rw [slot_U, depth_zero]

lemma slot_x (β : ℝ) (n : ℕ) :
    (m.slot β).x n = limMap (m.roll.x n) := rfl


lemma slot_factors (β r t : ℝ) {A : R.sat.RAb} (f : A ⟶ limit (X.wave p (.finite p))) :
    ((m.slot β).U r t).Factors f ↔
      ∀ n, (X.shingle p (.finite p) r (depth p β t) n).Factors (f ≫ limit.π _ n) :=
  bed.factors ..

lemma slot_x_π (β : ℝ) (k : ℕ) (n : ℕᵒᵖ) :
    (m.slot β).x k ≫ limit.π _ n = limit.π _ n ≫ (m.roll.x k).app n :=
  limMap_π ..

lemma slot_x_lim {Y : Shore R} (n : Y.Mobile p) (β γ : ℝ) (k : ℕ)
    {f : X.wave p (.finite p) ⟶ Y.wave p (.finite p)}
    (h : ∀ i, (m.roll.x k).app i ≫ f.app i = f.app i ≫ (n.roll.x k).app i) :
    (m.slot β).x k ≫ limMap f = limMap f ≫ (n.slot γ).x k := by
  refine limit.hom_ext fun i => ?_
  rw [assoc, assoc, limMap_π, n.slot_x_π, ← assoc, m.slot_x_π, assoc, h,
    ← assoc (limMap f), limMap_π, assoc]

end Mobile

lemma mono_lim_loc (S : Set (Place ℚ)) (v : Place ℚ) :
    Mono (limMap (X.loc p S v)) := mono_lim _ fun _ => inferInstance

lemma mono_lim_submerge :
    Mono (limMap (X.submerge p (.finite q))) := mono_lim _ fun _ => inferInstance

end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
