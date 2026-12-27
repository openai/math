module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Sym.SymClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Up

/-!
## Lifting Stone symmetries to ultrapowers

`s.upScale F w` and `s.up` are the ultrapower symmetries.
The transports `Maps.iso` on class groups are compatible with transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped NNReal ENNReal

universe u

namespace BSD.Probe.Stone

namespace Ultra

variable {ι : Type*} (F : Ultrafilter ι)
    {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]

theorem map_inv (e : ∀ i, X i ≃ₜ Y i) :
    Function.LeftInverse (map F (X := Y) (Y := X) (fun i => (e i).symm)) (map F (X := X) (Y := Y) fun i => e i) := by
  have h : (map F (X := Y) (Y := X) (fun i => (e i).symm)).comp (map F (X := X) (Y := Y) fun i => e i) = .id _ := by
    apply ext
    intro x
    simp
  exact ContinuousMap.congr_fun h

def congr (e : ∀ i, X i ≃ₜ Y i) : Envelope F X ≃ₜ Envelope F Y where
  toFun := map F (X := X) (Y := Y) fun i => e i
  invFun := map F (X := Y) (Y := X) fun i => (e i).symm
  left_inv := map_inv F e
  right_inv := map_inv F (fun i => (e i).symm)

theorem congr_point (e : ∀ i, X i ≃ₜ Y i) (x : ∀ i, X i) :
    congr F e (point F X x) = point F Y (fun i => e i (x i)) :=
  map_point ..

end Ultra

variable {P : Probe.{u}} {B : P.Stone} (s t : B.Sym)
    (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0)

namespace Sym

@[instance_reducible] def upScale : (B.upScale F w).Sym where
  relabel := s.relabel.upScale F w
  homeo U := Ultra.congr F (fun i => s.homeo (U i))
  natural := by
    intro U V a
    refine Ultra.induction _ _ _ (isClosed_eq
      ((Ultra.congr F _).continuous.comp ((B.upScale F w).fwd _).continuous)
      (((B.upScale F w).fwd _).continuous.comp (Ultra.congr F _).continuous)) ?_
    intro x
    erw [Ultra.congr_point, ← upPoint, fwd_upPoint, ← upPoint, fwd_upPoint, upPoint, Ultra.congr_point]
    apply Ultra.point_eq
    exact (s.relabel.run_upScale a).mono fun i hi => by
      rw [hi]
      exact s.natural (Up.run a i) (x i)

abbrev up : B.up.Sym := s.upScale _ _

theorem upScale_homeo {U : (P.upScale F w).C} (x : ∀ i, B.X (U i)) :
    (s.upScale F w).homeo U (upPoint x) =
      upPoint (fun i => s.homeo (U i) (x i)) :=
  Ultra.congr_point ..

@[simp]
theorem upScale_one : (1 : B.Sym).upScale F w = 1 := by
  refine Sym.ext (Relabel.upScale_one ..) ?_
  intro U
  simp only [one_homeo, eqToHom_refl]
  refine Ultra.induction _ _ _ (isClosed_eq (Homeomorph.continuous _)
    (ContinuousMap.continuous _)) ?_
  intro x
  rw [← upPoint, upScale_homeo, fwd_id]
  rfl

theorem upScale_mul :
    (s * t).upScale F w = s.upScale F w * t.upScale F w := by
  refine Sym.ext (Relabel.upScale_mul ..) ?_
  intro U
  simp only [mul_homeo, eqToHom_refl, fwd_id]
  refine Ultra.induction _ _ _ (isClosed_eq (Homeomorph.continuous _)
    ((Homeomorph.continuous _).comp (Homeomorph.continuous _))) ?_
  intro x
  rw [← upPoint, upScale_homeo, upScale_homeo, upScale_homeo]
  rfl

@[instance_reducible] def upScaleHom : B.Sym →* (B.upScale F w).Sym where
  toFun s := s.upScale F w
  map_one' := upScale_one ..
  map_mul' _ _ := upScale_mul ..

end Sym

variable {F w} {U : (P.upScale F w).C}

theorem Rep.act {A : Type*} {x : (B.upScale F w).L U A} {y} (h : Rep x y) :
    Rep ((s.upScale F w).act x) (fun i => s.act (y i)) := by
  intro u
  choose v hv using fun i => (s.homeo (U i)).surjective (u i)
  obtain rfl : (fun i => s.homeo (U i) (v i)) = u := funext hv
  rw [← s.upScale_homeo]
  rw [Sym.act_apply_homeo]
  exact (h v).mono fun i hi => hi.trans (s.act_apply_homeo _ _).symm

namespace Sym.Maps
open RAb

variable {s} (F w) {p q : ℕ → B.Privacy}

theorem star (h : ∀ᶠ i in (F : Filter ℕ), s.Maps (p i) (q i)) :
    (s.upScale F w).Maps (Privacy.star F w p) (Privacy.star F w q) := by
  intro U x
  obtain ⟨y,r⟩ := exists_rep x
  rw [r.read, (r.act s).read, (s.upScale F w).relabel.loc_iff]
  apply iff_of_eq; congr 1; funext V a
  rw [eq_iff_iff]
  apply eventually_congr
  filter_upwards [h,s.relabel.run_upScale a] with i hi he
  change (q i).read (B.pull (Up.run ((s.relabel.upScale F w).map a) i) _) ↔ _
  rw [he, ← act_pull, hi.read]

variable (h : ∀ i, s.Maps (p i) (q i)) (M : Type u) [AddCommGroup M]

include h in
theorem star_all :
    (s.upScale F w).Maps (Privacy.star F w p) (Privacy.star F w q) := by
  exact star F w (.of_forall h)

theorem conj_intoStar :
    ((star_all F w h).iso M).conj
      (Relabel.Iso.star F w (fun i => (h i).iso M))
      (Privacy.intoStar F w p M) =
      Privacy.intoStar F w q M := by
  rw [Relabel.Iso.conj_eq_iff]
  apply Privacy.W_ext
  intro U x
  obtain ⟨y,r⟩ := exists_rep x
  erw [RAb.comp_apply, RAb.comp_apply, Relabel.pull_map_apply, Relabel.Iso.hom_apply,
    Relabel.Iso.hom_apply, iso_cls, Privacy.intoStar_cls p r,
    Privacy.intoStar_cls q (r.act s), Relabel.Iso.star_pack]
  simp only [iso_cls]
  rfl

theorem part_star (X : ∀ i, ((p i).W M).Part) :
    ((star_all F w h).iso M).part
      ((Part.star F w X).preimage (Privacy.intoStar F w p M)) =
      (Part.star F w (fun i => ((h i).iso M).part (X i))).preimage (Privacy.intoStar F w q M) := by
  rw [Relabel.Iso.part_preimage _ (Relabel.Iso.star F w (fun i => (h i).iso M)),
    Relabel.Iso.part_star, conj_intoStar]

variable {M}

theorem up {p q : B.Privacy} (k : s.Maps p q) : s.up.Maps p.up q.up :=
  star_all _ _ (fun _ => k)

theorem part_transfer {p q : B.Privacy} (k : s.Maps p q) (X : (p.W M).Part) :
    (k.up.iso M).part (p.transfer X) = q.transfer ((k.iso M).part X) :=
  part_star _ _ (fun _ => k) M (fun _ => X)

end Sym.Maps

end BSD.Probe.Stone

end OAI.NumberTheory.BirchSwinnertonDyer
