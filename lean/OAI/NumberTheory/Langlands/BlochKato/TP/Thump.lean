module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Club
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lath
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Incidence

/-!
# Fixed-level Mallet head via restriction to a unit batch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Filter Function Studio Scale DC
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Scale.Batch

/-- Unit batch for D1. -/
abbrev solo : Batch where
  idx _ := Unit
  first _ := ()
  small := by simp; exact qp_one
end Scale.Batch

namespace D1
open Scale.Batch

/-- Pullback rail on the unit batch. -/
abbrev bar : Lath (Paint K) (HD solo K) := Lath.rail solo

theorem Bits.cart {J : Set (Paint K)} (b : Bits J) :
    Cart (bar.f '' J) (fun _ _ => J) := by
  obtain ⟨fin, nn⟩ := b
  induction J, fin using Set.Finite.induction_on with
  | empty =>
    rw [Set.image_empty]
    exact .empty
  | @insert d J _ _ ih =>
    rw [Set.image_insert_eq]
    exact (ih (fun x h => nn x (Set.mem_insert_of_mem d h))).insert
      (HD.draw_const d) (bar.nonneg.mpr (nn d (Set.mem_insert ..)))

variable {E : ℕ → Point} {w : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra w κ)
variable (P : ∀ n, Fabric (E n).R (Paint K))

abbrev liftPool := T.fleet (fun n (_ : Unit) => P n)

namespace Club

abbrev eye {J : Set (Paint K)} (b : Bits J) (d) :
    T.Bridge ((liftPool T P).slot (bar.f '' J) (bar.f d)) (fun n (_ : Unit) => (P n).slot J d) :=
  T.slotChart (fun n (_ : Unit) => P n) b.cart (HD.draw_const d)

private theorem eye_to {J N : Set (Paint K)} (b : Bits J) (c : Bits N) (d e)
    (u : (liftPool T P).To (bar.f '' J) (bar.f d) (bar.f '' N) (bar.f e))
    (v : ∀ n, (P n).To J d N e) (x) :
    (T.singleMap (fun n => (v n).map)).f ((eye T P b d).cross.f x) =
      (eye T P c e).cross.f (u.map.f x) := by
  let g n (_ : Unit) := (v n).map
  have h : (eye T P b d).Zoom (eye T P c e) u.map g :=
    Point.Transfer.zoom_to _ _ _ _ u (Eventually.of_forall (fun n _ => ⟨v n, rfl⟩))
  apply T.ext
  filter_upwards [h x, T.rep_dcMap g ((eye T P b d).cross.f x)] with ω a k
  exact funext fun i => (k i).trans (a i).symm

variable {T P}
variable {F : Fabric T.target.R (HD solo K)} (f : F.Op (liftPool T P) ∅ 0)

open Classical in
def fromPoolMap (J d) :
    (bar.base F).slot J d ⟶d T.singleDC (fun n => (P n).slot J d) :=
  if b : Bits J then
    (eye T P b d).cross.comp ((f.every _ _).comp ((bar.fits J d).map F))
  else 0

def fromPool : Club T (bar.base F) P where
  map := fromPoolMap f
  up {J} b {d e} h := by
    rw [fromPoolMap, fromPoolMap, dite_eq_left b, dite_eq_left b]
    ext x
    simp only [Hom.comp_f, LinearMap.comp_apply]
    rw [(bar.fits J d).up _ (bar.fits J e) h (bar.mono h) x, f.every_up]
    exact eye_to T P b b d e ((liftPool T P).to_up _ (bar.mono h))
      (fun n => (P n).to_up _ h) _
  res {J N} h c d := by
    have b : Bits J := ⟨c.1.subset h, fun _ k => c.2 _ (h k)⟩
    rw [fromPoolMap, fromPoolMap, dite_eq_left b, dite_eq_left c]
    ext x
    simp only [Hom.comp_f, LinearMap.comp_apply]
    rw [(bar.fits J d).res _ (bar.fits N d) h (Set.image_mono h) x, f.every_res]
    exact eye_to T P b c d d ((liftPool T P).to_res (Set.image_mono h) _)
      (fun n => (P n).to_res h _) _

theorem fromPool_inj {J : Set (Paint K)} {d j} (b : Bits J)
    (i : Injective ((f.every (bar.f '' J) (bar.f d)).H j)) :
    Injective (((fromPool f).map J d).H j) := by
  simp only [fromPool, fromPoolMap, dite_eq_left b, Hom.comp_H]
  exact (Hom.quasi_of_bijective _ (eye T P b d).bij j).1.comp
    (i.comp (Hom.quasi_of_bijective _ ((bar.fits J d).bij F) j).1)

theorem fromPool_surj {J : Set (Paint K)} {d j} (b : Bits J)
    (i : Surjective ((f.every (bar.f '' J) (bar.f d)).H j)) :
    Surjective (((fromPool f).map J d).H j) := by
  simp only [fromPool, fromPoolMap, dite_eq_left b, Hom.comp_H]
  exact (Hom.quasi_of_bijective _ (eye T P b d).bij j).2.comp
    (i.comp (Hom.quasi_of_bijective _ ((bar.fits J d).bij F) j).2)

end Club
end D1
end OAI.NumberTheory.Langlands.BlochKato.TP
