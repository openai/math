module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Toplight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Ready

/-!
# The lens condition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open Dia Cord Mesh Rig Hang
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)

abbrev viewBand (x : R →+* Qbar) (r : ℕ) (D : Dia (VI R)) :=
  band (space k a ha D) x r (2*r)

abbrev spot (x : R →+* Qbar) (v : meshAlg.V) := (placeAlg v).comp x

abbrev move (x : R →+* Qbar) (D : Dia (VI R))
    (p : Path (loomPoint a ha x) (loomPoint a ha x)) :=
  (space k a ha D).motion (.spec a archQ) ℚ p

abbrev look (x : R →+* Qbar) (r : ℕ) {D E : Dia (VI R)} (g : D ⟶ᵈ E) :
    FMap (viewBand k a ha x r E) (viewBand k a ha x r D) :=
  fun v => (visit k a ha (spot x v) g).sliceQ _

/-- Given a lift of the root and vanishing of the root along the cap,
obtain the fiberwise critical coordinates (and star value). -/
def Lens (r : ℕ) {m d : ℤ} (b : Beat m) {T D : Dia (VI R)}
    {c : footD R d ⟶ᵈ T} (f : c.cone ⟶ᵈ D) (t : Tip D) (q : ℤ) : Prop :=
  ∀ (x : R →+* Qbar) (e : FSec (viewBand k a ha x r D)),
    (∀ v, visit k a ha (spot x v) t.into (e v).val =
      ori k a ha (spot x v) (D.X t.cell) r) →
    (∀ v z, visit k a ha (spot x v) t.into (look k a ha x r f.ι v z).val = 0) →
    ∃ S : Sheet b (look k a ha x r f.ι),
      S.e = e ∧
      (∀ v p, S.Steps v ((move k a ha (spot x v) f.cone p).sliceQ (2*r))
        ((move k a ha (spot x v) D p).sliceQ (2*r))) ∧
      ∀ v, (S.V v b.star).val = (- (q : ℚ)) • visit k a ha (spot x v)
        (f.π.seq (tipoff c)) (ori k a ha (spot x v) ⟨0⟩ k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
