module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttlePluck

/-!
# Tensor signature
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open CategoryTheory.Langlands

open ED
open scoped Ac

open ArithmeticIntersections Torsion Code

variable [Division] [TorsionData] [Phases]
  {T : Arith} {s : Scalar T}
  {C : Ac.{0}} [Tensor C] {g : TFun T.G C}
  {d e : Type} [Fintype d] [Fintype e]

variable {A : Diagram d T.B} {B : Diagram e T.B} {Z : Diagram (d ⊕ e) T.B}
    (k : Splitting (tensorBi T.B) Set.univ Set.univ A B Z)
    {X Y : C} {u : Mor (fiber g (A 0)) X} {v : Mor (fiber g (B 0)) Y}

def pivot : IsoA (Z 0) (A 0 ⊗ₒ B 0) :=
  k.isoAt (Set.mem_univ 0) (Set.mem_univ 0) (by simp)

variable [TorsionLaws] [InfiniteLaws]

lemma duet_pitch {p} {W V} (hw : 0 + Width.sq p = Width.sum W V)
    {a : P → Division.Arrow 0 W} {b : P → Division.Arrow 0 V}
    {F : P → Mor X X} {G : P → Mor Y Y}
    (ha : Signal (fun t => (fiber g).map (A.map (a t))) u F)
    (hb : Signal (fun t => (fiber g).map (B.map (b t))) v G)
    (he : ∀ t x, thetaAlong p t x = arEval (a t) (x ∘ Sum.inl) * arEval (b t) (x ∘ Sum.inr)) :
    Needle (Z.post (fiber g)) ((fiber g).map (pivot k).hom ≫ₐ pairAnchor g u v) p
      (fun t => F t ⊗ₐ G t) := by
  apply needle_iff.mpr
  refine (ha.pair hb).iso (i := (fiber g).iso (pivot k))
    (j := (fiber g).iso (k.isoAt trivial trivial hw)) fun t => Fits.map ?_ (fiber g)
  refine (by_eval Z (by simp) hw ?_).trans (k.fits trivial trivial trivial trivial (a t) (b t))
  rw [tuned]
  funext x
  rw [TorsionLaws.eval_box, he]

lemma duet (hA : s.Horizontal A) (hB : s.Horizontal B)
    {F : d → P → Mor X X} {G : e → P → Mor Y Y}
    (hu : Beacon (A.post (fiber g)) u F)
    (hv : Beacon (B.post (fiber g)) v G) :
    Beacon (Z.post (fiber g)) ((fiber g).map (pivot k).hom ≫ₐ pairAnchor g u v)
      (duetAmp F G) := by
  classical
  rintro (i|i)
  · refine duet_pitch k (a := fun t => arrowOf 0 (0 + Width.sq (Pi.single i 1))
      (thetaAlong (Pi.single i 1) t)) (b := fun _ => Division.id 0)
      (F := F i) (G := fun _ => aid Y) ?_ ?_ ?_ ?_
    · rw [zero_add, zero_add]
      apply Width.ext
      rintro (r|r) (s|s) <;> simp [Pi.single_apply]
    · exact needle_iff.mp (hu i)
    · simp only [hB.pencil.id 0 trivial]
      exact still v
    · intro t x
      rw [tuned, TorsionLaws.eval_id]
      simp [thetaAlong]
  · refine duet_pitch k (a := fun _ => Division.id 0)
      (b := fun t => arrowOf 0 (0 + Width.sq (Pi.single i 1)) (thetaAlong (Pi.single i 1) t))
      (F := fun _ => aid X) (G := G i) ?_ ?_ ?_ ?_
    · rw [zero_add, zero_add]
      apply Width.ext
      rintro (r|r) (s|s) <;> simp [Pi.single_apply]
    · simp only [hA.pencil.id 0 trivial]
      exact still u
    · exact needle_iff.mp (hv i)
    · intro t x
      rw [tuned, TorsionLaws.eval_id]
      simp [thetaAlong]

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
