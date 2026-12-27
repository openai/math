module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Ibis.Recover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open CategoryTheory P3.Vol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]

/-- Mixing jet entries through N² coefficients in the translated chart
to recover the disk jet at precision N. -/
structure FanTail (W : C) (x c r : ℂ) (d : ℕ → ℕ) where
  mix (n : ℕ) (s t : JetIx (d n)) (a b : (quadratic x).Ix n) : ℝ
  bound (n s t a b) : |mix n s t a b| ≤ 1
  tail {I : Type} (f : I → ℕ) {lo hi w : I → ℝ} {F : I → Series W W}
    (hl : Poly (fun i => ell (f i)) lo) (hh : Poly (fun i => ell (f i)) hi)
    (hb : ∀ i, 0 ≤ lo i)
    (ha : PMWeight (fun i => ell (f i)) lo hi w F) (s t : ∀ i, JetIx (d (f i))) :
    Weight (fun i => ell (f i)) (fun i => w i - f i) (fun i =>
      P3.Jensen.bigJet (F i) c r _ (s i) (t i) -
        ∑ a, ∑ b, mix (f i) (s i) (t i) a b • (quadratic x).block (f i) (F i) a b)

open Ibis in
theorem WithinPlot.tail [CostLinear ℝ C] {x c r} (h : WithinPlot x c r) (W : C)
    (d : ℕ → ℕ) (hd : Moderate (fun n : ℕ => ell n) (fun n => d n)) :
    Nonempty (FanTail W x c r d) := by
  obtain ⟨g,ρ,hρ,hlt,hg,hsmall,he⟩ := insert_disk h
  refine ⟨⟨fun _ s t a b => feed g s t a b, ?_, ?_⟩⟩
  · exact fun _ _ _ _ _ => feed_unit hg (fun z hz => (hsmall z hz).trans hlt.le) ..
  · intro I f lo hi w F hl hh hb ha s t
    simp only [← quill_affine]
    exact recover (hol_traj ..) (hol_affine ..) hg hρ hlt hsmall he
      (N := f) (by growth_bound) (hd.comp f) hl.moderate hh.moderate
      (r := fun i => bill (lo i) (hi i) x) (by unfold bill; growth_bound)
      (fun i _ ht => edge_bill _ (fun _ => hb i) ht) ha ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
