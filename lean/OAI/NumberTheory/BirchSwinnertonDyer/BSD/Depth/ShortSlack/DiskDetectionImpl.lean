module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Old
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.LowerPowers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Detection


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.P3 Vol Germ Precision

namespace BSD.Depth.ShortSlack

variable {R : Probe} [R.Saturated] {S : ShortComplex (EntCat (Ban ℂ R))}
  {P : S ⟶ S} {s t u : Speed}
  (h : ShortSlack S s t u) (b : EndSlack P s t u)
  (i : Index) (D : Disk)

open Lv

variable {D} (g : Hol D)

private theorem focus {X Y : EntCat (Ban ℂ R)} {f : X ⟶ Y}
    (k : SpeedSlack f s t) : Slack ((g.coneCat _).map f) half s t := by
  obtain ⟨_, ⟨l, _, hl, h⟩, e⟩ := k.bound
  refine ⟨k.source, k.target, l, DBound.focus h g,
    fits_half.mpr (lt_of_le_of_lt ?_ e)⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) s.pos.le

/-- Detection after substitution. -/
theorem detected_sub
    (F : Entire (Ban ℂ R) ⥤ (i.site R).RAb) [F.Additive]
    (he : F = g.cone _ ⋙ reader i D)
    (hq : IdempotentOnH ((growth F).mapShortComplex.map P)) :
    Detected (h.compare F b) := by
  subst F
  let A := (g.coneCat _).mapShortComplex.map P
  let x : Detection.Stage A half s t u :=
    ⟨⟨_, focus_acts h.f.acts g⟩, ⟨_, focus_acts h.g.acts g⟩,
     ⟨_, focus_acts b.τ₁.acts g⟩, ⟨_, focus_acts b.τ₂.acts g⟩, ⟨_, focus_acts b.τ₃.acts g⟩⟩
  let c : Channel g i R := .canonical ..
  let Y : Detection.Fields A half (reader i D) :=
    ⟨c.nursery S.X₁, c.nursery S.X₂, c.nursery S.X₃,
     ⟨_, c.pools S.f⟩, ⟨_, c.pools S.g⟩,
     ⟨_, c.pools P.τ₁⟩, ⟨_, c.pools P.τ₂⟩, ⟨_, c.pools P.τ₃⟩⟩
  exact Detection.detect x Y
    ⟨focus g h.f, focus g h.g, focus g b.τ₁, focus g b.τ₂, focus g b.τ₃⟩ hq

variable (D)

theorem detected_disk
    (hq : IdempotentOnH ((growth (O i D)).mapShortComplex.map P)) :
    Lv.Detected (h.compare (O i D) b) :=
  h.detected_sub b i (Hol.self D) _ (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ f => by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (arcSelf i f).symm)) hq

end BSD.Depth.ShortSlack

end OAI.NumberTheory.BirchSwinnertonDyer
