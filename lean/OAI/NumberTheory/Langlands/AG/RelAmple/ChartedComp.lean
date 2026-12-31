module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.DescentAPI
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Composition law over charted base
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory QC Space Filter

variable {k : Type} [Field k] [ChartedAPI k] [AmpleAPI] [AmpleDescent]
  {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} {L : Line X} {M : Line Y}

lemma RelAmple.eventually_comp_charted (hf : RelAmple f L) (hg : RelAmple g M)
    (hz : Charted Z) :
    ∀ᶠ n : ℤ in atTop, RelAmple (f ≫ g) (L.mul ((M.pull f).pow n)) := by
  obtain ⟨Z',i,p,s⟩ := hz.atlas
  have j : FpqcJoint (fun _ : Unit => i) :=
    .of_flat_lfp (fun _ => p.etale.smooth.flat)
      (fun _ => p.etale.smooth.locallyFinitePresentation) (fun z => ⟨(),s z⟩)
  have a := pb.isPullback g i
  have b := pb.isPullback f (pb.fst g i)
  have c := b.flip.paste_horiz a.flip
  have := p.domain.qcSepScheme
  filter_upwards [(hf.base b).eventually_comp (hg.base a)] with n hn
  refine RelAmple.of_fpqcJoint ?_ j (fun _ =>
    RelAmple.factor c.flip ?_ (pb.isPullback ..) (𝟙 _) (Category.id_comp _))
  · exact hf.representable.relFpqc.comp hg.representable.relFpqc
  · have e : (M.pull f).pull (pb.fst f (pb.fst g i)) =
        (M.pull (pb.fst g i)).pull (pb.snd f (pb.fst g i)) :=
      congrArg M.pull b.w
    rwa [Line.pull_mul,Line.pull_pow,e]

end OAI.NumberTheory.Langlands.AG
