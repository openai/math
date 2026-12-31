module

public import OAI.NumberTheory.Langlands.AG.Parameter.Relief.NearAtlas
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-! # Descending the atlas to a vertical line -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Parameter
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X U : Space k} {G : GD X}
    {A B : CommAlgCat.{0} k}


namespace Relief
variable {t : Parameter G} {f : U ⟶ X} (L : VLine (t.onChoices f))


structure Weave where
  silk : ELine G
  iso : (QC.pull (t.pour f)).obj silk.sheaf.val ≅ qc L
  shift {A : _} {x y : t.split f A} {a} (e : G.Edge a ((t.pour f).app x) ((t.pour f).app y)) (v) :
    iso.hom.app y (silk.sheaf.act e v) = act L e (iso.hom.app x v)

private lemma weave (h : t.ZarNear f) : Nonempty (Weave L) := by
  obtain ⟨M,i,p⟩ := (atlas L).exists_desc h.pour.fpqc
  refine ⟨⟨⟨M, ?_⟩, i, fun e => p e⟩⟩
  apply h.pour.fpqc.joint.hasRank
  intro _ A x
  exact ((line L).isLine x).equiv (QC.appEquiv i.symm x)

namespace Weave
variable {L} (w : Weave L)

def beam (x : X A) (hx : t.Fresh x) : w.silk.val.Frame x :=
  ⟨QC.appEquiv w.iso (Sum.inr ⟨x,hx⟩)⟩

lemma beam_at (x : X A) (hx : t.Fresh x) :
    w.iso.hom.app (Sum.inr ⟨x,hx⟩) (w.beam x hx).vec = (1 : A) :=
  (w.beam x hx).coeff_vec

def vline : VLine t where
  line := w.silk
  frame := w.beam
  map {A B x y} φ e hx hy := by
    subst y
    apply (w.iso.hom.app_bijective (Sum.inr ⟨_,hy⟩)).1
    erw [beam_at]
    refine (w.iso.hom.naturality φ (x := Sum.inr ⟨_,hx⟩) rfl _).trans ?_
    erw [beam_at]
    exact map_one φ.hom
  act {A x y a} e hx hy := by
    apply (w.iso.hom.app_bijective (Sum.inr ⟨_,hy⟩)).1
    erw [beam_at]
    refine (w.shift (x := Sum.inr ⟨_,hx⟩) (y := Sum.inr ⟨_,hy⟩) e _).trans ?_
    erw [beam_at]
    rfl

lemma compare : (t.RestrictV f w.vline).Rel L := by
  have h {A} {u v : U A} {a} (e : (G.restrict f).Edge a u v) (m) :
      w.iso.hom.app (.inl v) (w.silk.sheaf.act (e.push (G.restrictMap f)) m) =
        L.line.sheaf.act e (w.iso.hom.app (.inl u) m) := by
    obtain ⟨u',v',a,e'⟩ := a
    obtain ⟨rfl,rfl⟩ := e
    exact w.shift (x := .inl u') (y := .inl v') e' m
  refine ⟨EQC.mkIso ((QC.pull (t.inChoice f)).mapIso w.iso) (fun e => h e), ?_⟩
  intro A u hu
  let v := (w.beam (f.app u) hu).vec
  change w.iso.hom.app (.inl u) v = _
  have e : w.silk.sheaf.act (G.edge_id _) v = v := w.silk.sheaf.act_id v
  rw [← e]
  refine (w.shift (x := .inr ⟨_,hu⟩) (y := .inl u) (G.edge_id _) v).trans ?_
  unfold v
  erw [beam_at]
  rfl

end Weave
end Relief

lemma ZarNear.surjective {t : Parameter G} {f : U ⟶ X} (h : t.ZarNear f) :
    Function.Surjective (VDiv.pull (G.restrictMap f) (t.choicesAway f)) := by
  intro d
  induction d with | div L =>
    obtain ⟨w⟩ := Relief.weave L h
    exact ⟨w.vline.div, (VLine.div_eq_iff _ _).mpr w.compare⟩

end OAI.NumberTheory.Langlands.AG.Parameter
