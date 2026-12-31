module

public import OAI.NumberTheory.Langlands.AG.IsEnvelope.Envelope
public import OAI.NumberTheory.Langlands.AG.BranchAPI
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Excisive envelopes with uniqueness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k]
variable {X Y Z : Space k}
variable {E : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}

/-- The envelope represents the functor of closed subbranches with clopen graph. -/
structure IsClassifier (f : Z ⟶ X) (i : Z ⟶ E) (p : E ⟶ X) : Prop
    extends IsEnvelope f i p where
  unique {J T : Space k} {a : J ⟶ Z} {j : J ⟶ T} {c d : T ⟶ E} :
    c ≫ p = d ≫ p → IsPullback a j i c → IsPullback a j i d → c = d

namespace IsEnvelope

/-- Picked graph, open and closed. -/
def mark (h : IsEnvelope f i p) : Z ⟶ pb f p :=
  pb.lift (𝟙 _) i (by rw [Category.id_comp,h.w])

lemma openImm_mark (h : IsEnvelope f i p) : OpenImm h.mark :=
  Diag.graph OpenImm h.diagonal h.w.symm

lemma closedImm_mark (h : IsEnvelope f i p) : ClosedImm h.mark :=
  ClosedImm.of_comp (g := pb.snd f p) h.closedImm
    ((h.branch.finiteMap.pb_snd p).affine.separated)

lemma lift_open (h : IsEnvelope f i p)
    {U T : Space k} {a : U ⟶ Z} {j : U ⟶ T} {b : T ⟶ X}
    (s : IsPullback a j f b)
    {J : Space k} (u : J ⟶ U) (hj : ClosedImm (u ≫ j)) (ho : OpenImm u) :
    ∃ c : T ⟶ E, c ≫ p = b ∧ IsPullback (u ≫ a) (u ≫ j) i c := by
  let e := pb.lift a j s.w
  have se : IsPullback e j (pb.snd f b) (𝟙 _) :=
    .of_right (by exact s) rfl (pb.isPullback ..)
  have := se.isIso_fst_of_isIso
  exact h.lift (by simp only [Category.assoc,s.w]) hj (ho.comp (.of_isIso e))


lemma base (h : IsEnvelope f i p)
    {Z' E' X' : Space k}
    {i' : Z' ⟶ E'} {p' : E' ⟶ X'} {f' : Z' ⟶ X'}
    {a : Z' ⟶ Z} {v : E' ⟶ E} {g : X' ⟶ X}
    (s : IsPullback a i' i v) (t : IsPullback v p' p g) (w : i' ≫ p' = f') :
    IsEnvelope f' i' p' := by
  have st : IsPullback a f' f g := by rw [← h.w, ← w]; exact s.paste_vert t
  refine ⟨h.branch.base st,w,h.closedImm.base s,Diag.base OpenImm h.diagonal t,?_⟩
  intro J T l j b el hj ho
  obtain ⟨c,ec,r⟩ := h.lift_open ((pb.isPullback f' b).paste_horiz st)
    (pb.lift _ _ el) hj ho
  change IsPullback (l ≫ a) j i c at r
  obtain ⟨d,rfl,ed⟩ := t.exists_lift _ _ ec
  refine ⟨d,ed,.of_right r (t.hom_ext ?_ ?_) s⟩
  · simpa only [Category.assoc, s.w] using r.w
  · simpa only [Category.assoc,ed,w] using el

/-- Lift a picked graph over a test. -/
lemma lift_from (h : IsEnvelope f i p)
    {Z' E' X' : Space k} {f' : Z' ⟶ X'}
    {a : Z' ⟶ Z} {g : X' ⟶ X} (s : IsPullback a f' f g)
    (i' : Z' ⟶ E') (p' : E' ⟶ X')
    (w : i' ≫ p' = f') (hc : ClosedImm i')
    (ho : OpenImm (Space.diagonal p')) :
    ∃ v : E' ⟶ E, v ≫ p = p' ≫ g ∧ IsPullback a i' i v :=
  h.lift_open ((pb.isPullback f' p').paste_horiz s)
    _ hc (Diag.graph OpenImm ho w.symm)

/-- Mark on a base change. -/
def baseMark (h : IsEnvelope f i p) {Z' X' : Space k} {f' : Z' ⟶ X'}
    {a : Z' ⟶ Z} {g : X' ⟶ X} (s : IsPullback a f' f g) :
    Z' ⟶ pb p g :=
  pb.lift (a ≫ i) f' (by rw [Category.assoc,h.w,s.w])

lemma sq_baseMark (h : IsEnvelope f i p) {Z' X' : Space k} {f' : Z' ⟶ X'}
    {a : Z' ⟶ Z} {g : X' ⟶ X} (s : IsPullback a f' f g) :
    IsPullback a (h.baseMark s) i (pb.fst p g) :=
  .of_bot (by rw [h.w]; exact s) rfl (pb.isPullback ..)

lemma baseChange (h : IsEnvelope f i p)
    {Z' X' : Space k} {f' : Z' ⟶ X'}
    {a : Z' ⟶ Z} {g : X' ⟶ X} (s : IsPullback a f' f g) :
    IsEnvelope f' (h.baseMark s) (pb.snd p g) :=
  h.base (h.sq_baseMark s) (pb.isPullback ..) rfl

end IsEnvelope


namespace IsClassifier

lemma base (h : IsClassifier f i p)
    {Z' E' X' : Space k}
    {i' : Z' ⟶ E'} {p' : E' ⟶ X'} {f' : Z' ⟶ X'}
    {a : Z' ⟶ Z} {v : E' ⟶ E} {g : X' ⟶ X}
    (s : IsPullback a i' i v) (t : IsPullback v p' p g) (w : i' ≫ p' = f') :
    IsClassifier f' i' p' where
  toIsEnvelope := h.toIsEnvelope.base s t w
  unique e r r' := t.hom_ext
    (h.unique (by simp only [Category.assoc,t.w]; rw [← Category.assoc,e,Category.assoc])
      (r.paste_horiz s) (r'.paste_horiz s)) e

lemma baseChange (h : IsClassifier f i p)
    {Z' X' : Space k} {f' : Z' ⟶ X'}
    {a : Z' ⟶ Z} {g : X' ⟶ X} (s : IsPullback a f' f g) :
    IsClassifier f' (h.baseMark s) (pb.snd p g) :=
  h.base (h.sq_baseMark s) (pb.isPullback ..) rfl

private lemma comp_eq (h : IsClassifier f i p)
    {E' : Space k} {i' : Z ⟶ E'} {v : E ⟶ E'} {u : E' ⟶ E}
    (e : v ≫ u ≫ p = p) (s : IsPullback (𝟙 _) i i' v) (t : IsPullback (𝟙 _) i' i u) :
    v ≫ u = 𝟙 E :=
  h.unique (by rw [Category.assoc,e,Category.id_comp]) (s.paste_horiz t) (by
    rw [Category.id_comp]; exact .of_id_fst)


/-- Unique up to unique isomorphism. -/
lemma iso (h : IsClassifier f i p)
    {E' : Space k} {i' : Z ⟶ E'} {p' : E' ⟶ X} (h' : IsClassifier f i' p') :
    ∃ e : E ≅ E', e.hom ≫ p' = p ∧ IsPullback (𝟙 _) i i' e.hom := by
  obtain ⟨u,eu,s⟩ := h.lift_from .of_id_fst i' p' h'.w h'.closedImm h'.diagonal
  obtain ⟨v,ev,t⟩ := h'.lift_from .of_id_fst i p h.w h.closedImm h.diagonal
  rw [Category.comp_id] at eu ev
  exact ⟨⟨v,u,h.comp_eq (by rw [eu,ev]) t s,h'.comp_eq (by rw [ev,eu]) s t⟩,ev,t⟩

lemma compare (h : IsClassifier f i p)
    {Z' E' X' : Space k} {i' : Z' ⟶ E'} {p' : E' ⟶ X'} {f' : Z' ⟶ X'}
    (h' : IsClassifier f' i' p')
    {a : Z' ⟶ Z} {g : X' ⟶ X} (s : IsPullback a f' f g) :
    ∃ v : E' ⟶ E, IsPullback v p' p g ∧ IsPullback a i' i v := by
  obtain ⟨e,he,t⟩ := h'.iso (h.baseChange s)
  refine ⟨e.hom ≫ pb.fst .., ?_, t.paste_horiz (h.sq_baseMark s)⟩
  rw [← he]
  have r : IsPullback e.hom (e.hom ≫ pb.snd ..) (pb.snd ..) (𝟙 _) := .of_horiz_isIso ⟨rfl⟩
  exact r.paste_horiz (pb.isPullback ..)

end IsClassifier


namespace IsEnvelope

/-- Around an affine test, an affine étale neighborhood lifting to the envelope
and inducing precisely the given branch. -/
lemma affine_test [BranchAPI k] (h : IsEnvelope f i p)
    {Z' : Space k} {a : Z' ⟶ Z} {g : Y ⟶ X} {q : Z' ⟶ Y}
    (s : IsPullback a q f g) (hy : IsAffine Y) :
    ∃ (B : CommAlgCat.{0} k) (b : Spec B ⟶ Y) (c : Spec B ⟶ E) (j : Z' ⟶ Spec B),
      Etale b ∧ c ≫ p = b ≫ g ∧ j ≫ b = q ∧ IsPullback a j i c := by
  obtain ⟨A,⟨e⟩⟩ := hy
  obtain ⟨B,j,d,r,hj,hd⟩ := ((h.branch.base s).comp (.of_isIso e.inv)).affine_lift
  have hb : Etale (d ≫ e.hom) := hd.comp (OpenImm.of_isIso _).etale
  have w : j ≫ d ≫ e.hom = q := by rw [← Category.assoc,r]; simp
  obtain ⟨c,t,u⟩ := h.lift_from s j _ w hj hb.etale_diag
  exact ⟨B,_,c,j,hb,t,w,u⟩


/-- The affine étale neighborhood lemma. -/
lemma affine_lift [BranchAPI k] (h : IsEnvelope f i p) (hx : IsAffine X) :
    ∃ (B : CommAlgCat.{0} k) (c : Spec B ⟶ E) (j : Z ⟶ Spec B),
      Etale c ∧ Etale (c ≫ p) ∧ IsPullback (𝟙 _) j i c := by
  obtain ⟨B,b,c,j,hb,e,_,s⟩ := h.affine_test .of_id_fst hx
  have hcp : Etale (c ≫ p) := by rw [e,Category.comp_id]; exact hb
  exact ⟨B,c,j,Diag.cancel Etale hcp h.diagonal.etale,hcp,s⟩

end IsEnvelope


variable (k) in
/-- Existence of classifiers for branches. -/
class ClassifierExists : Prop where
  out {Z X : Space k} {f : Z ⟶ X} : Branch f →
    ∃ (E : Space k) (i : Z ⟶ E) (p : E ⟶ X), IsClassifier f i p

end OAI.NumberTheory.Langlands.AG
