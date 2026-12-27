module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Sounding

/-!
# Isomorphism invariance of seam estimates

This enables different conventions for realizing slots. Transport
`Sunlit` or `Sounding` first, then apply the clock and precision APIs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter
open P2 P3.Vol BSD.Bound

variable {C : Context} {W : WX C}
variable {X Y : Daylit W} {d b c : W.T} {R S : W.arch.Cat}


variable {X' Y' : Daylit W}

namespace Sample
variable (r : Sample X d R) (s : Sample Y b S)
  (e : X ≅ X') (g : Y ≅ Y')

/-- Use sample on the isomorphic slot. -/
def slide : Sample X' d R :=
  r.pre ((Γiso e).app d).symm

lemma rel_slide : r.Rel (r.slide e) ((Γmap e.hom).app d) (𝟙 _) :=
  RepBy.Rel.symm (i := Iso.refl _) (r.rel_pre ((Γiso e).app d).symm)

lemma slide_shot {f : (Γ X).obj d ⟶ (Γ Y).obj b}
    {f' : (Γ X').obj d ⟶ (Γ Y').obj b}
    (z : f ≫ (Γmap g.hom).app b = (Γmap e.hom).app d ≫ f') (i : W.α) :
    (r.slide e).shot (s.slide g) i f' = r.shot s i f := by
  have h := congrArg (r.send (s.slide g)) z
  rw [RepBy.send_comp _ s, RepBy.send_comp _ (r.slide e),
    (r.rel_slide e).send,(s.rel_slide g).send,
    Category.comp_id,Category.id_comp] at h
  rw [shot,shot,h]

lemma slide_hom {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (s : Sample Y d S)
    (z : f ≫ g.hom = e.hom ≫ f') (i : W.α) :
    (r.slide e).shot (s.slide g) i ((Γmap f').app d) =
      r.shot s i ((Γmap f).app d) :=
  r.slide_shot s e g (by rw [← NatTrans.comp_app,← NatTrans.comp_app,
    ← Γmap_comp,← Γmap_comp,z]) i

lemma slide_see {f : X ⟶ X} {f' : X' ⟶ X'}
    (z : f ≫ e.hom = e.hom ≫ f') (i : W.α) :
    (r.slide e).see i f' = r.see i f :=
  r.slide_hom e e r z i

end Sample

variable {x y : W.I}

lemma Marked.of_iso (m : Marked X x) (e : X ≅ X') : Marked X' x :=
  m.imp fun _ k => k.of_iso e

lemma Watches.of_iso (m : Watches X x y) (e : X ≅ X') : Watches X' x y :=
  ⟨m.xmark.of_iso e,m.ymark.of_iso e,
    m.crossing.imp fun _ h => ⟨h.1.of_iso e,h.2⟩⟩

namespace MarkCRT

variable (h : MarkCRT X) (k : MarkCRT X') (m : Marked X x)
  (r : Sample X d R) (e : X ≅ X')

include h e

lemma of_iso : MarkCRT X' :=
  fun x a b p => (h x a b p).of_iso e

include k m

lemma slide_paint (i : W.α) (U : W.α → Zone) :
    (r.slide e).see i (paint X' x U) = r.see i (paint X x U) :=
  r.slide_see e (h.natural k m (m.of_iso e) _ _) i

lemma slide_dial :
    k.dial (m.of_iso e) (r.slide e) = h.dial m r :=
  funext fun i => Dial.ext (funext fun U => h.slide_paint k m r e i (fun _ => U))

lemma slide_pane (n : Marked X y) :
    k.pane (m.of_iso e) (n.of_iso e) (r.slide e) = h.pane m n r :=
  funext fun i => Pane.ext (congrFun (h.slide_dial k m r e) i)
    (congrFun (h.slide_dial k n r e) i)

end MarkCRT

namespace Sunlit

lemma of_iso (h : Sunlit X) (e : X ≅ X') : Sunlit X' := by
  have k := h.crt.of_iso e
  refine ⟨h.light,h.pm.of_iso e,k,
    fun p l m => (h.transfer p (l.of_iso e.symm) (m.of_iso e.symm)).of_iso e,
    ?_,?_,?_,?_⟩
  · intro x m d R r i U
    rw [← k.slide_paint h.crt m r e.symm,← k.slide_dial h.crt m r e.symm]
    exact h.see_paint _ _ i U
  · intro x m d R r
    rw [← k.slide_dial h.crt m r e.symm]
    exact h.weighed _ _
  · intro p l m n d R r i
    rw [← k.slide_pane h.crt m r e.symm n]
    exact h.covers p (l.of_iso e.symm) _ _ _ _
  · intro p l m n d R r
    rw [← k.slide_pane h.crt m r e.symm n]
    exact h.control p (l.of_iso e.symm) _ _ _

lemma slide_pane (h : Sunlit X) (k : Sunlit X') (m : Watches X x y)
    (r : Sample X d R) (e : X ≅ X') :
    k.pane (m.of_iso e) (r.slide e) = h.pane m r :=
  h.crt.slide_pane k.crt m.xmark r e m.ymark

end Sunlit

namespace Sounding

private lemma split_transport {D : Type*} [Category* D]
    {A B A' B' : D} {f : A ⟶ B} {g : A' ⟶ B'}
    (e : A ≅ A') (i : B ≅ B')
    (sq : f ≫ i.hom = e.hom ≫ g) (h : IsSplitMono f) :
    IsSplitMono g := by
  have z : g = e.inv ≫ f ≫ i.hom := by rw [sq]; simp
  rw [z]; infer_instance

private lemma sampled (e : X ≅ X') (h : ∃ R, Nonempty (Sample X d R)) :
    ∃ R, Nonempty (Sample X' d R) :=
  let ⟨_,⟨r⟩⟩ := h
  ⟨_,⟨r.slide e⟩⟩

private lemma sq_map (e : X ≅ X') (g : Y ≅ Y')
    {m : X ⟶ Y} {n : X' ⟶ Y'} (q : m ≫ g.hom = e.hom ≫ n) (d) :
    (Γmap m).app d ≫ (Γmap g.hom).app d =
      (Γmap e.hom).app d ≫ (Γmap n).app d := by
  rw [← NatTrans.comp_app,← NatTrans.comp_app,← Γmap_comp,← Γmap_comp,q]

lemma of_iso {m : X ⟶ Y} {n : X' ⟶ Y'}
    {p : Crossing W} {f : Cut W.P} (h : Sounding m p f d)
    (e : X ≅ X') (g : Y ≅ Y') (q : m ≫ g.hom = e.hom ≫ n) :
    Sounding n p f d := by
  have q' : n ≫ g.symm.hom = e.symm.hom ≫ m := by
    rw [← cancel_epi e.hom, ← Category.assoc, ← q]; simp
  have k := h.sun.of_iso g
  have w := h.watches.of_iso g
  obtain ⟨P,u⟩ := h.bound
  refine ⟨k,w,sampled e h.source,sampled e h.middle,sampled g h.target,
    split_transport ((Γiso e).app _) ((Γiso g).app _) (sq_map e g q _) h.split,P,?_⟩
  intro R S T r s t i b N φ z a pay law az
  have sq : sound n p f d ≫ (Γmap g.symm.hom).app _ =
      (Γmap e.symm.hom).app d ≫ sound m p f d := by
    rw [sound,sound,Category.assoc,sq_map e.symm g.symm q',← Category.assoc,
      (Γmap e.symm.hom).naturality,Category.assoc]
  rw [← k.slide_pane h.sun w t g.symm] at law
  rw [← s.slide_hom e.symm g.symm t q'] at az
  rw [← r.slide_shot t e.symm g.symm sq]
  exact u _ _ _ i _ _ _ _ _ pay law az

end Sounding
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
