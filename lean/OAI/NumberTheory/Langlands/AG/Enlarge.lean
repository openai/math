module

public import OAI.NumberTheory.Langlands.AG.PushPull

/-!
# Lemmas on bind and enlargement
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus

variable {k : Type} [Field k] {X : Space k}
variable [ChowBM k] [Biv (Space k)] [BMLaws (Space k)] [CycleAPI k]
variable {s u v : Set X.Pt} {w : Set (locus s).Pt}

namespace SupOp

lemma enlarge_bind (hs : IsClosed s) (hw : IsClosed w) (hu : IsClosed u) (hv : IsClosed v)
    (h : w ⊆ ptMap (incl s) ⁻¹' u) (e : u ⊆ v)
    (x : SupOp s) (y : SupOp w) :
    enlarge e (bind h x y) = bind (h.trans (Set.preimage_mono e)) x y := by
  have m := map_incl (t := u) (incl s) h
  have p := (proper hw).comp (proper hs)
  rw [← m] at p
  exact Op.post_post _ (p.of_comp (proper hu).rep) (proper_sub hu e) (proper hv).rep
    m (sub_incl e) rfl

end SupOp

namespace EO

variable {G : GD X}

lemma enlarge_bind (hs : Support G s) (hw : Support (G.restrict (incl s)) w)
    (hu : Support G u) (hv : Support G v) (h : w ⊆ ptMap (incl s) ⁻¹' u) (e : u ⊆ v)
    (x : EO G s) (y) :
    enlarge e (bind h x y) = bind (h.trans (Set.preimage_mono e)) x y := by
  apply ext'
  intro S P v' cv
  have cs := P.cut hs.stable
  have cw := (P.focus cs).cut hw.stable
  have cu := P.cut hu.stable
  rw [act_enlarge hu hv e P cu, act_bind hu hs hw h P cu cs cw,
    act_bind hv hs hw _ P cv cs cw]
  exact SupOp.enlarge_bind (cs.closed hs.closed) (cw.closed hw.closed)
    (cu.closed hu.closed) (cv.closed hv.closed) _ _ _ _

end EO
end OAI.NumberTheory.Langlands.AG
