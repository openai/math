import OAI.CategoryTheory.DG.CoherentSections.SectionSystem

/-!
If a lifted arrow is invertible on each singleton projection, it remains invertible
after transport along any context arrow.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.CoherentSections.SectionSystem
open _root_.CategoryTheory BarGluing

universe u v w
variable {J : Type u} [Category.{v} J] [HasProjections J]
  (S : SectionSystem.{w} J) {x y : J}

lemma leg_src (s : S.LiftedArrow x) (f : x ⟶ y) :
    (S.arrowVal (S.send s f)).src = S.objectVal (S.push (S.src s) f) := by
  rw [S.arrowVal_src, S.send_src]

lemma leg_dst (s : S.LiftedArrow x) (f : x ⟶ y) :
    (S.arrowVal (S.send s f)).dst = S.objectVal (S.push (S.dst s) f) := by
  rw [S.arrowVal_dst, S.send_dst]

lemma homogeneous_leg (s : S.LiftedArrow x)
    (h : ∀ p : UnaryProjection x, (S.arrowVal (S.send s p.map)).Homogeneous 0) (f : x ⟶ y) :
    (S.arrowVal (S.send s f)).Homogeneous 0 := by
  obtain ⟨z, p, a, hp, ha, rfl⟩ := HasProjections.factor f
  rw [S.send_comp, S.send_arrowVal _ ha]
  refine BundledGrassmannHom.Homogeneous.map (S.homogeneous _ (fun q => ?_)) _
  rw [← S.send_comp]
  exact h { obj := _
            map := p ≫ q.map
            good := Projects.comp_mem p q.map hp q.good
            size := q.size }

private lemma cancel_leg {s t : S.LiftedArrow x}
    (e : S.dst s = S.src t) (e' : S.dst t = S.src s)
    (p : ∀ q : UnaryProjection x, InversePair (S.arrowVal (S.send s q.map))
        (S.arrowVal (S.send t q.map)))
    (f : x ⟶ y) :
    (S.arrowVal (S.send s f)).compTotal (S.arrowVal (S.send t f)) =
      .one (S.arrowVal (S.send s f)).src := by
  obtain ⟨b, l, r, h⟩ := S.compose_exists s t e
  obtain ⟨c, m, n, k⟩ := S.refl_exists (S.src s)
  have v : b = c := by
    refine S.liftedArrow_ext b c (l.trans m.symm) ((r.trans e').trans n.symm) (fun q => ?_)
    rw [h, k, (p q).left_inv, S.leg_src]
  rw [← h, v, k, S.leg_src]

lemma inversePair_leg {s t : S.LiftedArrow x}
    (e : S.dst s = S.src t) (e' : S.dst t = S.src s)
    (p : ∀ q : UnaryProjection x, InversePair (S.arrowVal (S.send s q.map))
        (S.arrowVal (S.send t q.map)))
    (f : x ⟶ y) :
    InversePair (S.arrowVal (S.send s f)) (S.arrowVal (S.send t f)) :=
  ⟨S.homogeneous_leg s (fun q => (p q).homogeneous) f, S.homogeneous_leg t
      (fun q => (p q).homogeneous') f,
   by rw [S.leg_dst,e,S.leg_src],by rw [S.leg_dst,e',S.leg_src],
   S.cancel_leg e e' p f, S.cancel_leg e' e (fun q => (p q).flip) f⟩

lemma inverseOrSelf_exists (s : S.LiftedArrow x)
    (p : ∀ q : UnaryProjection x, Invertible (S.arrowVal (S.send s q.map))) :
    ∃ t, S.src t = S.dst s ∧ S.dst t = S.src s ∧
      ∀ {y : J} (f : x ⟶ y),
        InversePair (S.arrowVal (S.send s f)) (S.arrowVal (S.send t f)) := by
  obtain ⟨t, e, g, k⟩ := S.liftArrows (S.dst s) (S.src s)
    (fun q => inverseOrSelf (S.arrowVal (S.send s q.map)))
    (fun q => (p q).partner.at_dst.symm.trans (S.leg_dst ..))
    (fun q => (p q).partner.at_src.trans (S.leg_src ..))
  exact ⟨t, e, g, S.inversePair_leg e.symm g (fun q => by rw [k]; exact (p q).partner)⟩

lemma invertible_leg (s : S.LiftedArrow x)
    (p : ∀ q : UnaryProjection x, Invertible (S.arrowVal (S.send s q.map))) (f : x ⟶ y) :
    Invertible (S.arrowVal (S.send s f)) := by
  obtain ⟨_, _, _, k⟩ := S.inverseOrSelf_exists s p
  exact (k f).invertible

end CategoryTheory.DG.CoherentSections.SectionSystem

namespace CategoryTheory.DG
open _root_.CategoryTheory CoherentSections

universe v u w
variable {C : Type u} [SubstitutionSystem.{w} C]

def TermContext.singleton (x : TermContext C) (i : x.Pos) : UnaryProjection x where
  obj := ⟨1, fun _ => x.color i⟩
  map := x.pick (fun _ => i) (fun _ _ _ => Subsingleton.elim ..)
  good := TermContext.projects_pick _ (fun a b h => ((ne_of_lt h) (Subsingleton.elim ..)).elim)
  size := by
    change Nat.card (Fin 1) = 1
    simp

lemma TermContext.singleton_eq (x : TermContext C) (i : x.Pos) :
    x.singleton i = UnaryProjection.atSlot (x := x) i := by
  refine UnaryProjection.ext (ProjectionFrom.ext ?_)
  refine (TermContext.pick_live (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim ..)).trans
    (Eq.trans ?_ (ProjectionFrom.live_get x _).symm)
  exact Set.range_const

lemma TermContext.singleton_bijective (x : TermContext C) : Function.Bijective x.singleton := by
  rw [funext (x.singleton_eq)]
  exact UnaryProjection.at_bijective x

end CategoryTheory.DG

end

end OAI
