module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBandRank

/-!
# Spectators and sectors on good bands

On a good band the sector operators respect peel coordinates. To
show this we use detection by restriction into shrinks supported on
or off the sector (and that restriction respects peeling the same
spectators).
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory Limits P2 Rays Time
variable {C : Context} {X X' Y Y' : Ribbon} {D : C.R.Rect}

namespace More
variable (h : More C X D Y) (h' : More C X' D Y') {p : Nat.Primes} {s : Times}
include h

lemma peel_bandTrim (g : X.Shrink X') (k l) :
    (X.peelB C D Y (.finite p) k l).map (X'.peelB C D Y' (.finite p) k l)
      (h.src.bandTrim h'.src p k l g) (𝟙 _) =
      h.tgt.bandTrim h'.tgt p k l (h.shrink h' g) :=
  (g.restrict.moves_same h h' |>.band _).app
    ((g.restrict.fits h.src h'.src _).refl k) ((g.restrict.fits h.src h'.src _).refl l)

lemma peel_bandPrism (hp : X.ShortAt p) (k l) (s : Times) :
    (X.peelB C D Y (.finite p) k l).map (X.peelB C D Y (.finite p) k l)
        ((h.src.bandPrism hp k l).cut s) (𝟙 _) =
      (h.tgt.bandPrism (h.shortAt hp) k l).cut s := by
  by_cases hs : IsSector X.star.face s
  swap
  · rw [h.src.bandPrism_junk _ _ _ hs, h.tgt.bandPrism_junk _ _ _ (h.star ▸ hs), Log.Knot.map_zero₁]
  have hys : IsSector Y.star.face s := h.star ▸ hs
  apply sub_eq_zero.mp
  refine h.tgt.bandTrim_detect (h.shortAt hp) _ hys ?_
  intro Y' hy' gy ht
  obtain ⟨X', h'⟩ : ∃ X', More C X' D Y' := ⟨_, h.after_shrink gy hy'⟩
  have gx := (h.shrink_iff h').mp gy
  have factor :
      (X.peelB C D Y (.finite p) k l).map (X.peelB C D Y (.finite p) k l)
        ((h.src.bandPrism hp k l).cut s) (𝟙 _) ≫
        h.tgt.bandTrim hy' p k l gy =
      (X.peelB C D Y (.finite p) k l).map (X'.peelB C D Y' (.finite p) k l)
        ((h.src.bandPrism hp k l).cut s ≫ h.src.bandTrim h'.src p k l gx) (𝟙 _) := by
    rw [← h.peel_bandTrim h' gx, (h.tightB _ k l).map_comp _ _ h.cross
      (h.src.over_B _ k l) (h.src.bandPrism_over hp k l s) h.over_specs.id, Category.id_comp]
  rw [Preadditive.sub_comp, sub_eq_zero, factor]
  rcases ht with hi | hd
  · rw [h.tgt.bandPrism_trim_of_times hy' _ _ _ gy hys hi,
      h.src.bandPrism_trim_of_times h'.src _ _ _ gx hs (h'.times ▸ hi),
      h.peel_bandTrim h' gx]
  · rw [h.tgt.bandPrism_trim_empty hy' _ _ _ gy hys hd,
      h.src.bandPrism_trim_empty h'.src _ _ _ gx hs (h'.times ▸ hd),
      Log.Knot.map_zero₁]

lemma peel_bandUnclip (hp : X.ShortAt p) (k l) (g : X.Clip X' s) :
    (X'.peelB C D Y' (.finite p) k l).map (X.peelB C D Y (.finite p) k l)
      (h.src.bandUnclip h'.src hp k l g) (𝟙 _) =
      h.tgt.bandUnclip h'.tgt (h.shortAt hp) k l (h.clip h' g) := by
  obtain ⟨f, hf, o⟩ := h.src.bandTrim_split_over h'.src p k l g.toShrink
  have rf :
      (X'.peelB C D Y' (.finite p) k l).map (X.peelB C D Y (.finite p) k l) f (𝟙 _) ≫
        h.tgt.bandTrim h'.tgt p k l (h.clip h' g).toShrink = 𝟙 _ := by
    rw [← h.peel_bandTrim h' g.toShrink, (h.tightB _ k l).map_comp _ _ h.cross
      (h.src.over_B _ k l) o h.over_specs.id, hf, Category.id_comp, (h'.tightB ..).map_id]
  rw [h.src.bandUnclip_eq _ hp k l g hf, h.tgt.bandUnclip_eq _ _ _ _ (h.clip h' g) rf,
    ← h.peel_bandPrism hp, (h.tightB _ k l).map_comp _ _ h.cross
      (h.src.over_B _ k l) o h.over_specs.id, Category.id_comp]

lemma prism_bMoves (hp : X.ShortAt p) (s : Times) :
    h.BMoves h (𝟙 _) ((h.src.finitePrism p).cut s) ((h.tgt.finitePrism p).cut s) := by
  refine h.canMove_id.of_app h _ _ fun k l => ?_
  have x := h.src.finitePrism_strict hp s
  have y := h.tgt.finitePrism_strict (h.shortAt hp) s
  exact ⟨k,l,x.refl k,x.refl l,y.refl k,y.refl l,h.peel_bandPrism hp k l s⟩

lemma unclip_bMoves (hp : X.ShortAt p) (g : X.Clip X' s) :
    h'.BMoves h (𝟙 _) (atFinite (h.src.unclip h'.src g) p)
      (atFinite (h.tgt.unclip h'.tgt (h.clip h' g)) p) := by
  refine h'.canMove_id.of_app h _ _ fun k l => ?_
  have x := h.src.unclip_strict h'.src g hp
  have y := h.tgt.unclip_strict h'.tgt (h.clip h' g) (h.shortAt hp)
  exact ⟨k,l,x.refl k,x.refl l,y.refl k,y.refl l,h.peel_bandUnclip h' hp k l g⟩

end More
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
