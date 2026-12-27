module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Peel

/-!
# Tape exteriority: graded square
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut
open BSD.P4.Snake

namespace BSD.P4.Maneuver

variable {ι T A B C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  {S : Scene ι T} {I J : Finset ι} {R : List (Edge ι)}

namespace Split
variable {p : Split T A B C D}



namespace Expo
variable {X : T ⥤ A} {Y : T ⥤ B} {Z : T ⥤ C} (e : p.Expo X Y Z)
  {u : Cut T} (a : p.Active u)

lemma slideSpot {t x y z : T} (a : p.Active u) (s : p.Spot t x y z) :
    p.Spot (t+u) (x+u) y (z+u) :=
  ⟨by rw [map_add, s.left, a.left],
   by rw [map_add, s.right, a.right, add_zero],
   by rw [map_add, s.joint, a.joint]⟩

def slide : p.Expo (tw X u) Y (tw Z u) where
  app t := e.spot (slideSpot a (.native (t := t)))
  naturality h := e.spot_naturality _ _ (add_le_add_left h _) (homOfLE _) _ (homOfLE _)

lemma slide_spot {t x y z : T} (s : p.Spot t x y z) :
    (e.slide a).spot s = e.spot (slideSpot a s) := by
  obtain ⟨rfl, rfl, rfl⟩ := s
  rfl

lemma slide_leg :
    e.Leg (e.slide a) (outMul X u) (outMul Z u) := by
  intro t
  have h (w : T) : w ≤ w + u := le_add_of_nonneg_right u.property
  have k := e.spot_naturality .native (slideSpot a .native)
    (h t) (homOfLE (h _)) (𝟙 _) (homOfLE (h _))
  rw [Y.map_id, spot_native] at k
  exact k

end Expo

namespace Minus
variable [LinearOrder ι]
variable {X : NegSys S A J} {Y : Bundle S B} {Z : NegSys S C J} (g : p.Minus X Y Z)

/-- On *all twists*, via the pulled tuple property. Parallel to
`NegSys.Bridge.gr`, here using spot naturality. -/
lemma crease {j} (w : Snoc I J j) (a : p.Active (S.div I j)) :
    g.tuple.Leg ((g.v w.mem).slide a) (X.step w).gr (Z.step w).gr := by
  apply (Expo.leg_iff _ _ g.calm).mpr
  apply X.pull_ext g.bridge.left (Stiff.pull g.bridge.right ((Z.v w.mem).twist _))
  intro i hi
  erw [g.bridge.leg_assoc, ← (p.P g.calm).u.map_comp_assoc, ← p.Q.u.map_comp]
  rcases w.cases hi with hi' | rfl
  · erw [X.step_old w hi', Z.step_old w hi']
    simp
  · erw [(X.step w).comm, (Z.step w).comm]
    exact (Expo.leg_iff _ _ g.calm).mp ((g.v hi).slide_leg a)

open NegSys.Yarn

abbrev band (m b : ℤ) : p.Minus (X.band m b) Y (Z.band m b) :=
  g.sub rib_sub

variable {m b : ℤ} (q : Dot J m b)
  (a : p.Spot (S.prev J q.i) (S.prev J q.i) 0 (S.prev J q.i))

lemma crease_spun :
    p.F.map (spun X [] q) (𝟙 (Y.obj.obj 0)) ≫ ((g.v q.mem).spot a).hom =
      ((g.band m b).tuple.spot .zero).hom ≫ p.H.map (spun Z [] q) := by
  let u := tick (S := S) q
  have h : (0:T)+u = S.prev J q.i := tick_eq q
  have act : p.Active (S.div (rib J m (b+1)) q.i) := by
    rw [zero_add] at h
    change p.Spot u u 0 u
    rwa [h]
  have k := ((g.band m b).crease q.snoc act).spot .zero
  erw [Expo.slide_spot] at k
  have eq := (g.v q.mem).spot_naturality (Expo.slideSpot act .zero) a
    h.le (eqToHom h) (𝟙 _) (eqToHom h)
  rw [Y.obj.map_id] at eq
  erw [spun_nil, spun_nil, ← Category.comp_id (𝟙 (Y.obj.obj 0)), BiAdd.map_comp,
    Category.assoc, eq, ← Category.assoc, k, Category.assoc, ← p.H.map_comp]

variable (n : p.U.CalmNeg X) (r : p.flip.ActiveSlot S R)

lemma slot_spun :
    p.F.map (spun X [] q) (𝟙 ((Y.slot R).obj 0)) ≫
        (((g.v q.mem).flip.slot (n q.mem) r).spot a.flip).hom =
      (((g.band m b).tuple.flip.slot ((n.sub rib_sub).tuple) r).spot .zero).hom ≫
        p.H.map (spun Z R q) := by
  let c : p.U.Calm (X.band m b).tuple.obj := (n.sub rib_sub).tuple
  let f := (Y.π R).app 0
  let x := (X.band m b).tuple.obj.obj 0
  have e : Epi (p.F.map (𝟙 x) f) := by
    have co : PreservesFiniteColimits (p.F.left x) := (p.exact₂ (c 0)).2
    have : Epi f := inferInstance
    exact (p.F.left x).map_epi f
  have source := ((g.band m b).tuple.flip.π_slot c r).spot .zero
  have target := ((g.v q.mem).flip.π_slot (n q.mem) r).spot a.flip
  erw [Expo.flip_spot _ a] at target
  erw [(g.band m b).tuple.flip_spot .zero] at source
  apply (cancel_epi (p.F.map (𝟙 x) f)).mp
  have swap : p.F.map (𝟙 x) f ≫ p.F.map (spun X [] q) (𝟙 _) =
      p.F.map (spun X [] q) (𝟙 _) ≫ p.F.map (𝟙 _) f := by
    erw [BiAdd.comp_map, BiAdd.comp_map, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
  erw [← Category.assoc, swap, Category.assoc, target, ← Category.assoc, crease_spun,
    Category.assoc, ← p.H.map_comp, ← π_spun', p.H.map_comp, ← Category.assoc, ← source]
  exact Category.assoc ..

abbrev knot := (((g.tuple.flip.slot n.tuple r)).spot .zero)

abbrev lap (m b : ℤ) : p.F.obj ((X.tape0 m).F b) ((Y.slot R).obj 0) ≅
    p.H.obj (((coil Z m b).slot R).obj 0) :=
  (g.band m b).knot (n.sub rib_sub) r

variable (h : Forest R)

lemma lap_inc (m b : ℤ) :
    (g.lap n r m b).hom ≫ p.H.map ((Z.tape m h).inc b) =
      p.F.map ((X.tape0 m).inc b) (𝟙 _) ≫ (g.knot n r).hom := by
  exact ((Expo.Square.moved (u := NegSys.Yarn.inc Z m b)
    (g.res rib_sub).flip ((n.sub rib_sub).tuple) n.tuple r).spot .zero).symm

/-- A candidate exterior pairing on the graded pieces
can be used in Thread if it's the one via the spindles. -/
lemma lap_proj
    (gr : p.F.obj ((X.tape0 m).G b) ((Y.slot R).obj 0) ⟶ p.H.obj ((Z.tape m h).G b))
    (hg : gr ≫ p.H.map (Z.spindle h q).hom =
      p.F.map (X.spindle0 q).hom (𝟙 _) ≫
        (((g.v q.mem).flip.slot (n q.mem) r).spot a.flip).hom) :
    (g.lap n r m b).hom ≫ p.H.map ((Z.tape m h).proj b) =
      p.F.map ((X.tape0 m).proj b) (𝟙 _) ≫ gr := by
  rw [← cancel_mono (p.H.map (Z.spindle h q).hom), Category.assoc, Category.assoc,
    hg, BiAdd.comp_map_assoc, Category.id_comp, ← p.H.map_comp, X.proj_spindle0,
    Z.proj_spindle]
  exact (g.slot_spun q a n r).symm

end Minus
end Split
end BSD.P4.Maneuver

end OAI.NumberTheory.BirchSwinnertonDyer
