import OAI.Geometry.Skein.SignedDisk.MovieMap.MovingEnds
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Isotopy

/-!
The comparison at fixed ends intertwines the maps of an isotopy of tangles.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Lee.Diagram (OrientedBoundary)

open ResolutionCube MovieMap OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D L R : OrientedBoundary}

abbrev IsTangleFamily (x : PathTime → Tangle A B) :=
  Tangle.IsFamily (x ∘ parametrize)

abbrev reducedComplex (a : Tangle A B) := a.value .special

abbrev CubeHom (a b : Tangle A B) := HomologyMap (reducedComplex a) (reducedComplex b)

def NaturalAlong (x y : PathTime → Tangle A B) (a : Motion.CubeHom (x .lo) (y .lo))
    (b : Motion.CubeHom (x .hi) (y .hi)) :=
  ∀ {f : TransportIso .special (x .lo) (x .hi)} {g : TransportIso .special (y .lo) (y .hi)},
    RealizesTransport (x ∘ parametrize) f → RealizesTransport (y ∘ parametrize) g → Square f g a b

lemma IsTangleFamily.exists_realizesTransport {x : PathTime → Tangle A B} (h : IsTangleFamily x) :
    ∃ f : TransportIso .special (x .lo) (x .hi), RealizesTransport (x ∘ parametrize) f :=
  RealizesTransport.exists_transportIso _ h (congrArg x parametrize_start)
    (congrArg x parametrize_finish)

lemma transfer {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {X Y X' Y' U V U' V' : S.Obj}
    {x : S.Iso X X'} {y : S.Iso Y Y'} {u : S.Iso U U'} {v : S.Iso V V'}
    {k : S.Iso X U} {k' : S.Iso X' U'} {l : S.Iso Y V} {l' : S.Iso Y' V'}
    (left : Commutes k k' x u) (right : Commutes l l' y v)
    {a : S.cohomology X Y} {a' : S.cohomology X' Y'} (rear : Square x y a a')
    {b : S.cohomology U V} {b' : S.cohomology U' V'}
    (bot : Square k l a b) (top : Square k' l' a' b') :
    Square u v b b' := by
  have r := rear.trans top
  rw [left.eqn, right.eqn] at r
  have q := bot.symm.trans r
  rw [symm_trans_trans, symm_trans_trans] at q
  exact q

abbrev identityMap (a : Tangle A B) : Motion.CubeHom a a := (identityIso (reducedComplex a)).val

lemma NaturalAlong.one (x : PathTime → Tangle A B) :
    NaturalAlong x x (Motion.identityMap _) (Motion.identityMap _) := by
  intro f g hf hg
  rw [hg.unique hf]; exact Square.one _

section x

abbrev StackSquare {x x' : Tangle A B} {y y' : Tangle B C}
    (a : Motion.CubeHom x x') (b : Motion.CubeHom y y')
    {m : x.rightEnd = y.leftEnd} {m' : x'.rightEnd = y'.leftEnd}
    (c : Motion.CubeHom (x.stack y m .mid) (x'.stack y' m' .mid)) :=
  Square (BaseChange.stack .special x y m .mid) (BaseChange.stack .special x' y' m' .mid)
    (stackMaps a b) c

variable {x x' : PathTime → Tangle A B} {y y' : PathTime → Tangle B C}

def upper (x : PathTime → Tangle A B) (y : PathTime → Tangle B C)
    (m : ∀ t, (x t).rightEnd = (y t).leftEnd) (t) :=
  (x t).stack (y t) (m t) .mid

lemma NaturalAlong.stack
    (hx : IsTangleFamily x) (hx' : IsTangleFamily x') (hy : IsTangleFamily y)
      (hy' : IsTangleFamily y')
    (m : ∀ t, (x t).rightEnd = (y t).leftEnd) (m' : ∀ t, (x' t).rightEnd = (y' t).leftEnd)
    {a b d e} (u : NaturalAlong x x' a d) (v : NaturalAlong y y' b e)
    {c : Motion.CubeHom (upper x y m .lo) (upper x' y' m' .lo)}
    {f : Motion.CubeHom (upper x y m .hi) (upper x' y' m' .hi)}
    (bot : StackSquare a b c) (top : StackSquare d e f) :
    NaturalAlong (upper x y m) (upper x' y' m') c f := by
  intro _ _ h k
  obtain ⟨_, p⟩ := hx.exists_realizesTransport
  obtain ⟨_, p'⟩ := hx'.exists_realizesTransport
  obtain ⟨_, q⟩ := hy.exists_realizesTransport
  obtain ⟨_, q'⟩ := hy'.exists_realizesTransport
  exact transfer
    (p.stack q (AdjacentIntervals.plot_const .mid) rfl rfl (fun t => m (parametrize t)) h)
    (p'.stack q' (AdjacentIntervals.plot_const .mid) rfl rfl (fun t => m' (parametrize t)) k)
    (stackMaps_square (u p p') (v q q')) bot top

end x

section y

def sideIso {x : Tangle A B} {y : Tangle C D} {z : Tangle L R} {u v : PlanarRescaling}
    (h : Juxtaposed (x.place u) (y.place v) z) :
    HomologyIso (juxtapose h.left h.right (reducedComplex x) (reducedComplex y))
      (reducedComplex z) :=
  (sideIsos h.left h.right (BaseChange.place _ x u) (BaseChange.place _ y v)).trans (h.baseChange _)

abbrev JoinSquare {x x' : Tangle A B} {y y' : Tangle C D} {z z' : Tangle L R}
    {u v : PlanarRescaling}
    (h : Juxtaposed (x.place u) (y.place v) z)
    (h' : Juxtaposed (x'.place u) (y'.place v) z')
    (a : Motion.CubeHom x x') (b : Motion.CubeHom y y') (c : Motion.CubeHom z z') :=
  Square (sideIso h) (sideIso h') (sideMaps h.left h.right a b) c

variable {x x' : Tangle A B} {y y' : Tangle C D} {z z' : PathTime → Tangle L R}

abbrev IsRescalingFamily (u : PathTime → PlanarRescaling) := PlanarRescaling.plot (u ∘ parametrize)

lemma join_smooth {u v : PathTime → PlanarRescaling}
    (p : IsRescalingFamily u) (q : IsRescalingFamily v)
    (h : ∀ t, Juxtaposed (x.place (u t)) (y.place (v t)) (z t))
    {f : TransportIso .special (z .lo) (z .hi)}
    (g : RealizesTransport (z ∘ parametrize) f) :
    Commutes (sideIso (h .lo)) (sideIso (h .hi)) (identityIso _) f := by
  obtain ⟨_, a⟩ :=
    IsTangleFamily.exists_realizesTransport (x := fun t => x.place (u t)) (x.plot_const.place p)
  obtain ⟨_, b⟩ :=
    IsTangleFamily.exists_realizesTransport (x := fun t => y.place (v t)) (y.plot_const.place q)
  have i := Commutes.byY (h .lo).left (h .lo).right
    ((RealizesTransport.const _ x).place p (congrArg u parametrize_start) (congrArg u parametrize_finish) a)
    ((RealizesTransport.const _ y).place q (congrArg v parametrize_start) (congrArg v parametrize_finish) b)
  rw [sideIsos_identityIso] at i
  exact i.trans (a.split b g (fun t => h (parametrize t)))

lemma NaturalAlong.join {u v : PathTime → PlanarRescaling}
    (p : IsRescalingFamily u) (q : IsRescalingFamily v)
    (h : ∀ t, Juxtaposed (x.place (u t)) (y.place (v t)) (z t))
    (h' : ∀ t, Juxtaposed (x'.place (u t)) (y'.place (v t)) (z' t))
    (a : Motion.CubeHom x x') (b : Motion.CubeHom y y')
    {c d}
    (bot : JoinSquare (h .lo) (h' .lo) a b c)
    (top : JoinSquare (h .hi) (h' .hi) a b d) :
    NaturalAlong z z' c d :=
  fun f g => transfer (join_smooth p q h f) (join_smooth p q h' g) (.refl _) bot top

end y

variable {A' B' C' D' L' R' : OrientedBoundary}

def fixEnds (x : Tangle A B) (e : A = A') (f : B = B') : Tangle A' B' :=
  { x with west := e ▸ x.west, east := f ▸ x.east }

def recode {x y : Tangle A B} (a : Motion.CubeHom x y) (e : A = A') (f : B = B') :
    Motion.CubeHom (fixEnds x e f) (fixEnds y e f) := by
  subst A' B'; exact a

lemma stk_recode {x x' : Tangle A B} {y y' : Tangle B C}
    {m : x.rightEnd = y.leftEnd} {m' : x'.rightEnd = y'.leftEnd}
    {a : Motion.CubeHom x x'} {b : Motion.CubeHom y y'}
    {c : Motion.CubeHom (x.stack y m .mid) (x'.stack y' m' .mid)}
    (h : StackSquare a b c)
    (e : A = A') (f : B = B') (g : C = C') :
    StackSquare (m := m) (m' := m') (recode a e f) (recode b f g) (recode c e g) := by
  subst A' B' C'
  exact h

lemma split_fixEnds {x : Tangle A B} {y : Tangle C D} {z : Tangle L R}
    (h : Juxtaposed x y z) (e : L = L') (f : R = R') : Juxtaposed x y (fixEnds z e f) := by
  subst L' R'
  exact h

lemma join_recode {x x' : Tangle A B} {y y' : Tangle C D} {z z' : Tangle L R}
    {u v : PlanarRescaling}
    {h : Juxtaposed (x.place u) (y.place v) z}
    {h' : Juxtaposed (x'.place u) (y'.place v) z'}
    {a : Motion.CubeHom x x'} {b : Motion.CubeHom y y'} {c : Motion.CubeHom z z'}
    (k : JoinSquare h h' a b c)
    (e : L = L') (f : R = R') :
    JoinSquare (split_fixEnds h e f) (split_fixEnds h' e f) a b (recode c e f) := by
  subst L' R'; exact k

lemma identityMap_recode (x : Tangle A B) (e : A = A') (f : B = B') :
    recode (Motion.identityMap x) e f = Motion.identityMap _ := by
  subst A' B'; rfl

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Motion
