module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Model
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Coord
/-!
# Fibre arrows on test rings

For base points s and t with values in T, an arrow is a homomorphism
of fibres over T/p. In order to have strict functoriality wrt
change of test ring, we implement this as a family rather than fixing
a presentation of the quotient by p.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

structure Base (p : ℕ) where
  R : Type
  K : Type
  [rRing : CommRing R]
  [kRing : CommRing K]
  π : R →+* K
  surj : Surjective π
  lifts {S : Type} [CommRing S] (s : R →+* S) (z : (p : S) = 0) :
    ∃ a : K →+* S, s = a.comp π
  A : AGp (Sp K)
  U : A.UVE
  coord : Coord U

attribute [instance] Base.rRing Base.kRing

variable {p : ℕ} {T D S S' : Type} [CommRing T] [CommRing D] [CommRing S] [CommRing S']
  {X Y Z W : Base p}

def Base.down (X : Base p) (s : X.R →+* S) (z : (p : S) = 0) : X.K →+* S :=
  (X.lifts s z).choose

lemma Base.factors (X : Base p) (s : X.R →+* S) (z : (p : S) = 0) :
    s = (X.down s z).comp X.π :=
  (X.lifts s z).choose_spec

lemma Base.uniq (X : Base p) {a b : X.K →+* S} (h : a.comp X.π = b.comp X.π) : a = b :=
  RingHom.ext (by rintro x; obtain ⟨u,rfl⟩ := X.surj x; exact DFunLike.congr_fun h u)

lemma Base.square (X : Base p) {s : X.R →+* T} {i : T →+* S} {a : X.K →+* S}
    {j : T →+* S'} {a' : X.K →+* S'}
    (e : i.comp s = a.comp X.π) (e' : j.comp s = a'.comp X.π)
    {φ : S →+* S'} (h : φ.comp i = j) :
    φ.comp a = a' :=
  X.uniq (by rw [RingHom.comp_assoc,← e,← RingHom.comp_assoc,h,e'])

@[ext (iff := false)]
structure Arrow (X Y : Base p) (s : X.R →+* T) (t : Y.R →+* T) where
  eval {S : Type} [CommRing S] (i : T →+* S) (z : (p : S) = 0)
    {a : X.K →+* S} {b : Y.K →+* S}
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π) :
    HomOver X.A a Y.A b
  nat {S S' : Type} [CommRing S] [CommRing S'] (i : T →+* S) (z : (p : S) = 0)
    {a : X.K →+* S} {b : Y.K →+* S}
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π)
    (j : T →+* S') (z' : (p : S') = 0)
    {a' : X.K →+* S'} {b' : Y.K →+* S'}
    (e' : j.comp s = a'.comp X.π) (d' : j.comp t = b'.comp Y.π)
    (φ : S →+* S') (h : φ.comp i = j) :
    eval j z' e' d' =
      (eval i z e d).bc φ (X.square e e' h) (Y.square d d' h)

namespace Arrow

variable {s : X.R →+* T} {t : Y.R →+* T} {u : Z.R →+* T} {w : W.R →+* T}
  {a : X.K →+* S} {b : Y.K →+* S} {c : Z.K →+* S}
  {s' : X.R →+* D} {t' : Y.R →+* D} {u' : Z.R →+* D}

lemma eval_congr (f : Arrow X Y s t) {i j : T →+* S}
    {z : (p : S) = 0} {e : i.comp s = a.comp X.π} {d : i.comp t = b.comp Y.π}
    {e' : j.comp s = a.comp X.π} {d' : j.comp t = b.comp Y.π}
    (h : i = j) :
    f.eval i z e d = f.eval j z e' d' := by subst j; rfl

lemma ext_red {i : T →+* S} (h : Reduction p i)
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π) {f g : Arrow X Y s t}
    (he : f.eval i h.kill e d = g.eval i h.kill e d) : f = g := by
  apply Arrow.ext
  funext S' _ j z' a' b' e' d'
  rw [f.nat i h.kill e d j z' e' d' _ (h.lift_comp j z'),he]
  rw [g.nat i h.kill e d j z' e' d' _ (h.lift_comp j z')]

def lift {i : T →+* S} (h : Reduction p i)
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π)
    (f : HomOver X.A a Y.A b) :
    Arrow X Y s t where
  eval j z _ _ e' d' :=
    f.bc _ (X.square e e' (h.lift_comp j z)) (Y.square d d' (h.lift_comp j z))
  nat j z _ _ e' d' j' z' _ _ e'' d'' φ w := by
    rw [HomOver.bc_bc]
    apply HomOver.bc_congr
    apply h.ext
    rw [h.lift_comp,RingHom.comp_assoc,h.lift_comp,w]

lemma eval_lift {i : T →+* S} (h : Reduction p i)
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π)
    (f : HomOver X.A a Y.A b) :
    (lift h e d f).eval i h.kill e d = f := by
  refine Eq.trans ?_ f.bc_id
  simp only [lift]
  apply f.bc_congr
  apply h.ext
  exact h.lift_comp ..

def bc (f : Arrow X Y s t) (φ : T →+* D) (hs : φ.comp s = s') (ht : φ.comp t = t') :
    Arrow X Y s' t' where
  eval i z _ _ e d :=
    f.eval (i.comp φ) z (by rw [RingHom.comp_assoc,hs,e]) (by rw [RingHom.comp_assoc,ht,d])
  nat i z _ _ e d j z' _ _ e' d' ψ h :=
    f.nat _ _ _ _ _ _ _ _ _ (by rw [← RingHom.comp_assoc,h])

lemma eval_bc (f : Arrow X Y s t) (φ : T →+* D) (hs : φ.comp s = s') (ht : φ.comp t = t')
    (i : D →+* S) (z : (p : S) = 0) (e : i.comp s' = a.comp X.π) (d : i.comp t' = b.comp Y.π) :
    (f.bc φ hs ht).eval i z e d =
      f.eval (i.comp φ) z (by rw [RingHom.comp_assoc,hs,e]) (by rw [RingHom.comp_assoc,ht,d]) :=
  rfl

lemma bc_congr (f : Arrow X Y s t) {φ ψ : T →+* D}
    {hs : φ.comp s = s'} {ht : φ.comp t = t'}
    {ks : ψ.comp s = s'} {kt : ψ.comp t = t'}
    (e : φ = ψ) :
    f.bc φ hs ht = f.bc ψ ks kt := by subst ψ; rfl

lemma bc_bc (f : Arrow X Y s t) (φ : T →+* D) (hs : φ.comp s = s') (ht : φ.comp t = t')
    {s'' : X.R →+* S} {t'' : Y.R →+* S}
    (ψ : D →+* S) (ks : ψ.comp s' = s'') (kt : ψ.comp t' = t'') :
    (f.bc φ hs ht).bc ψ ks kt =
      f.bc (ψ.comp φ) (by rw [RingHom.comp_assoc,hs,ks]) (by rw [RingHom.comp_assoc,ht,kt]) :=
  rfl

lemma bc_id (f : Arrow X Y s t) : f.bc (.id T) (RingHom.id_comp s) (RingHom.id_comp t) = f :=
  rfl

def comp (g : Arrow Y Z t u) (f : Arrow X Y s t) : Arrow X Z s u where
  eval i z _ _ e r :=
    let d := Y.factors (i.comp t) z
    (g.eval i z d r).comp (f.eval i z e d)
  nat i z _ _ e r j z' _ _ e' r' φ h := by
    dsimp only
    have d := Y.factors (i.comp t) z
    have d' := Y.factors (j.comp t) z'
    rw [g.nat i z d r j z' d' r' φ h,f.nat i z e d j z' e' d' φ h,
      HomOver.comp_bc _ _ _ _ (Y.square d d' h)]

lemma eval_comp (g : Arrow Y Z t u) (f : Arrow X Y s t)
    (i : T →+* S) (z : (p : S) = 0)
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π) (r : i.comp u = c.comp Z.π) :
    (g.comp f).eval i z e r = (g.eval i z d r).comp (f.eval i z e d) := by
  have := Y.uniq (d.symm.trans (Y.factors (i.comp t) z))
  subst b
  rfl

lemma bc_comp (g : Arrow Y Z t u) (f : Arrow X Y s t)
    (φ : T →+* D) (hs : φ.comp s = s') (ht : φ.comp t = t') (hu : φ.comp u = u') :
    (g.comp f).bc φ hs hu = (g.bc φ ht hu).comp (f.bc φ hs ht) := by
  subst t'
  rfl

lemma comp_assoc (h : Arrow Z W u w) (g : Arrow Y Z t u) (f : Arrow X Y s t) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

def same (X : Base p) {a b : X.K →+* S} (e : a = b) : HomOver X.A a X.A b :=
  e ▸ HomOver.id X.A a

/-- Identity arrow. -/
def id (X : Base p) (s : X.R →+* T) : Arrow X X s s where
  eval _ _ _ _ e d := same X (X.uniq (e.symm.trans d))
  nat _ _ a b e d _ _ a' b' e' d' φ h := by
    obtain rfl := X.uniq (e.symm.trans d)
    obtain rfl := X.uniq (e'.symm.trans d')
    exact (HomOver.id_bc φ (X.square e e' h)).symm

lemma eval_id (i : T →+* S) (z : (p : S) = 0) (e : i.comp s = a.comp X.π) :
    (id X s).eval i z e e = HomOver.id X.A a := rfl

lemma bc_arrow_id (φ : T →+* D) (hs : φ.comp s = s') :
    (id X s).bc φ hs hs = id X s' := rfl

lemma comp_id (f : Arrow X Y s t) : f.comp (id X s) = f := by
  apply Arrow.ext
  funext _ _ i z a b e d
  rw [eval_comp _ _ i z e e d, eval_id, HomOver.comp_id]

lemma id_comp (f : Arrow X Y s t) : (id Y t).comp f = f := by
  apply Arrow.ext
  funext _ _ i z a b e d
  rw [eval_comp _ _ i z e d d, eval_id, HomOver.id_comp]

instance : Add (Arrow X Y s t) where add f g := {
  eval i z _ _ e d := f.eval i z e d + g.eval i z e d
  nat i z _ _ e d j z' _ _ e' d' φ h := by
    rw [f.nat i z e d j z' e' d' φ h, g.nat i z e d j z' e' d' φ h, HomOver.add_bc]
}

lemma eval_add (f g : Arrow X Y s t) (i : T →+* S) (z : (p : S) = 0)
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π) :
    (f + g).eval i z e d = f.eval i z e d + g.eval i z e d := rfl

lemma bc_add (f g : Arrow X Y s t) (φ : T →+* D) (hs : φ.comp s = s') (ht : φ.comp t = t') :
    (f + g).bc φ hs ht = f.bc φ hs ht + g.bc φ hs ht := rfl

section lift
variable {i : T →+* S} (h : Reduction p i)
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π)

lemma lift_id : lift h e e (.id _ _) = id X s := by
  apply ext_red h e e
  rw [eval_lift,eval_id]

lemma lift_comp (r : i.comp u = c.comp Z.π)
    (g : HomOver Y.A b Z.A c) (f : HomOver X.A a Y.A b) :
    lift h e r (g.comp f) = (lift h d r g).comp (lift h e d f) := by
  apply ext_red h e r
  rw [eval_lift,eval_comp _ _ i _ e d r,eval_lift,eval_lift]

lemma lift_add (f g : HomOver X.A a Y.A b) :
    lift h e d (f + g) = lift h e d f + lift h e d g := by
  apply ext_red h e d
  rw [eval_lift,eval_add,eval_lift,eval_lift]

end lift
end Arrow
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
