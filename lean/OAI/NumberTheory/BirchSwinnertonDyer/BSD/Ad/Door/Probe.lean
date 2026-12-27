module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail.TrailPoint

/-!
# Line paths as trails

Plus the central and auxiliary actions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Plate Common.TruncPath _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient

namespace Trail
variable {R S : Type} [CommRing R] [CommRing S]
  {a b c : R →+* ℂ}

/-- Trail of an arc. -/
def arc (r : Arc a b) : Trail a b :=
  Quotient.liftOn r path fun _ _ h => path_homotopic h

lemma arc_mk (p : Path a b) : arc (.mk p) = path p := rfl

lemma arc_refl : arc (.refl a) = refl a := path_refl

lemma arc_trans (r : Arc a b) (s : Arc b c) :
    arc (r.trans s) = (arc r).trans (arc s) := by
  induction r using Path.Homotopic.Quotient.ind
  induction s using Path.Homotopic.Quotient.ind
  exact path_trans ..

lemma arc_symm (r : Arc a b) : arc r.symm = (arc r).symm := by
  induction r using Path.Homotopic.Quotient.ind
  exact path_symm ..

lemma arc_map (r : Arc a b) (f : S →+* R) :
    arc (r.map (webMap f)) = (arc r).map f := by
  induction r using Path.Homotopic.Quotient.ind
  rfl

lemma map_symm (p : Trail a b) (f : S →+* R) :
    p.symm.map f = (p.map f).symm := rfl

lemma map_trans (p : Trail a b) (q : Trail b c) (f : S →+* R) :
    (p.trans q).map f = (p.map f).trans (q.map f) := rfl

lemma path_cast (r : Path a b) {a' b'} (ha : a'=a) (hb : b'=b) :
    path (r.cast ha hb) = (ofEq ha).trans ((path r).trans (ofEq hb.symm)) := by subst_vars; rfl

lemma pull_ofEq_symm (h : a=b) (p : Track b) :
    (ofEq h.symm).pull ((ofEq h).pull p) = p := by subst_vars; rfl

end Trail

namespace Strip
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (S : Strip K)
  {x y z : S.U}

lemma ardy : Ardy S.R := Ardy.of_embedding S.σ (algebraMap K S.R)
  (RingHom.smooth_algebraMap.mpr inferInstance)

lemma continuous_atPoint : Continuous S.atPoint :=
  continuous_ringHom_iff.mpr S.continuous_atPoint_apply

@[instance_reducible] def ptMap : C(S.U, S.R →+* ℂ) := ⟨_,S.continuous_atPoint⟩

def trail (r : Arc x y) : Trail (S.atPoint x) (S.atPoint y) :=
  Trail.arc (r.map S.ptMap)

lemma trail_mk (r : Path x y) :
    S.trail (.mk r) = Trail.path (r.map S.continuous_atPoint) := rfl

lemma trail_refl : S.trail (.refl x) = Trail.refl _ := Trail.arc_refl
lemma trail_symm (r : Arc x y) : S.trail r.symm = (S.trail r).symm := by
  induction r using Path.Homotopic.Quotient.ind
  rename_i r
  exact Trail.path_symm (r.map S.continuous_atPoint)

lemma trail_trans (r : Arc x y) (s : Arc y z) :
    S.trail (r.trans s) = (S.trail r).trans (S.trail s) := by
  unfold trail; rw [map_trans,Trail.arc_trans]

lemma trail_cast (r : Arc x y) {x' y'} (hx : x'=x) (hy : y'=y) :
    S.trail (r.cast hx hy) =
      (Trail.ofEq (congrArg S.atPoint hx)).trans
        ((S.trail r).trans (Trail.ofEq (congrArg S.atPoint hy.symm))) := by
  induction r using Path.Homotopic.Quotient.ind; subst_vars; rfl

lemma trail_map {T : Strip K} (f : T.R →+* S.R) (u : C(S.U,T.U))
    (h : ∀ x, (S.atPoint x).comp f = T.atPoint (u x))
    (r : Arc x y) :
    (S.trail r).map f = (Trail.ofEq (h x)).trans
      ((T.trail (r.map u)).trans (Trail.ofEq (h y).symm)) := by
  induction r using Path.Homotopic.Quotient.ind
  rename_i r
  let p := (r.map u.continuous).map T.continuous_atPoint
  let q := (r.map S.continuous_atPoint).map (webMap f).continuous
  change Trail.path q = Trail.trans _ ((Trail.path p).trans _)
  have : q = p.cast (h x) (h y) := Path.ext (funext fun _ => h _)
  rw [this]; exact Trail.path_cast p (h x) (h y)

lemma trail_map_cast {T : Strip K} (f : T.R →+* S.R) (u : C(S.U,T.U))
    (h : ∀ x, (S.atPoint x).comp f = T.atPoint (u x))
    (r : Arc x x) {w} (e : w = u x)
    (e' : (S.atPoint x).comp f = T.atPoint w) :
    (S.trail r).symm.map f = (Trail.ofEq e').pull
      (T.trail ((r.map u).cast e e)).symm := by
  subst w
  have hl : (r.map u).cast rfl rfl = r.map u := by induction r using Path.Homotopic.Quotient.ind; rfl
  rw [hl,Trail.map_symm,S.trail_map f u h,Trail.symm_trans,Trail.symm_trans,
    ← Trail.ofEq_symm,Trail.pull_def,Trail.trans_assoc]

/-- Inverse transport. -/
def spin (x : S.U) : Loop x →* Track (S.atPoint x) where
  toFun γ := (S.trail (Loop.arc γ)).symm
  map_one' := by rw [Loop.arc_one,trail_refl]; rfl
  map_mul' _ _ := by rw [Loop.arc_mul,trail_trans]; rfl

end Strip

namespace Latch

variable (B : Latch)

abbrev probe (t : Tip B.U) := B.minus.atPoint t.base
abbrev spin (t : Tip B.U) := B.minus.spin t.base
abbrev central := B.plus.atPoint B.zero
abbrev auxiliary := B.minus.atPoint B.one

abbrev centralAlg := B.K.val.toRingHom.comp B.center
abbrev auxiliaryAlg := B.K.val.toRingHom.comp B.aux
lemma central_eq : Trail.qb.comp B.centralAlg = B.central := B.atPoint_zero.symm
lemma auxiliary_eq : Trail.qb.comp B.auxiliaryAlg = B.auxiliary := B.atPoint_one.symm

lemma central_fix (g : B.G) (x) : g.val (B.centralAlg x) = B.centralAlg x :=
  g.property (B.center x)
lemma auxiliary_fix (g : B.G) (x) : g.val (B.auxiliaryAlg x) = B.auxiliaryAlg x :=
  g.property (B.aux x)

def centerGal : B.G →* Track B.central :=
  Trail.pointHom B.centralAlg B.central_eq B.G B.central_fix

def auxiliaryGal : B.G →* Track B.auxiliary :=
  Trail.pointHom B.auxiliaryAlg B.auxiliary_eq B.G B.auxiliary_fix

lemma continuous_centerGal : Continuous B.centerGal := Trail.continuous_pointHom ..
lemma continuous_auxiliaryGal : Continuous B.auxiliaryGal := Trail.continuous_pointHom ..

variable (t : Tip B.U) (a : Arc t.base B.one)

/-- Galois track via an arc to the auxiliary. -/
def atAux : B.G →* Track (B.probe t) :=
  (B.minus.trail a).pull.comp B.auxiliaryGal

lemma continuous_atAux : Continuous (B.atAux t a) :=
  (B.minus.trail a).continuous_pull.comp B.continuous_auxiliaryGal

lemma atAux_transport (g : B.G) {E : Web B.R} (he : E.Representable) (x) :
    (B.minus.trail a).act E he ((B.atAux t a g).act E he x) =
      (B.auxiliaryGal g).act E he ((B.minus.trail a).act E he x) :=
  (B.minus.trail a).pull_act ..

/-- Crossing from center to base via the given ray. -/
def cross : Trail B.central ((B.probe t).comp B.delete) :=
  (B.plus.trail (.mk t.ray)).trans (Trail.ofEq (B.atPoint_delete _).symm)

lemma cross_act {E : Web B.A} (he : E.Representable) :
    (B.cross t).act E he =
      (E.tr (t.ray.map B.plus.continuous_atPoint)).trans
        (E.cast (B.atPoint_delete _).symm) := by
  rw [cross,Trail.trans_act,Trail.ofEq_act]; rfl

lemma probe_power (e : ℕ+) :
    ((B.root e).probe (t.root e)).comp (B.power e) = B.probe t := t.root_atPoint e

lemma spin_delete : (B.spin t t.turn).map B.delete = 1 := by
  change (B.minus.trail (Loop.arc t.turn)).symm.map _ = _
  rw [Trail.map_symm,B.minus.trail_map B.delete B.incl B.atPoint_delete,
    t.turn_fill,B.plus.trail_refl,Trail.refl_trans]
  have aux {a b : B.A →+* ℂ} (h : a=b) :
      ((Trail.ofEq h).trans (Trail.ofEq h.symm)).symm = 1 := by subst_vars; rfl
  exact aux (B.atPoint_delete t.base)

lemma spin_power (e : ℕ+) :
    ((B.root e).spin (t.root e) (t.root e).turn).map (B.power e) =
      (Trail.ofEq (B.probe_power t e)).pull (B.spin t (t.turn^(e:ℕ))) := by
  have h := (B.root e).minus.trail_map_cast (B.power e) (B.powPoint e) (B.atPoint_power e)
    (Loop.arc (t.root e).turn) (t.root_base e).symm (B.probe_power t e)
  rw [t.root_turn] at h
  exact h

end Latch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
