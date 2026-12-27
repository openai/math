module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Trails at algebraic points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Plate CategoryTheory Filter _root_.Topology Topology

variable {R S : Type} [CommRing R] [CommRing S]
  {a : R →+* ℂ}
local notation "Ω" => AlgebraicClosure ℚ
abbrev qb := qbarComplex.toRingHom
variable (r : R →+* AlgebraicClosure ℚ) (ha : qb.comp r = a)
  (g : GalAbs ℚ) (h : ∀ x, g (r x) = r x)

lemma at_target (ha : qb.comp r = a) (h : ∀ x, g (r x) = r x) :
    (qb.comp g.toRingEquiv.toRingHom).comp r = a :=
  (RingHom.ext (fun x => congrArg qb (h x)) : _ = qb.comp r).trans ha

/-- Track element at an algebraic point, for g fixing the point. -/
def point (ha : qb.comp r = a) (h : ∀ x, g (r x) = r x) : Track a :=
  (ofEq ha.symm).trans ((gal r qb _).trans (ofEq (at_target r g ha h)))

lemma point_act {E : Web R} (he : E.Representable) (x : E.F a) :
    (point r g ha h).act E he x =
      E.cast (at_target r g ha h) (E.gal r qb _ (E.cast ha.symm x)) := by
  rw [point, trans_act, trans_act, ofEq_act, gal_act, ofEq_act]
  rfl

section
variable {f : R →+* S} (hf : f.IsEtCover)

lemma lift (ha : qb.comp r = a) (x : hf.web.F a) :
    ∃ y : S →+* Ω, y.comp f = r ∧ qb.comp y = x.val := by
  subst a
  exact hf.point_lift r qb x.property

lemma point_cover (x : hf.web.F a) (y : S →+* Ω) (hy : y.comp f = r)
    (e : qb.comp y = x.val) (s : S) :
    ((point r g ha h).act _ hf.representable x).val s = qb (g (y s)) := by
  have hx : hf.web.cast ha.symm x = ⟨qb.comp y,congrArg qb.comp hy⟩ := by
    rw [hf.web_cast]; exact Subtype.ext e.symm
  rw [point_act,hx,hf.web_gal _ _ _ y hy,hf.web_cast]; rfl

lemma point_extend_cover (x : hf.web.F a) (φ : ℂ →+* ℂ) (hφ : ∀ z, φ (qb z) = qb (g z)) :
    ((point r g ha h).act _ hf.representable x).val = φ.comp x.val := by
  obtain ⟨y,hy,e⟩ := lift r hf ha x
  ext s
  rw [point_cover _ _ _ _ _ _ y hy e,← e]
  exact (hφ _).symm
end

lemma point_one : point r 1 ha (fun _ => rfl) = 1 := by
  refine ext_cover fun hf => Equiv.ext fun x => Subtype.ext (RingHom.ext fun s => ?_)
  obtain ⟨y,hy,e⟩ := lift r hf ha x
  rw [point_cover _ _ _ _ _ _ y hy e]
  exact DFunLike.congr_fun e s

lemma point_mul (g' : GalAbs ℚ) (h' : ∀ x, g' (r x) = r x) :
    point r (g*g') ha (fun x => (congrArg g (h' x)).trans (h x)) = point r g ha h * point r g' ha h' := by
  refine ext_cover fun {T} _ {f} hf => Equiv.ext fun x => Subtype.ext (RingHom.ext fun s => ?_)
  obtain ⟨y,hy,e⟩ := lift r hf ha x
  let y' := g'.toRingEquiv.toRingHom.comp y
  have hy' : y'.comp f = r :=
    (congrArg g'.toRingEquiv.toRingHom.comp hy).trans (RingHom.ext h')
  have e' : qb.comp y' = ((point r g' ha h').act _ hf.representable x).val :=
    RingHom.ext fun t => (point_cover r ha g' h' hf x y hy e t).symm
  rw [mul_act_apply,point_cover _ _ _ _ _ _ y hy e,point_cover _ _ _ _ _ _ y' hy' e']
  rfl

variable (G : Subgroup (GalAbs ℚ)) (fix : ∀ g : G, ∀ x, g.val (r x) = r x)

def pointHom : G →* Track a where
  toFun g := point r g.val ha (fix g)
  map_one' := point_one r ha
  map_mul' g g' := point_mul r ha _ (fix g) _ (fix g')

lemma continuous_pointHom : Continuous (pointHom r ha G fix) := by
  refine continuous_cover fun g {T} _ {f} hf => ?_
  let := hf.web_finite a
  let p (g : G) := (pointHom r ha G fix g).act _ hf.representable
  suffices ∀ᶠ g' in 𝓝 g, ∀ x, p g' x = p g x by
    exact this.mono fun _ => Equiv.ext
  refine eventually_all.mpr fun x => ?_
  obtain ⟨y,hy,e⟩ := lift r hf ha x
  have he (g : G) (s : T) : (p g x).val s = qb (g.val (y s)) :=
    point_cover r ha _ (fix g) _ _ y hy e s
  suffices ∀ᶠ g' in 𝓝 g, ∀ z, p g' x = z → p g x = z by
    exact this.mono fun _ h => (h _ rfl).symm
  refine eventually_all.mpr fun z => ?_
  by_cases hz : p g x = z
  · exact .of_forall fun _ _ => hz
  obtain ⟨s,hs⟩ : ∃ s, (p g x).val s ≠ z.val s :=
    not_forall.mp (fun e => hz (Subtype.ext (RingHom.ext e)))
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (gal_eventually_eq g.val (y s))] with g' hg' hpg
  exact (hs (by rw [← hpg,he,he,hg'])).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail
