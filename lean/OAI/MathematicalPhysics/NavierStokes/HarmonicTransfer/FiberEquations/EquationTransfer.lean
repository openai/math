module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.TransferringLayerEquations

/-!
# Equation transfer

The main statements are `Pull.Scales.laws` (and `meets`, in Covary), and
their specializations to `Flat` when the units aren't changing. The
`Scales` versions include the nontrivial change between coordinates
of A14 and the neck; `Flat` covers in particular changing base domain
and playing out angular modes. Everything local in the base.

The logic is that differentiation and algebra give the transformation
of expressions: the source terms read as weighted target terms.
Then, when two source terms agree and their weights are the same,
cancellation gives agreement on the target. No injectivity of field
evaluation is needed at this step.

## Transfer of the particle and thread derivatives and continuity

The nonconstant meridian scale J cancels in both directional derivatives
on scalars. For transport as a vector (the `wx` equation in `Strung`),
there will be a cancellation of the meridian derivative of J as well.
In continuity, J and its reciprocal Ji cancel within the expression
being differentiated in x.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

namespace Pull.Scales

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]
variable {X' B' L' E' : Type} [NormedCommRing B'] [NormedAlgebra 𝓒 B']
  [NormedCommRing L'] [NormedAlgebra 𝓒 L'] [NormedCommRing E'] [NormedAlgebra 𝓒 E']
variable {p : Page X B L E} {p' : Page X' B' L' E'} {s : Set X}
  {c : Pull p p'}

variable [TopologicalSpace X'] [p'.Sound]
  {u : UnitsOf B'} (hc : c.Scales u)
include hc

lemma cancel_pair (x y : L') :
    p'.Layer c.region ((p'.lift u.J * x) * (p'.lift u.Ji * y)) (x * y) := by
  rw [mul_mul_mul_comm]
  exact (hc.invL.mul .refl).right (one_mul _)

variable {w : Wall B} {w' : Wall B'}
  (hw : c.WallRel w (u.wall w'))
  {l : Film L} {l' : Film L'} {t : Thread L} {t' : Thread L'}
  (hl : c.FilmRel l ((u.via p'.lift).film l'))
  (ht : c.ThreadRel t ((u.via p'.lift).thread t'))
  {α : 𝓒} {f : L} {f' : L'}

include hl in
lemma D (hf : c.Layer f f') : c.Layer (p.D l f) (u.time⁻¹ • p'.D l' f') := by
  have hx : c.Layer (l.u * p.dxL f) (u.time⁻¹ • (l'.u * p'.dxL f')) :=
    (mulSU hl.u (hc.dxL hf)).trans ((hc.cancel_pair _ _).smul _)
  exact addS (addS (addS (hc.dtL hf) hx) (mulSU hl.v (hc.daL hf))) (mulSU hl.w (hc.dq hf))

include ht in
lemma along (hf : c.Layer f f') : c.Layer (p.along t f) (p'.along t' f') :=
  (((ht.wx.mul (hc.dxL hf)).trans (hc.cancel_pair _ _)).add
    (ht.wa.mul (hc.daL hf))).add (ht.wq.mul (hc.dq hf))

include hl in
lemma DS (hf : c.Layer f (α • f')) : c.Layer (p.D l f) ((α * u.time⁻¹) • p'.D l' f') :=
  (hc.D hl hf).right (by rw [p'.D_smul, smul_smul, mul_comm u.time⁻¹])

include ht in
lemma alongS (hf : c.Layer f (α • f')) : c.Layer (p.along t f) (α • p'.along t' f') :=
  (hc.along ht hf).right (p'.along_smul ..)

/-! ## Continuity -/

lemma dh_Ji {d} (hd : p'.Base c.region (p'.dh d u.J) 0) :
    p'.Base c.region (p'.dh d u.Ji) 0 := by
  have h := hc.inv.dh hc.patch d
  rw [p'.dh_mul, Leibniz.one (p'.dh_mul d)] at h
  apply Page.Base.cancel_mul (hc.inv.left (mul_comm ..))
  rw [mul_zero]
  refine Page.Base.trans ?_ h
  exact ((hd.symm.mul .refl).add .refl).left (by rw [zero_mul, zero_add])

lemma dhL_mul_Ji {d} (hd : p'.Base c.region (p'.dh d u.J) 0) (x : L') :
    p'.Layer c.region (p'.dhL d (p'.lift u.Ji * x)) (p'.lift u.Ji * p'.dhL d x) := by
  rw [p'.dhL_mul, p'.dhL_lift]
  exact ((((hc.dh_Ji hd).lift hc.patch.sub).mul .refl).add .refl).right
    (by rw [map_zero, zero_mul, zero_add])

include hl in
lemma mass_flux : c.Layer (l.m * l.u) ((u.len ^ 3 * u.time⁻¹) • (l'.m * l'.u)) := by
  refine (mulSS hl.m hl.u).trans (Page.Layer.smul ?_ _)
  exact ((hc.cancel_pair l'.u l'.m).left (mul_comm ..)).right (mul_comm ..)

include hl in
lemma continuity : c.Layer (p.continuity l)
    ((u.len ^ 3 * u.time⁻¹) • (p'.lift u.Ji * p'.continuity l')) := by
  refine addW (addW (addW ?_ (hc.dxLS (hc.mass_flux hl))) ?_) ?_
  · exact (hc.dtLS hl.m).trans ((hc.dhL_mul_Ji (d := .time) hc.dt_J _).smul _)
  · exact (hc.daLS (mulWS hl.m hl.v)).trans ((hc.dhL_mul_Ji (d := .angle) hc.da_J _).smul _)
  · exact (hc.dqS (mulWS hl.m hl.w)).right (by
      dsimp only [UnitsOf.via]
      rw [p'.dq_mul, p'.dq_lift, zero_mul, zero_add])

/-! ## Thread transport -/

lemma D_J (l' : Film L') :
    p'.Layer c.region (p'.D l' (p'.lift u.J)) (l'.u * p'.dxL (p'.lift u.J)) := by
  rw [Page.D, p'.dtL_lift, p'.daL_lift, p'.dq_lift, mul_zero, add_zero]
  exact (((hc.dt_J.lift hc.patch.sub).add .refl).add
    (.mul .refl (hc.da_J.lift hc.patch.sub))).right
      (by rw [map_zero, zero_add, mul_zero, add_zero])

lemma along_J (t' : Thread L') :
    p'.Layer c.region (p'.along t' (p'.lift u.J)) (t'.wx * p'.dxL (p'.lift u.J)) := by
  rw [Page.along, p'.daL_lift, p'.dq_lift, mul_zero, add_zero]
  exact (Page.Layer.refl.add (.mul .refl (hc.da_J.lift hc.patch.sub))).right
    (by rw [map_zero, mul_zero, add_zero])

lemma bracket_J (l' : Film L') (t' : Thread L') :
    p'.Layer c.region
      (p'.D l' (p'.lift u.J * t'.wx) - p'.along t' (p'.lift u.J * l'.u))
      (p'.lift u.J * (p'.D l' t'.wx - p'.along t' l'.u)) := by
  rw [p'.D_mul, p'.along_mul]
  exact ((((hc.D_J l').mul .refl).add .refl).sub
    (((hc.along_J t').mul .refl).add .refl)).right (by ring)

include hl ht in
lemma bracket :
    c.Layer (p.D l t.wx - p.along t l.u)
      (u.time⁻¹ • (p'.lift u.J * (p'.D l' t'.wx - p'.along t' l'.u))) :=
  (subS (hc.D hl ht.wx) (hc.alongS ht hl.u)).trans ((hc.bracket_J l' t').smul _)

/-! ## Physical vector quantities -/

variable [TopologicalSpace X] [p.Sound]
include hw

include hl in
lemma velocity : c.TripL (p.velocity w l) (u.speed • p'.velocity w' l') :=
  ⟨hc.DS hl (hc.r hw hl.h), hc.DS hl (hc.z hw hl.h), mulSS (hc.r hw hl.h) hl.v⟩

include hl in
lemma accel : c.TripL (p.accel w l) (u.accel • p'.accel w' l') := by
  have v := hc.velocity hw hl
  exact ⟨subS (hc.DS hl v.r) (mulSS v.a hl.v),
    hc.DS hl v.z, addS (hc.DS hl v.a) (mulSS v.r hl.v)⟩

variable {h : L} {h' : L'}
  (hh : c.Layer h ((u.via p'.lift).height h'))
include ht hh

lemma tangent : c.TripL (p.tangent w h t) (u.len • p'.tangent w' h' t') :=
  ⟨hc.alongS ht (hc.r hw hh), hc.alongS ht (hc.z hw hh), mulSU (hc.r hw hh) ht.wa⟩

lemma tangent_unit : c.Layer ((p.tangent w h t).square * t.k ^ 2)
    ((p'.tangent w' h' t').square * t'.k ^ 2) := by
  have k : c.Layer t.k (u.len⁻¹ • t'.k) := ht.k
  rw [sq, sq]
  exact (mulSS (normSq (hc.tangent hw ht hh)) (mulSS k k)).right (by
    rw [mul_mul_mul_comm u.len, mul_inv_cancel₀ hc.len, one_mul, one_smul])

lemma direction : c.TripL (p.direction w h t) (p'.direction w' h' t') := by
  have k : c.Layer t.k (u.len⁻¹ • t'.k) := ht.k
  have v := hc.tangent hw ht hh
  have unit {x y} (hc' : c.Layer x (u.len • y)) : c.Layer (t.k * x) (t'.k * y) :=
    (mulSS k hc').right (by rw [inv_mul_cancel₀ hc.len, one_smul])
  exact ⟨unit v.r, unit v.z, unit v.a⟩

lemma tension {a a'} (ha : c.Layer a (u.accel • a')) :
    c.TripL (p.tension w a h t) (u.accel • p'.tension w' a' h' t') := by
  have d := hc.direction hw ht hh
  exact ⟨mulSU ha ((hc.along ht d.r).sub (d.a.mul ht.wa)),
    mulSU ha (hc.along ht d.z), mulSU ha ((hc.along ht d.a).add (d.r.mul ht.wa))⟩

end Pull.Scales

/-! ## Passing the Laws -/

namespace Pull

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]
variable {X' B' L' E' : Type} [NormedCommRing B'] [NormedAlgebra 𝓒 B']
  [NormedCommRing L'] [NormedAlgebra 𝓒 L'] [NormedCommRing E'] [NormedAlgebra 𝓒 E']
variable {p : Page X B L E} {p' : Page X' B' L' E'} {s : Set X}
  {c : Pull p p'}

namespace Layer

variable {f g : L} {f' g' w k : L'} {α : 𝓒}

lemma passS (hf : c.Layer f (α • f')) (hg : c.Layer g (α • g'))
    (ha : α ≠ 0) (hm : Set.MapsTo c.map c.region s)
    (h : p.Layer s f g) : p'.Layer c.region f' g' :=
  .cancel_smul ha (hf.pass hg hm h)

lemma passW (hf : c.Layer f (α • (w * f'))) (hg : c.Layer g (α • (w * g')))
    (ha : α ≠ 0) (hi : p'.Layer c.region (k * w) 1) (hm : Set.MapsTo c.map c.region s)
    (h : p.Layer s f g) : p'.Layer c.region f' g' :=
  .cancel_mul hi (hf.passS hg ha hm h)

lemma zeroS : c.Layer 0 (α • 0) := by rw [smul_zero]; exact zero

lemma zeroW : c.Layer 0 (α • (w * 0)) := by rw [mul_zero]; exact zeroS

end Layer

variable [TopologicalSpace X'] [p'.Sound]
  {w : Wall B} {w' : Wall B'} {l : Film L} {l' : Film L'}
  {F : Trip L} {F' : Trip L'} {i o : Rim B} {i' o' : Rim B'}

namespace Scales

variable {u : UnitsOf B'} (hc : c.Scales u) (hm : Set.MapsTo c.map c.region s)
  (hw : c.WallRel w (u.wall w'))
include hc hm

include hw in
lemma round (h : p.Round s w) : p'.Round c.region w' := by
  have aux {f f' n} (hf : c.Base f (u.len • f' - u.shift * n))
      (hf0 : p.Base s (p.da f) 0) (hn : p'.Base c.region (p'.da n) 0) :
      p'.Base c.region (p'.da f') 0 := by
    apply Page.Base.cancel_smul hc.len
    rw [smul_zero]
    have e := (hc.da hf).pass .zero hm hf0
    rw [map_sub, map_smul, p'.da_mul] at e
    refine Page.Base.trans ?_ e
    exact (Page.Base.refl.sub ((hc.da_shift.symm.mul .refl).add (.mul .refl hn.symm))).left
      (by rw [zero_mul, mul_zero, add_zero, sub_zero])
  have hr := (hc.da hw.nr).pass .zero hm h.nr
  have hz := (hc.da hw.nz).pass .zero hm h.nz
  exact ⟨aux hw.R h.R hr, aux hw.Z h.Z hz, hr, hz⟩

lemma joins_height {a b f a' b' f'} (ha : c.Base a (u.height a'))
    (hf : c.Layer f ((u.via p'.lift).height f')) (hb : c.Base b (u.height b'))
    (h : p.Joins s a f b) : p'.Joins c.region a' f' b' := by
  apply Page.Joins.cancel_smul hc.len
  have e := (joins hm ha hf hb h).sub (Page.joins_lift hc.patch.sub u.shift)
  simpa only [UnitsOf.height, UnitsOf.via, add_sub_cancel_right] using e

variable [TopologicalSpace X] [p.Sound]
include hw

lemma pressure {g g'} (hg : c.Layer g ((u.via p'.lift).height g'))
    (hF : c.TripL F (u.accel • F'))
    {f f'} (hf : c.Layer f (u.speed ^ 2 • f')) (h : p.Pressure s w g F f) :
    p'.Pressure c.region w' g' F' f' := by
  have hr := hc.r hw hg
  have hz := hc.z hw hg
  have ne := pow_ne_zero 2 hc.speed
  rw [show u.speed ^ 2 = u.len * u.accel by unfold UnitsOf.accel UnitsOf.speed; ring] at hf ne
  exact {
    axial := (addW (addW (hc.dxLS hf) (mulWS (hc.dxLS hr) hF.r))
      (mulWS (hc.dxLS hz) hF.z)).passW .zeroW ne hc.invL hm h.axial
    angular := (addS (addS (addS (hc.daLS hf) (mulSS (hc.daLS hr) hF.r))
      (mulSS (hc.daLS hz) hF.z)) (mulSS hr hF.a)).passS .zeroS ne hm h.angular
    strip := (addS (addS (hc.dqS hf) (mulSS (hc.dqS hr) hF.r))
      (mulSS (hc.dqS hz) hF.z)).passS .zeroS ne hm h.strip
  }

theorem mechanics (hl : c.FilmRel l ((u.via p'.lift).film l'))
    (hF : c.TripL F (u.accel • F'))
    (hi : c.RimRel i (u.rim i')) (ho : c.RimRel o (u.rim o'))
    (h : p.Mechanics s w l F i o) :
    p'.Mechanics c.region w' l' F' i' o' where
  round := hc.round hm hw h.round
  height := hc.joins_height hm hi.h hl.h ho.h h.height
  pressure := .cancel_smul (pow_ne_zero 2 hc.speed) (joins hm hi.p hl.p ho.p h.pressure)
  vol := by
    have v := mulWS (hc.jac hw hl.h) (hc.dq_height hl.h)
    rw [mul_assoc u.len, ← pow_three] at v
    exact v.passW (mulUW pitch hl.m) (pow_ne_zero 3 hc.len) hc.invL hm h.vol
  mass := (hc.continuity hl).passW .zeroW
    (mul_ne_zero (pow_ne_zero 3 hc.len) (inv_ne_zero hc.time)) hc.invL hm h.mass
  momentum := by
    have a := hc.accel hw hl
    exact hc.pressure hm hw hl.h
      ⟨subS a.r hF.r, subS a.z hF.z, subS a.a hF.a⟩ hl.p h.momentum

theorem strung (hl : c.FilmRel l ((u.via p'.lift).film l'))
    {t t'} (ht : c.ThreadRel t ((u.via p'.lift).thread t'))
    (h : p.Strung s w l t) : p'.Strung c.region w' l' t' where
  wx := Page.Layer.sub_zero.mp ((hc.bracket hl ht).passW .zeroW
    (inv_ne_zero hc.time) (hc.invL.left (mul_comm ..)) hm (Page.Layer.sub_zero.mpr h.wx))
  wa := (hc.D hl ht.wa).passS (hc.alongS ht hl.v) (inv_ne_zero hc.time) hm h.wa
  wq := (hc.D hl ht.wq).passS (hc.alongS ht hl.w) (inv_ne_zero hc.time) hm h.wq
  norm := (hc.tangent_unit hw ht hl.h).pass .one hm h.norm

/-- Layer laws in new units and coordinates. -/
theorem laws {S S'} (hS : c.StoryRel S (u.story p' S'))
    {a a'} (ha : c.Layer a (u.accel • a')) (h : p.Laws s w a S) :
    p'.Laws c.region w' a' S' where
  mech := hc.mechanics hm hw hS.film (hc.tension hw hS.thread hS.film.h ha)
    hS.inner hS.outer h.mech
  strung := hc.strung hm hw hS.film hS.thread h.strung

end Scales

end Pull

/-! ## Trivial scale -/

namespace UnitsOf

variable [Scale]

section

variable {A : Type} [CommRing A]

lemma trivial_speed : (trivial : UnitsOf A).speed = 1 := by
  change 1 * (1 : 𝓒)⁻¹ = _
  rw [inv_one, one_mul]

lemma trivial_accel : (trivial : UnitsOf A).accel = 1 := by
  rw [accel, trivial_speed, one_mul]
  exact inv_one

variable [Algebra 𝓒 A]

lemma trivial_wall (w : Wall A) : trivial.wall w = w := by
  simp only [wall, trivial, one_smul, zero_mul, sub_zero]

lemma trivial_rim (r : Rim A) : trivial.rim r = r := by
  rw [rim, trivial_speed, one_pow, one_smul]
  simp only [height, trivial, one_smul, add_zero]

lemma trivial_film (l : Film A) : trivial.film l = l := by
  rw [film, trivial_speed]
  simp only [height, trivial, one_smul, add_zero, one_mul, one_pow, inv_one]

lemma trivial_thread (t : Thread A) : trivial.thread t = t := by
  simp only [thread, trivial, one_mul, inv_one, one_smul]

end

variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
  {p : Page X B L E} {s t : Set X}
variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

lemma trivial_lift : trivial.via p.lift = trivial := by
  simp only [via, trivial, p.lift_one, map_zero]

lemma trivial_story (S) : trivial.story p S = S := by
  rw [story, trivial_lift, trivial_film, trivial_thread, trivial_rim, trivial_rim]

end UnitsOf

namespace Pull.Flat

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]
variable {X' B' L' E' : Type} [NormedCommRing B'] [NormedAlgebra 𝓒 B']
  [NormedCommRing L'] [NormedAlgebra 𝓒 L'] [NormedCommRing E'] [NormedAlgebra 𝓒 E']
variable {p : Page X B L E} {p' : Page X' B' L' E'} {s : Set X}
  {c : Pull p p'}

variable [TopologicalSpace X'] [p'.Sound]
  (hc : c.Flat)
include hc

lemma scales : c.Scales .trivial where
  patch := hc.patch
  valid := hc.valid
  len := one_ne_zero
  time := one_ne_zero
  inv := .of_eq (one_mul 1)
  dt_J := .of_eq p'.dt_one
  da_J := .of_eq p'.da_one
  da_shift := .of_eq (map_zero _)
  dt h := (hc.dh .time h).right (by simp only [UnitsOf.trivial, inv_one, one_smul])
  dx h := (hc.dh .space h).right (one_mul _).symm
  da h := hc.dh .angle h
  dtL h := (hc.dhL .time h).right (by simp only [UnitsOf.trivial, inv_one, one_smul])
  dxL h := (hc.dhL .space h).right (by simp only [UnitsOf.trivial, p'.lift_one, one_mul])
  daL h := hc.dhL .angle h
  dq h := hc.dq h

variable [TopologicalSpace X] [p.Sound]
  (hm : Set.MapsTo c.map c.region s)
  {w : Wall B} {w' : Wall B'} (hw : c.WallRel w w')
include hw
open UnitsOf

lemma velocity {l l'} (hl : c.FilmRel l l') :
    c.TripL (p.velocity w l) (p'.velocity w' l') := by
  simpa only [trivial_speed, one_smul] using
    hc.scales.velocity (w := w) (l := l) (w' := w') (l' := l')
      (by rwa [trivial_wall]) (by rwa [trivial_lift, trivial_film])

include hm

theorem laws {S S'} (hS : c.StoryRel S S')
    {a a'} (ha : c.Layer a a') (h : p.Laws s w a S) :
    p'.Laws c.region w' a' S' :=
  hc.scales.laws hm (by rwa [trivial_wall]) (by rwa [trivial_story])
    (by rwa [trivial_accel, one_smul]) h

theorem meets {r r'} (hr : c.RimRel r r') {φ φ'} (hp : c.Base φ φ') {v v'} (hv : c.TripB v v')
    (h : p.Meets s w r φ v) : p'.Meets c.region w' r' φ' v' :=
  hc.scales.meets hm (by rwa [trivial_wall]) (by rwa [trivial_rim])
    (by rw [trivial_speed, mul_one]; exact hp.right (one_smul _ _).symm)
    (by rwa [trivial_speed, one_smul]) h

end Pull.Flat

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
