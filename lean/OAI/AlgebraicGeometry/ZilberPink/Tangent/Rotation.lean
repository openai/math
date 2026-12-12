module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Constants
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport

/-!
Cyclotomic conjugacy at root levels: the diagram lifts through
a finite constant extension, so one can rotate it by roots of unity
carried along the paths.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

open scoped unitInterval
namespace Edge

variable {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']
  {E : Edge R W} {F : Edge R' W'}

def RootDiagram.turn (a : E.RootDiagram) (k : ℤ) : E.RootDiagram := ⟨_,_,_,a.runs.turn k⟩

variable [Algebra ℚ R]

lemma Fits.same [Algebra ℚ W] {a b : E.RootDiagram}
    {p : Route a.x b.x} {q : Route a.u b.u}
    (h : Fits a b p q) : tide q = tide p := by
  have r := congrArg tide h
  rwa [tide_trans,tide_trans,tide_send,tide_send,RootDiagram.leg,RootDiagram.leg,
    tide_sail,tide_sail,Site.FPath.refl_trans,Site.FPath.trans_refl] at r

namespace Swivel
open Pool RingHom

variable [Nonempty (R →+* ℂ)] (E) (e : ℕ+) {K : Type} [Field K] [CharZero K]
  {z : K} (h : z ^ (e:ℕ) = 1)

local notation "H" => (E.hub e)
local notation "F₀" => (E.drop e)

include h
omit [Algebra ℚ R] in
lemma speed :
    (left (H).t * right z : Pool (H).A K) ^ (e:ℕ) = (left.comp (F₀).ambient) E.t := by
    rw [mul_pow, ← map_pow, ← map_pow,h,map_one,mul_one, comp_apply]
    exact congrArg _ (F₀).power.symm

def twist : (H).A →+* Pool (H).A K := Root.lift E.t e _ _ (speed E e h)

omit [Algebra ℚ R] in
lemma axis : twist E e h (H).t = left (H).t * right z := Root.lift_u _ _ _ _ (speed E e h)
omit [Algebra ℚ R] in
lemma still :
    (twist E e h).comp (F₀).ambient = left.comp (F₀).ambient := by
  exact RingHom.ext (Root.lift_base _ _ _ _ (speed E e h))

lemma face :
    (Pool.map (H).base).comp (twist E e h) = left.comp (H).base := by
  apply Root.ext
  · have : ((Pool.map (H).base).comp (twist E e h)).comp (F₀).ambient =
        (left.comp (H).base).comp (F₀).ambient := by rw [comp_assoc,still,← comp_assoc,L]
    exact RingHom.congr_fun this
  · change (Pool.map (H).base) (twist E e h (H).t) = left ((H).base (H).t)
    rw [axis,map_mul,← comp_apply,L,comp_apply,Edge.zero,map_zero,zero_mul]

omit [Algebra ℚ R] in
lemma unit :
    IsUnit (((Pool.map (H).loc).comp (twist E e h)) (H).t) := by
  rw [comp_apply,axis,map_mul,← comp_apply,L,comp_apply]
  have hz : z ≠ 0 := fun g => by rw [g,zero_pow e.pos.ne'] at h; exact zero_ne_one h
  exact ((H).loc_unit.map _).mul (((isUnit_iff_ne_zero.mpr hz).map _).map _)

def swing := (H).unlock _ (unit E e h)
omit [Algebra ℚ R] in
lemma loc :
    (swing E e h).comp (H).loc = (Pool.map (H).loc).comp (twist E e h) :=
  (H).unlock_comp _ (unit E e h)
omit [Algebra ℚ R] in
lemma keeps :
    (swing E e h).comp (F₀).openMap = left.comp (F₀).openMap :=
  E.loc_ext (by
    rw [comp_assoc,comp_assoc,Square.onOpen,← comp_assoc,loc,comp_assoc,still,← comp_assoc,L,comp_assoc])

variable (a : E.RootDiagram)
  {k : ℤ} {c : K →+* ℂ} (hc : c z = Puiseux.q (k / (e:ℕ)))
include hc

omit [Algebra ℚ R] in
lemma ray (i : I) :
    (both ((a.load e).ray.point i) c).comp (twist E e h) =
      ((a.turn k).load e).ray.point i := by
  apply Root.ext
  · have : ((both ((a.load e).ray.point i) c).comp (twist E e h)).comp (F₀).ambient =
        (((a.turn k).load e).ray.point i).comp (F₀).ambient := by
      rw [comp_assoc,still,← comp_assoc,L,
        (a.load_takes e).sends.point,((a.turn k).load_takes e).sends.point]
      rfl
    exact RingHom.congr_fun this
  · change (both _ c) (twist E e h (H).t) = ((a.turn k).cap e).point i (Root.u _ _)
    rw [axis,map_mul,← comp_apply,L, ← comp_apply _ right,Kside,hc,RootDiagram.cap_u]
    change (a.cap e).point i (Root.u _ _) * _ = _
    rw [RootDiagram.cap_u,RootDiagram.pulse,RootDiagram.pulse]
    change _ = if a.ray.point i E.t = 0 then 0 else Puiseux.q ((a.ray.z i + k) / (e:ℕ))
    split
    · exact zero_mul _
    · rw [add_div,Puiseux.q_add]

omit hc in
lemma first :
    (both ((a.load e).x.comp (H).base) c).comp (twist E e h) =
      ((a.turn k).load e).x.comp (H).base := by
  rw [← point_map (H).base (x := (a.load e).x) rfl, comp_assoc,face,← comp_assoc,L]
  rfl

omit [Algebra ℚ R] in
lemma last :
    (both ((a.load e).u.comp (H).loc) c).comp (twist E e h) =
      ((a.turn k).load e).u.comp (H).loc := by
  rw [← (a.load e).runs.finish, ray E e h a hc, ((a.turn k).load e).runs.finish]

omit [Algebra ℚ R] in
lemma endpt :
    (both (a.load e).u c).comp (swing E e h) = ((a.turn k).load e).u :=
  (H).loc_ext (by rw [comp_assoc,loc,← comp_assoc,point_map _ rfl,last E e h a hc])

lemma leg :
    send _ (first E e h a) (last E e h a hc) (sail (stroll (a.load e).runs.path c)) =
      ((a.turn k).load e).leg := send_sail _ _ _ _ _ (ray E e h a hc)

variable (b : E.RootDiagram)
  {l : ℤ} {d : K →+* ℂ} (hd : d z = Puiseux.q (l / (e:ℕ)))
include hd

omit hc hd in
lemma edge
    (P : Route (both (a.load e).x c) (both (b.load e).x d)) :
    send (twist E e h) (first E e h a (k := k)) (first E e h b (k := l))
      (roll (H).base rfl rfl P) =
        send (H).base rfl rfl (drain P) := by
  unfold roll drain; rw [send_send, send_send]; exact send_congr (face E e h) ..

omit [Algebra ℚ R] in
lemma wheel
    (Q : Route (both (a.load e).u c) (both (b.load e).u d)) :
    send (twist E e h) (last E e h a hc) (last E e h b hd) (roll (H).loc rfl rfl Q) =
      send (H).loc rfl rfl (send _ (endpt E e h a hc) (endpt E e h b hd) Q) := by
  unfold roll; rw [send_send,send_send]; exact send_congr (loc E e h).symm ..

omit [Algebra ℚ R] in
lemma projects_eq
    (Q : Route (both (a.load e).u c) (both (b.load e).u d)) :
    projects e (a.turn k) (b.turn l) (send _ (endpt E e h a hc) (endpt E e h b hd) Q) =
      projects e a b (drain Q) := by
  unfold projects drain; rw [send_send,send_send]; exact send_congr (keeps E e h) ..

variable [FiniteDimensional ℚ K] [IsNoetherianRing R]

lemma sound {p : Route (a.load e).x (b.load e).x} {q : Route a.u b.u} (g : Sound e a b p q)
    {ρ : ℂ →+* ℂ} (eq : ρ.comp c = d) (hp : tide p = ocean ρ) :
    Sound e (a.turn k) (b.turn l) p q := by
  have := (H).clear.smooth
  have := Algebra.FiniteType.isNoetherianRing ℚ (H).A
  have := IsLocalization.isNoetherianRing (Submonoid.powers (H).t) (E.Deck e) inferInstance
  obtain ⟨r,f,rfl⟩ := g
  obtain ⟨P,rfl⟩ := slice p hp eq
  obtain ⟨Q,rfl⟩ := slice r (f.same.trans hp) eq
  refine ⟨_,?_, projects_eq E e h a hc b hd Q⟩
  have sq : (sail (stroll (a.load e).runs.path c)).trans (roll (H).loc rfl rfl Q) =
      (roll (H).base rfl rfl P).trans (sail (stroll (b.load e).runs.path d)) := by
    apply Pool.injective
    rw [drain_trans,drain_trans,drain_stroll,drain_stroll,drain_roll,drain_roll]
    exact f
  have r := congrArg (send _ (first E e h a (k := k)) (last E e h b hd)) sq
  rw [send_trans _ _ (last E e h a hc),send_trans _ _ (first E e h b (k := l)),
      leg E e h a hc, leg E e h b hd, edge E e h a b (k := k) (l := l), wheel E e h a hc b hd] at r
  exact r

end Swivel

def flash (e : ℕ+) (k : ℤ) := Puiseux.q (k / (e:ℕ))

lemma Sound.turn [Nonempty (R →+* ℂ)] [IsNoetherianRing R]
    {a b : E.RootDiagram} {e : ℕ+} {p : Route a.x b.x} {q : Route a.u b.u}
    (g : Sound e a b p q) {k l : ℤ} {ρ : ℂ →+* ℂ} (hp : tide p = ocean ρ)
    (h : ρ (flash e k) = flash e l) :
    Sound e (a.turn k) (b.turn l) p q := by
  let K := IntermediateField.adjoin ℚ {flash e k}
  let z : K := ⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_singleton (flash e k))⟩
  have root : flash e k ^ (e:ℕ) = 1 := (Puiseux.q_div_pow ..).trans (q_int k)
  have hz : z ^ (e:ℕ) = 1 := Subtype.ext root
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (IsIntegral.of_pow e.pos (by rw [root]; exact isIntegral_one))
  exact Swivel.sound E e hz a (c := K.val.toRingHom) rfl b (d := ρ.comp K.val.toRingHom) h g rfl hp

end Edge
end OAI.AlgebraicGeometry.ZilberPink.Tangent
