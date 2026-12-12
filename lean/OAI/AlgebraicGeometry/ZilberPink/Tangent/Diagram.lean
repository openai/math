module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Fullness
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble

/-!
Commuting diagrams for tangential transport.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

open scoped unitInterval
namespace Edge

variable {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']
  {E : Edge R W} {F : Edge R' W'}

variable (E)
@[ext]
structure RootDiagram where
  x : R →+* ℂ
  u : W →+* ℂ
  ray : Ray E.A
  runs : E.Runs ray x u

variable {T : Type*} {A : Type} [CommRing A] [TopologicalSpace T]

lemma loc_unit : IsUnit (E.loc E.t) := by
  let := E.loc.toAlgebra
  have := E.away
  apply IsLocalization.Away.algebraMap_isUnit

lemma loc_ext {f g : W →+* A} (h : f.comp E.loc = g.comp E.loc) : f = g := by
  let := E.loc.toAlgebra
  have := E.away
  exact IsLocalization.ringHom_ext (Submonoid.powers E.t) h

def unlock (f : E.A →+* A) (h : IsUnit (f E.t)) : W →+* A :=
  letI := E.loc.toAlgebra
  have := E.away
  IsLocalization.Away.lift E.t h

lemma unlock_comp (f : E.A →+* A) (h : IsUnit (f E.t)) :
    (E.unlock f h).comp E.loc = f := by
  let := E.loc.toAlgebra
  have := E.away
  exact RingHom.ext <| IsLocalization.Away.lift_eq (S := W) E.t h

lemma loc_cont {u : T → (W →+* ℂ)} (h : Continuous (fun t => (u t).comp E.loc)) : Continuous u := by
  let := E.loc.toAlgebra
  have := E.away
  apply continuous_points.mpr
  intro z
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj E.t z
  have hn (t) : u t (E.loc E.t) ^ n ≠ 0 := ((E.loc_unit.map _).pow _).ne_zero
  refine ((continuous_points.mp h a).div ((continuous_points.mp h E.t).pow n) hn).congr fun t => ?_
  apply (div_eq_iff (hn t)).mpr
  simpa using! congrArg (u t) e.symm

def square (f : F.A →+* E.A) (g : R' →+* R) (n : ℕ+)
    (h : f F.t = E.t ^ (n:ℕ)) (k : g.comp F.base = E.base.comp f) :
    E.Square F :=
  let v : IsUnit ((E.loc.comp f) F.t) := by
    rw [RingHom.comp_apply,h,map_pow]; exact E.loc_unit.pow _
  ⟨f,g,F.unlock _ v,n,n.pos,h,k,F.unlock_comp _ v⟩

variable {E}

def RootDiagram.leg (c : E.RootDiagram) := sail c.runs.path

lemma RootDiagram.arrives (c : E.RootDiagram) : c.ray.point 1 E.t ≠ 0 := by
  rw [c.runs.finish]
  exact (E.loc_unit.map c.u).ne_zero

structure Square.Takes (f : E.Square F) (c : E.RootDiagram) (d : F.RootDiagram) : Prop where
  x : c.x.comp f.face = d.x
  sends : f.Sends c.ray d.ray

variable {a b c : E.RootDiagram} {d g : F.RootDiagram} {f : E.Square F}

open RingHom

namespace Square.Takes

variable (h : f.Takes c d)
include h

lemma u : c.u.comp f.openMap = d.u :=
  F.loc_ext (by
    rw [comp_assoc, f.onOpen, ← comp_assoc, ← c.runs.finish,
      h.sends.point, d.runs.finish])

lemma legX : (c.x.comp E.base).comp f.ambient = d.x.comp F.base := by
  rw [comp_assoc,← f.onFace,← comp_assoc,h.x]

lemma legU : (c.u.comp E.loc).comp f.ambient = d.u.comp F.loc := by
  rw [comp_assoc,← f.onOpen,← comp_assoc,h.u]

lemma leg : send f.ambient h.legX h.legU c.leg = d.leg :=
  send_sail _ _ _ _ _ h.sends.point

end Square.Takes

/-- Commuting diagram in ambient (the `loc` equation). -/
def Fits (a b : E.RootDiagram) (p : Route a.x b.x) (q : Route a.u b.u) : Prop :=
  a.leg.trans (send E.loc rfl rfl q) = (send E.base rfl rfl p).trans b.leg

namespace Fits
open Site.FPath

private lemma ct {x y z : A →+* ℂ} {p : T → Route x y} {q : T → Route y z}
    (hp : Continuous p) (hq : Continuous q) : Continuous (fun t => (p t).trans (q t)) :=
  continuous_trans.comp (hp.prodMk hq)

lemma closed (a b : E.RootDiagram) : IsClosed {s : _ × _ | Fits a b s.1 s.2} := by
  unfold Fits
  apply isClosed_eq
  · exact ct continuous_const ((continuous_send _ rfl rfl).comp continuous_snd)
  · exact ct ((continuous_send _ rfl rfl).comp continuous_fst) continuous_const

lemma exists_fit (a b : E.RootDiagram) (p : Route a.x b.x) : ∃ q, Fits a b p q := by
  obtain ⟨q,hq⟩ := E.full _ _ (a.leg.symm.trans ((send E.base rfl rfl p).trans b.leg))
  exact ⟨q,by rw [Fits,hq,trans_symm_cancel]⟩

variable {p : Route a.x b.x} {q : Route a.u b.u}

lemma eq (h : Fits a b p q) :
    send E.loc rfl rfl q = a.leg.symm.trans ((send E.base rfl rfl p).trans b.leg) := by
  rw [← h,symm_trans_cancel]

lemma trans {r : Route b.x c.x} {s : Route b.u c.u} (h : Fits a b p q) (k : Fits b c r s) :
    Fits a c (p.trans r) (q.trans s) := by
  rw [Fits, send_trans _ _ rfl, send_trans _ _ rfl, ← trans_assoc, h,trans_assoc,k,trans_assoc]

lemma sends (h : Fits a b p q) (i : f.Takes a d) (j : f.Takes b g) :
    Fits d g (send f.face i.x j.x p) (send f.openMap i.u j.u q) := by
  have := congrArg (send f.ambient i.legX j.legU) h
  rw [send_trans _ _ i.legU, send_trans _ _ j.legX, i.leg, j.leg,send_send,send_send] at this
  rw [Fits,send_send,send_send]
  convert this using 2
  · exact send_congr f.onOpen ..
  · exact send_congr f.onFace ..

attribute [local instance] etaleAnFacts

lemma sails (p : Path a.x b.x) (q : Path a.u b.u)
    (r : I → E.RootDiagram) (r0 : r 0 = a) (r1 : r 1 = b)
    (px : ∀ i, (r i).x = p i) (qu : ∀ i, (r i).u = q i)
    (fam : E.Family (fun i => (r i).ray)) :
    Fits a b (sail p) (sail q) := by
  let p' : Path (a.x.comp E.base) (b.x.comp E.base) := p.map (compC E.base).continuous
  let q' : Path (a.u.comp E.loc) (b.u.comp E.loc) := q.map (compC E.loc).continuous
  have sq := OAI.NumberTheory.Transcendence.MumfordTate.M.path_square a.runs.path b.runs.path p' q'
    ⟨_,fam.cont⟩
    (fun i => by change (r 0).ray.point i = _; rw [r0]; rfl)
    (fun i => by change (r 1).ray.point i = _; rw [r1]; rfl)
    (fun i => by change (r i).ray.point 0 = _; rw [(r i).runs.start,px]; rfl)
    (fun i => by change (r i).ray.point 1 = _; rw [(r i).runs.finish,qu]; rfl)
  rw [Fits,send_sail _ rfl rfl _ q' (fun _ => rfl),send_sail _ rfl rfl _ p' (fun _ => rfl),
    RootDiagram.leg,RootDiagram.leg,← sail_trans,← sail_trans]
  exact congrArg (Arch.path pointSeat) sq.symm

end Fits

lemma u_cont {T : Type} [TopologicalSpace T] (r : T → E.RootDiagram) (fam : E.Family (fun i => (r i).ray)) :
    Continuous (fun i => (r i).u) :=
  E.loc_cont ((fam.cont.comp (continuous_id.prodMk continuous_const)).congr fun i =>
    (r i).runs.finish)

end Edge
end OAI.AlgebraicGeometry.ZilberPink.Tangent
