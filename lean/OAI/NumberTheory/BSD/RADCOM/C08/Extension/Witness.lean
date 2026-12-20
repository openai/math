module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Arena
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Price
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Display
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

/-!
# The scan from a vertical witness

Using aligned clear intervals in a lift presentation, the witnesses have
slot incarnations that generically yield the prescribed cylinders.

Degree lower bound and equality-case meet rule.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR Filter Topology
universe u

theorem Plain.clear_pull {W : Coh} {s : W.C.Slice} {x : W.G.Cut}
    (h : Plain s) (k : W.Clear s.obj x) :
    W.Clear s.host ((W.η.slice s).pull x) :=
  ⟨h.sat.reg_pull k.reg, h.lo.neutral, by rw [h.sat.deg_pull k.reg, k.eq, h.lo.eq, add_zero]⟩

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}
variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}
local notation "ℓ" => p.loom Φ c S ρ P
variable {A : Part L} {B : ZSeq G ι → D.C.Ob} {X : D.C.Ob}
variable {s : Slide (Strong.id W) L G} {t : ι → W.C.Slice} {j : L.BLink}
variable {x y : D.G.Cut}
local notation "b" => D.η.ob S

variable [Φ.Basic] (hp : p.Valid Φ c S ρ P)
include hp

public theorem Spool.Lifts.degree (h : p.Lifts Φ c A B X) :
    D.d X = (ℓ).bill (D.r (B 1)) (D.d (B 1)) :=
  let ⟨_,_,_,r⟩ := h
  r.hot.toPure.degree hp

variable [Slide.Shows.Laws (Strong.id W) L Φ]

namespace Spool.Runs
variable (h : p.Runs s Φ c A B t j X)
include h

theorem witness (hx : A.Wit x) (reg : D.Reg (B 1) x) :
    ∃ Y v w, (baseArena s t j B X).Scan p Φ Y v w ∧
      (∀ z, (s.link z).Recover (v z) x) ∧ j.g.Cut w ((b).full * x) := by
  obtain ⟨u,v,k⟩ := h.toShows.witness hx reg
  let Y i := (s.interval 1 i).pull (v 1 i)
  let Z i := p.hat i (s.host i) (Y i)
  have cy : ∀ᶠ i in U, Φ.Code (s.host i) (Y i) := k.dancing.code 1
  let w i := (W.η.slice (t i)).push (Z i)
  have pull : ∀ᶠ i in U, (W.η.slice (t i)).pull (w i) = Z i := by
    filter_upwards [h.thread.hat, cy, h.lo.code 1, h.hi.code 1, h.host 1] with i a q l m e
    apply a.sat.eta.pull_push
    · rw [a.lo, e]
      exact (hp.indu i).mono l q (Slice.lo_le_pull ..)
    · rw [a.hi, e]
      exact (hp.indu i).mono q m (Slice.pull_le_hi ..)
  refine ⟨Y,v,w,⟨cy,k.dancing.tr,pull.mono fun _ => Eq.symm⟩,k.recover,?_⟩
  have hs : p.g.Cut (fun i => (W.η.ob (p.src i)).full) (b).full := by
    rw [hp.eta_tgt]
    exact (Map.UPLink.Cut.full _).congr (hp.eta_src.mono fun _ e => congrArg _ e.symm)
  have hu : s.shadow.g.Cut u x := k.clear_cut
  apply h.thread.align.symm.cut (hs.mul hu)
  · exact h.thread.hat.mono fun _ a => a.sat.eta.push_le _
  apply Endpt.Close.symm
  have conv := (k.dist 1).const_mul (ρ * P.mass)
  rw [mul_zero] at conv
  refine conv.congr' ?_
  filter_upwards [k.clear, h.toDisplays.plain, h.clear_host, cy, pull]
    with i g a e yi f
  have cl : W.Clear (s.host i) ((W.η.slice (s.clear i)).pull (u i)) :=
    e ▸ a.clear_pull g
  rw [f, a.sat.eta.pull_whole_mul (Ob.flat _) g.le]
  unfold Z
  rw [← (hp.indu i).clear cl, (hp.indu i).dist_eq yi (cl.code Φ), (hp.indu i).rank]

public theorem sync (hx : A.Wit x) (reg : D.Reg (B 1) x)
    (e : D.deg X ((b).full * x) = (ℓ).bill (len x) (D.deg (B 1) x)) :
    (baseArena s t j B X).Sync p Φ x ((b).full * x) := by
  obtain ⟨Y,v,w,k,r,q⟩ := h.witness hp hx reg
  rw [← h.target] at e
  exact ⟨_,_,_,k,r,(k.estimate hp h.hot (r 1) q).recover e⟩

end Spool.Runs

namespace Spool.Lifts

public theorem lower (h : p.Lifts Φ c A B X) (hx : A.Wit x) (reg : D.Reg (B 1) x) :
    D.Reg X ((b).full * x) ∧
    (ℓ).bill (len x) (D.deg (B 1) x) ≤ D.deg X ((b).full * x) := by
  obtain ⟨_,_,_,d⟩ := h
  obtain ⟨_,_,_,k,r,q⟩ := d.witness hp hx reg
  rw [← d.target]
  exact (k.estimate hp d.hot (r 1) q).lower

public theorem degree_inf (h : p.Lifts Φ c A B X) (hx : A.Wit x) (hy : A.Wit y)
    (rx : D.Reg (B 1) x) (ry : D.Reg (B 1) y)
    (dx : D.deg X ((b).full * x) = (ℓ).bill (len x) (D.deg (B 1) x))
    (dy : D.deg X ((b).full * y) = (ℓ).bill (len y) (D.deg (B 1) y))
    (e : Loom.Equality (B 1) x y) :
    D.deg X (((b).full * x) ⊓ ((b).full * y)) =
      (ℓ).bill (len (x ⊓ y)) (D.deg (B 1) (x ⊓ y)) := by
  obtain ⟨_,_,_,d⟩ := h
  exact (d.sync hp hx rx dx).price_inf hp d.hot (d.sync hp hy ry dy) e

end Spool.Lifts
end OAI.NumberTheory.BSD.RADCOM.Renew
