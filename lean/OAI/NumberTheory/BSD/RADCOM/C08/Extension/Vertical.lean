module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Right
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Right
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Witness
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Boost
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.HereComp
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic

/-!
# Vertical sync on an arena tensored by an NL pack

Use lift witness for tensored slide.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR Filter Topology
universe u

theorem Hatted.right {W : Coh} {G : QGroup} [W.Here] {Φ : CoreAction W G}
    {S A : W.C.Ob} {ρ : ℝ} {P : Profile G} {hat : Hat W} {s t : W.C.Slice}
    (hi : Induces Φ S ρ P hat) (x : Coded Φ s) (y : Hatted S hat s t) (n : W.Neutral A) :
    Hatted S hat (s*A.whole) (t*A.whole) where
  sat := y.sat.mul n.bundle.whole
  host := (congrArg (· * A) y.host).trans (mul_assoc ..)
  lo := by rw [lo_rhs y.sat n.bundle, y.lo, lo_rhs x.sat n.bundle, ← hi.right x.lo n]; rfl
  hi := by rw [hi_rhs y.sat n.bundle, y.hi, hi_rhs x.sat n.bundle, ← hi.right x.hi n]; rfl

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}
variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}
local notation "ℓ" => p.loom Φ c S ρ P
variable {A : Part L} {B : ZSeq G ι → D.C.Ob} {X : D.C.Ob}
variable {s : Slide (Strong.id W) L G} {t : ι → W.C.Slice} {j : L.BLink}
variable [FreeUl U] [D.Here] [Pack.Theory.{u}]
variable [RightTheory.{u}] [Shifted L] [Φ.Optimal]
variable {N : Part L} (hp : p.Valid Φ c S ρ P)
include hp

namespace Spool.Runs

theorem right (hr : p.Runs s Φ c A B t j X) (hn : N.NL) :
    p.Runs (s.right N) Φ c (A*N) (fun z => B z * N.tgt)
      (fun i => t i * (N.src i).whole) (j*N.b) (X*N.tgt) where
  toShows := RightTheory.shows hr.toShows hn
  boosted := hr.boosted.right (hr.sat 1) N.termNeutral
    (N.b.r.congr' (hn.eq.mono fun _ e => congrArg W.r e))
  target := congrArg (· * N.tgt) hr.target
  thread := {
    hat := by
      filter_upwards [hr.hot.coded 1, hr.thread.hat, N.termNeutral, hn.eq]
        with i c h n e
      rw [e]
      exact h.right (hp.indu i) c n
    src := hr.thread.src.mono fun i e => congrArg (· * N.src i) e
    align := by
      have ha := hr.thread.align.mul_whole N.g
      rw [mul_assoc] at ha
      refine align_change ha ?_ ?_
      · filter_upwards [hr.thread.hat, N.b.bundle_src, N.b.eta_src] with i h b e
        rw [eta_rhs h.sat b, e]
      · filter_upwards [hr.clear_sat, N.termNeutral, N.nSrc] with i h n e
        change W.η.ob (N.n i) = _ at e
        simp only [Slide.right]
        rw [eta_rhs h n.bundle, e, mul_assoc]
  }

public theorem vertical [Slide.Shows.Laws (Strong.id W) L Φ]
    (hr : p.Runs s Φ c A B t j X) (hn : N.NL)
    {x : D.G.Cut} (hx : (A*N).Wit x) (reg : D.Reg (B 1 * N.tgt) x)
    (e : D.deg (X * N.tgt) ((ℓ).base.full * x) =
      (ℓ).bill (len x) (D.deg (B 1 * N.tgt) x)) :
    ((baseArena s t j B X).right N).Sync p Φ x ((ℓ).base.full * x) := by
  obtain ⟨Y,v,w,h,rv,rw⟩ := (hr.right hp hn).sync hp hx reg e
  refine ⟨Y,v,w,⟨h.code,?_,h.hat⟩,rv,rw⟩
  intro z
  filter_upwards [h.tr z, hn.eq] with i ht hi
  simp only [Arena.right, Arena.g]
  rw [hi]
  exact ht

end Spool.Runs
end OAI.NumberTheory.BSD.RADCOM.Renew
