module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Arena
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action

/-!
# Arenas and horizontal factors

Tensor an arena on the right by a horizontal factor; syncs tensor
along. Tensoring a pure arena in this fashion also permits horizontal
syncs, cylinders from witnessed cuts on the horizontal factor.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR Filter Topology
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}

namespace Arena

@[expose] public def right (a : Arena L G) (H : Part L) : Arena L G where
  white i := a.white i * H.n i
  host i := a.host i * H.src i
  s z i := a.s z i * (H.src i).whole
  t i := a.t i * (H.src i).whole
  j z := a.j z * H.b
  k := a.k * H.b
  vertical z := a.vertical z * H.tgt
  slot := a.slot * H.tgt

public theorem right_assoc (a : Arena L G) (N H : Part L) :
    (a.right N).right H = a.right (N*H) := by
  apply Arena.ext
  all_goals simp only [right, mul_assoc, Pack.n_mul, Pack.b_mul, Pack.tgt_mul,
    ← Slice.whole_mul] <;> rfl

variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}
variable {a : Arena L G}
variable {x y : D.G.Cut}
variable (H : Part L)

public theorem Valid.g_obj (ha : a.Valid p c) (z) :
    ∀ᶠ i in U, (a.g z i).obj = W.η.ob ((a.j z).src i) := by
  filter_upwards [ha.src z] with i e
  rw [e, shifted, Place.eta_shift]
  rfl

public theorem Valid.h_obj (ha : a.Valid p c) :
    ∀ᶠ i in U, (a.h i).obj = W.η.ob (a.k.src i) := by
  filter_upwards [ha.src_t] with i e
  rw [e]
  rfl

variable [D.Here]

theorem recover_mul {l k : L.BLink} {u w : ι → W.G.Cut}
    (hx : l.Recover u x) (hy : k.Recover w y) :
    (l*k).Recover (fun i => u i * w i) (x*y) where
  cut := hx.cut.mul hy.cut
  reg := hx.reg.mul hy.reg
  ev := (hx.ev.and hy.ev).mono fun _ r => r.1.mul r.2
  lim := by
    rw [Ultra.BLink.tgt_mul, hx.reg.deg_mul hy.reg]
    refine ((hx.cut.len.mul hy.lim).add (hx.lim.mul hy.cut.len)).congr' ?_
    exact (hx.ev.and hy.ev).mono fun _ r => (r.1.deg_mul r.2).symm

variable [FreeUl U] [Pack.Theory.{u}]

public theorem eta_n : ∀ᶠ i in U, W.η.ob (H.src i) = W.η.ob (H.n i) :=
  H.ae.mono fun _ h => h.2


public theorem Valid.right (ha : a.Valid p c) : (a.right H).Valid p c where
  neutral := (ha.neutral.and H.termNeutral).mono fun _ r => r.1.mul r.2
  eta := by
    simp only [Arena.right]
    filter_upwards [ha.eta, eta_n H] with i e h
    rw [W.η.ob_mul (by wt) (by wt), W.η.ob_mul (by wt) (by wt), e, h]
  host z := (ha.host z).mono fun i e => congrArg (· * H.src i) e
  site := ha.site.mono fun i e =>
    (congrArg (· * H.src i) e).trans (mul_assoc ..)
  sat z := ((ha.sat z).and H.b.bundle_src).mono fun _ r => r.1.mul r.2.whole
  sat_t := (ha.sat_t.and H.b.bundle_src).mono fun _ r => r.1.mul r.2.whole
  src z := by
    filter_upwards [ha.src z] with i e
    rw [shifted]
    change (a.j z).src i * H.src i = (W.place none).shift _ ((a.s z i).obj * H.src i)
    rw [e, Place.shift_mul]
  src_t := ha.src_t.mono fun i e => congrArg (· * H.src i) e
  tgt z := congrArg (· * H.tgt) (ha.tgt z)
  tgt_t := congrArg (· * H.tgt) ha.tgt_t

variable [Φ.Basic] (hp : p.Valid Φ c S ρ P)
include hp

public theorem Sync.right (ha : a.Valid p c) (h : a.Sync p Φ x y) :
    (a.right H).Sync p Φ (x * H.base.full) (y * H.base.full) := by
  obtain ⟨Y,v,w,s,j,k⟩ := h
  refine ⟨fun i => Y i * (W.η.ob (H.n i)).full, _, _, ⟨?_,?_,?_⟩,
    fun z => recover_mul (j z) H.b.recover_full, recover_mul k H.b.recover_full⟩
  · exact (s.code.and H.termNeutral).mono fun _ r => r.1.mul (r.2.code_full _)
  · intro z
    simp only [Arena.right, g]
    filter_upwards [s.code, H.termNeutral, eta_n H, s.tr z,
      ha.sat z, H.b.bundle_src, ha.g_obj z, (j z).ev]
      with i d n e t sat b o r
    rw [d.core.tr_mul (n.code_full Φ).core, n.clear_full.tr, t,
        eta_rhs sat b, sat.eta.pull_mul_whole (Ob.flat _) (o.symm ▸ r.le), e]
  · simp only [Arena.right, Arena.h]
    filter_upwards [s.code, H.termNeutral, eta_n H, s.hat,
      ha.sat_t, H.b.bundle_src, ha.h_obj, k.ev] with i d n e t sat b o r
    rw [(hp.indu i).right d n, t, eta_rhs sat b,
        sat.eta.pull_mul_whole (Ob.flat _) (o.symm ▸ r.le), e]

section
variable {A B J : W.C.Ob} {X Z : W.G.Cut} {hat : Hat W} {s : W.C.Slice}
omit hp [Pack.Theory.{u}] [UPTheory]

theorem hat_right (hi : Induces Φ J ρ P hat)
    (x : Φ.Code A X) (y : W.Clear B Z) :
    hat (A*B) (X*Z) = hat A X * Z := by
  have e := x.neutral.clear_full.mul y
  rw [← Cut.exchange x.le y.le,
      hi.inf (x.mul (y.neutral.code_full Φ)) (e.code Φ), hi.right x y.neutral,
      hi.clear e, ← mul_assoc, ← Ob.full_mul, ← W.η.ob_mul (by wt) (by wt),
      Cut.exchange (hi.reg x).le y.le]

theorem pull_right (sat : W.Sat s) (b : W.Bundle B) (z : Z ≤ (W.η.ob B).full) :
    (W.η.slice (s*B.whole)).pull ((W.η.slice s).obj.full * Z) =
      (W.η.slice s).hi * Z ⊔ (W.η.slice s).lo * (W.η.ob B).full := by
  rw [eta_rhs sat b, sat.eta.pull_mul (Ob.valid_whole _) le_rfl z, sat.eta.pull_full,
      Ob.pull_whole, sat.eta.lo_mul_whole, inf_eq_left.mpr z]

end

public theorem Pure.horizontal {H : Part L} (ha : a.Pure p Φ c) (hx : H.Wit x)
    {T : D.G.Ob} (et : ∀ z, D.η.ob (a.vertical z) = T) :
    (a.right H).Sync p Φ (T.full*x) ((D.η.ob a.slot).full*x) := by
  obtain ⟨u,d,r⟩ := Pack.wit_iff.mp hx
  change H.b.Recover u x at r
  have rv z : (a.j z).Recover (fun i => (W.η.ob ((a.j z).src i)).full) T.full := by
    rw [← et z, ← ha.tgt]
    exact (a.j z).recover_full
  rw [← ha.tgt_t]
  refine ⟨fun i => (a.g 1 i).hi * u i ⊔ (a.g 1 i).lo * (W.η.ob (H.n i)).full,
    _, _, ⟨?_,?_,?_⟩, fun z => recover_mul (rv z) r, recover_mul a.k.recover_full r⟩
  · simp only [right, ha.same]
    filter_upwards [ha.hi.code 1, ha.lo.code 1, d] with i h l y
    exact (h.mul (y.code Φ)).sup (l.mul (y.neutral.code_full Φ))
  · intro z
    simp only [right, g, ha.same]
    filter_upwards [ha.hi.code 1, ha.lo.code 1, d, ha.hi.tr z, ha.lo.tr z,
      ha.g_obj z, ha.sat z, H.b.bundle_src, eta_n H, r.ev] with i h l y th tl o s b e r
    have f := y.neutral.code_full Φ
    rw [(h.mul (y.code Φ)).core.tr_sup (l.mul f).core,
        h.core.tr_mul (y.code Φ).core, l.core.tr_mul f.core,
        th, tl, y.tr, y.neutral.clear_full.tr,
        ← o, pull_right s b r.le, e]
  · simp only [right, Arena.h, ha.same]
    filter_upwards [ha.hi.code 1, ha.lo.code 1, d, ha.hat, ha.host 1,
      ha.h_obj, ha.sat_t, H.b.bundle_src, eta_n H, r.ev] with i h l y t host o s b e r
    rw [(hp.indu i).sup (h.mul (y.code Φ)) (l.mul (y.neutral.code_full Φ)),
        hat_right (hp.indu i) h y, (hp.indu i).right l y.neutral,
        ← o, pull_right s b r.le, e, t.hi, t.lo, host]

end Arena
end OAI.NumberTheory.BSD.RADCOM.Renew
