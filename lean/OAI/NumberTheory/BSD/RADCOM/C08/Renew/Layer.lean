module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Cover
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Profile degree and renewal layers

Use relaxation for the kernel of box → profile. This gives an
upper bound on quotient degree, a key input for phase restoration
(`Gear`). Then equality (after restoration) gives recovery, i.e.
the actual induced intervals on profile slots are admissible
representatives.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Filter Topology

/-! ### Recovery criterion for a sequence of epis -/

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} [UPTheory]
  {W D : Coh} [W.Here] [D.Here] {L : Limit U (fun _ => W) D}

section
variable {a : L.BLink} {B : ι → W.C.Ob} {y : L.g.UPLink}
    {q : ι → W.C.Arr} {g : D.G.Arr} {v : ℝ}
    (ev : ∀ᶠ k in U, W.Bundle (B k) ∧ (q k :ₒ a.src k ⟶ B k) ∧ (q k).Epi)
    (lim : Tendsto (fun k => W.d (B k)) U (𝓝 v))
    (arr : a.g.Arr y (fun k => W.η.arr (q k)) g)

omit [D.Here]
include ev

private theorem recover_target (recov : a.Recover (fun k => (W.η.arr (q k)).ker) g.ker) :
    Adm U (fun _ => W) B := by
  have ha := recov.adm_post
  refine ⟨ev.mono fun _ h => h.1, ha.ui.congr ?_⟩
  filter_upwards [ev, ha.bundle] with k hk b
  rcases hk with ⟨t,on,epi⟩
  apply W.slope_iso b (f := (q k).outOf (W.proj (a.src k) (W.η.arr (q k)).ker)) (by wt)
  apply Arr.iso_outOf epi (W.epi_proj ..) (by wt)
  rwₒ [Coh.proj, t.sat_ker on, Ob.ker_proj]

include lim arr

theorem quotient_recovery :
    D.Reg a.tgt g.ker ∧ D.qdeg a.tgt g.ker ≤ v ∧
    (D.qdeg a.tgt g.ker = v →
      ∃ (b : L.BLink) (f : D.C.Arr),
        b.src = B ∧ b.g = y ∧ D.d b.tgt = v ∧
        (f :ₒ a.tgt ⟶ b.tgt) ∧ f.Epi ∧ D.η.arr f = g) := by
  have e : ∀ᶠ k in U, W.Reg (a.src k) (W.η.arr (q k)).ker := by
    filter_upwards [ev, a.bundle_src] with k hk s
    exact s.reg_ker hk.2.1.src
  have lv : Tendsto (fun k => W.deg (a.src k) (W.η.arr (q k)).ker) U
      (𝓝 (D.d a.tgt - v)) := by
    apply (a.d.sub lim).congr'
    filter_upwards [ev] with k hk
    rcases hk with ⟨b,qk,i⟩
    rw [Coh.deg, b.sat_ker qk, W.d_epi_eq qk i, add_sub_cancel_left]
  obtain ⟨reg,le⟩ := a.relax.lower arr.ker e lv
  refine ⟨reg, sub_le_comm.mp le, ?_⟩
  intro d
  rw [← d, Coh.qdeg, sub_sub_cancel] at lv
  have rc : a.Recover (fun k => (W.η.arr (q k)).ker) g.ker := ⟨arr.ker,reg,e,lv⟩
  let b := L.mkBLink (recover_target ev rc) y (by
    filter_upwards [ev, arr.host] with k hk o
    exact (W.η.arr_on hk.2.1).tgt.symm.trans o.tgt)
  let f := a.arr b q
  have lift : a.Arr b q f := a.arr_self b (ev.mono fun _ h => h.2.1)
  have gen : D.η.arr f = g := lift.eta.unique arr
  have on := lift.on
  have epi : (D.η.arr f).Epi :=
    lift.eta.epi (ev.mono fun _ h => W.η.epi_arrT h.2.2)
  have degree : D.d b.tgt = v := tendsto_nhds_unique b.d lim
  refine ⟨b,f,rfl,rfl,degree,on,?_,gen⟩
  rw [← gen, Coh.qdeg, Coh.deg, b.bundle_tgt.sat_ker on] at d
  change f.im = f.tgt.full
  refine D.eq_of_charge_le f.im_le_full le_rfl ?_ ?_
  · rwₒ [D.η.cut_imT, epi.im, D.η.cut_full, D.η.tgt_arr]
  · have add : D.charge f.im + D.charge f.ker = D.d a.tgt := by
      rw [← on.src]; exact D.charge.arr_add_ker _
    rw [on.tgt]
    change D.d b.tgt ≤ _
    rw [degree, ← d, ← add, add_sub_cancel_right]

end

/-! ### Application to slot exit maps -/

namespace Line.Build

variable [EvalTheory] [W.Scaled] [W.TorComplete] [HatTheory] [C08.CoreTheory]
  [PhaseRF.PrSlotTheory] [PhaseRF.KernelTheory] {S : GoodSet} {G : QGroup}
  {C : Clock L S G} {l : Line C}
  {F : PhaseRF W S G} {Y : D.C.RF}
  {a : L.Cover (l.raw F) Y} (h : Build a)
  {B : Box} {P : Profile G} (hp : F.Mark B P) (w : ℝ)
include h hp

theorem recover :
    let X := C.i.g.cut (F.slotKer B w P) * (D.η.ob l.j.tgt).full
    D.Reg (Y.S B (w+l.t)) X ∧
    D.qdeg (Y.S B (w+l.t)) X ≤ W.d (F.PS B P (w+l.t)) ∧
    (D.qdeg (Y.S B (w+l.t)) X = W.d (F.PS B P (w+l.t)) →
      ∃ (x : L.BLink) (q : D.C.Arr),
        l.Pin (F.prRack C.R B P) w x.g ∧
        (x.src = fun k => (l.actual (F.prRack C.R B P) w k).obj) ∧
        D.d x.tgt = W.d (F.PS B P (w+l.t)) ∧
        (q :ₒ Y.S B (w+l.t) ⟶ x.tgt) ∧ q.Epi ∧
        q.ker = D.sat (Y.S B (w+l.t)) X ∧
        D.η.arr q = C.i.g.arr (W.η.arr (F.prExit B P w)) * (D.η.ob l.j.tgt).id) := by
  intro X
  obtain ⟨y,pin⟩ := l.pin w (h.ready.prValid hp)
  let q k := F.hatExit C.R (l.s k) B P (C.width w k)
  let g := C.i.g.arr (W.η.arr (F.prExit B P w)) * (D.η.ob l.j.tgt).id
  have ker : g.ker = X := by
    unfold g X
    rw [Arr.ker_mul_id, ← C.i.g.cut_kerT, h.ready.ps.eta_exit_ker hp.regular]
  have arr : (a.pt (.slot B (w+l.t))).g.Arr y (fun k => W.η.arr (q k)) g := by
    apply (h.box B w).natural pin (h.ready.ps.exit hp.regular B)
    filter_upwards [l.input.code] with k c
    exact (h.ready.over_hatExit c hp (C.width w k) : _)
  have lim : Tendsto (fun k => W.d (l.actual (F.prRack C.R B P) w k).obj) U
      (𝓝 (W.d (F.PS B P (w+l.t)))) := by
    apply (l.input.tendsto_d_hat h.ready hp (w+l.t)).congr
    intro k
    rw [l.shift w k]
    rfl
  have r := quotient_recovery (by
    filter_upwards [l.input.code] with k c
    simp only [Ultra.Cover.src_pt, l.raw_obj]
    exact ⟨(h.ready.hatted c hp _).sat.obj, (h.ready.over_hatExit c hp _).obj,
      h.ready.epi_hatExit c hp _⟩) lim arr
  rw [ker] at r
  refine ⟨r.1,r.2.1,fun e => ?_⟩
  obtain ⟨x,f,s,rfl,d,on,epi,gen⟩ := r.2.2 e
  refine ⟨x,f,pin,s,d,on,epi,?_,gen⟩
  rw [← ker, ← gen]
  exact (x.bundle_tgt.sat_ker on).symm

omit hp in
theorem upper (test : F.Test P) (le : P ≤ B.profile) (w : ℝ) :
    let X := C.i.g.cut (F.slotKer B w P) * (D.η.ob l.j.tgt).full
    D.Reg (Y.S B (w+l.t)) X ∧
    D.qdeg (Y.S B (w+l.t)) X ≤ W.d (F.PS B P (w+l.t)) := by
  have r := h.recover ⟨test,le⟩ w
  exact ⟨r.1,r.2.1⟩

omit h hp in
theorem layer {F' : PhaseRF D S G} {a : L.Cover (l.raw F) F'.fam}
    (h : Build a) (p : Protect C.i.toMap l.j.tgt l.t F F') (hp : F.Mark B P) (w : ℝ) :
    ∃ (x : L.BLink), Layer C.i.toMap l.j.tgt l.t F F' B P w x.tgt ∧
      ∃ u, (C.spool (F.prRack C.R B P) w).Thread l.s l.n l.j.g u x := by
  obtain ⟨reg,_,r⟩ := h.recover hp w
  rw [← p.slotKer] at reg r
  obtain ⟨x,q,pin,src,d,on,epi,ker,gen⟩ :=
    r (reg.d_post.symm.trans (p.d_PS hp.toTest B _))
  refine ⟨x, ⟨x.bundle_tgt, x.eta_tgt.trans pin.tgt, ⟨q,on,epi,ker,gen⟩,
    d.trans (h.ready.d_PS hp w l.t), ?_⟩, _, pin.thread src⟩
  intro e
  rw [e, h.ready.rack_box] at pin src
  have pass := x.pass
  rw [pin.unique (h.box B w)] at pass
  apply Ultra.BundleLaws.unique pass (a.pt (.slot B (w+l.t))).pass
  rw [src]
  exact .of_forall fun k => (l.raw_obj F B w k).symm

end Line.Build
end OAI.NumberTheory.BSD.RADCOM.Renew
