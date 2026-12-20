module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Slice
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.HMap
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Pin
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer

set_option linter.unusedSectionVars false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
  {F : W.Strong V} {L : Joint U V D} {Φ : CoreAction W G}
variable {P : Pack F L} {c : ι → ℝ} {B : ZSeq G ι → D.C.Ob}
variable {s : Slide F L G}

lemma moveSlice (h : s.Shows Φ c P B) (z) :
    ∀ᶠ i in U, Φ.MoveSlice (s.host i) (s.slice 1 i) (s.slice z i) (z i) := by
  filter_upwards [h.host 1, h.sat 1, h.host z, h.sat z,
    h.lo.code 1, h.hi.code 1, h.lo.tr z, h.hi.tr z]
    with i e a f b l u l' u'
  exact ⟨⟨a, e, l, u⟩, b, f, l', u'⟩

public lemma slopeInterval [Φ.Optimal] (h : s.Shows Φ c P B) (z) :
    ∀ᶠ i in U, W.slope (s.slice z i).obj =
      (W.slope (s.slice 1 i).obj).dilate (z i).R :=
  (moveSlice h z).mono fun _ m => m.slope

structure Stance (h : s.Shows Φ c P B) (x : D.G.Cut)
    (u : ι → W.G.Cut) (v : ZSeq G ι → ι → W.G.Cut) : Prop where
  clear : ∀ᶠ i in U, W.Clear (s.clear i).obj (u i)
  cut : s.shadow.g.Cut (fun i => F.g.cut (u i)) x
  dancing : Dancing Φ U s.host (fun z i => (s.interval z i).pull (v z i))
  reg (z) : ∀ᶠ i in U, W.Reg (s.slice z i).obj (v z i)

variable {h : s.Shows Φ c P B} {x : D.G.Cut} {u : ι → W.G.Cut} {v : ZSeq G ι → ι → W.G.Cut}

lemma clearPull (h : s.Shows Φ c P B)
    (cu : ∀ᶠ i in U, W.Clear (s.clear i).obj (u i)) :
    ∀ᶠ i in U, W.Clear (s.host i) ((s.pale i).pull (u i)) := by
  filter_upwards [h.clear_sat, h.clear_host, h.clear_lo, cu] with i sat e lo ci
  rw [← e] at lo ⊢
  refine ⟨sat.reg_pull ci.reg, lo.neutral, ?_⟩
  rw [sat.deg_pull ci.reg, ci.eq, lo.eq, add_zero]

namespace Stance

variable (g : Stance h x u v)
include g

lemma shifted (z) : ∀ᶠ i in U, W.Reg (s.terms c z i) (v z i) :=
  (g.reg z).mono fun _ r => r.shift _ _

lemma mapped (z) : ∀ᶠ i in U, V.Reg ((s.link z).src i) (F.g.cut (v z i)) := by
  filter_upwards [g.shifted z, h.src z] with i r e
  rw [e]
  exact F.reg r

lemma distance_limit (z) {y} (rep : (s.link z).g.Cut (fun i => F.g.cut (v z i)) y) :
    Tendsto (fun i => dist ((s.interval z i).pull (v z i))
      ((s.pale i).pull (u i))) U (𝓝 (dist y x)) := by
  refine ((h.align z).dist_pull rep g.cut).congr' ?_
  filter_upwards [g.reg z, g.clear, h.sat z, h.clear_sat, h.host z, h.clear_host]
    with i a b s₁ s₂ e f
  rw [s₁.eta.pull_map F.g a.le, s₂.eta.pull_map F.g b.reg.le]
  apply F.dist_cut (A := W.η.ob (s.host i))
  · rw [← e]; exact s₁.eta.pull_le _
  · rw [← f]; exact s₂.eta.pull_le _

variable [Φ.Optimal] {z : ZSeq G ι}

lemma represents (rep : (s.link z).g.Cut (fun i => F.g.cut (v z i)) x) (w) :
    (s.link w).g.Cut (fun i => F.g.cut (v w i)) x := by
  let y := (s.link w).g.cut (fun i => F.g.cut (v w i))
  have ky : (s.link w).g.Cut (fun i => F.g.cut (v w i)) y := by
    apply (s.link w).g.cut_self
    filter_upwards [g.mapped w, (s.link w).eta_src] with i a e
    rw [← e]
    exact a.le
  suffices dist y x = 0 by rwa [← dist_eq_zero.mp this]
  refine tendsto_nhds_unique (g.distance_limit w ky) ?_
  have close := g.distance_limit z rep
  rw [dist_self] at close
  refine close.congr' ?_
  filter_upwards [clearPull h g.clear, g.dancing.code 1, g.dancing.tr z, g.dancing.tr w]
    with i a b ez ew
  have d (t) := b.core.dist_tr (a.core Φ) t
  simp only [a.tr] at d
  rw [← ez, ← ew, d, d]

lemma scale (w) : ∀ᶠ i in U,
    V.deg ((s.link w).src i) (F.g.cut (v w i)) =
      (w i).R * V.deg ((s.link 1).src i) (F.g.cut (v 1 i)) := by
  filter_upwards [moveSlice h w, h.src 1, h.src w, g.dancing.code 1, g.dancing.tr w,
    g.reg 1, g.reg w, g.shifted 1, g.shifted w] with i m e f k t r r' q q'
  have l : len (v w i) = len (v 1 i) := by
    have e := k.core.len_tr (w i)
    rw [t, m.sat.eta.len_pull r.le, m.sat'.eta.len_pull r'.le,
      ← m.lower, m.lo.core.len_tr] at e
    exact add_right_cancel e
  have d : W.deg (s.slice w i).obj (v w i) =
      (w i).R * W.deg (s.slice 1 i).obj (v 1 i) := by
    have d₁ := m.sat.deg_pull r
    have d₂ := m.sat'.deg_pull r'
    rw [m.host] at d₁
    rw [m.host', ← t, ← m.lower, m.lo.deg_tr, k.deg_tr, d₁, mul_add] at d₂
    exact add_right_cancel d₂.symm
  rw [f, e, F.deg q', F.deg q]
  unfold Slide.terms rotated
  rw [(W.place none).deg_shift _ r', (W.place none).deg_shift _ r, l, d, ZSeq.one_apply, Z.R_one]
  ring

lemma lim (recov : (s.link z).Recover (fun i => F.g.cut (v z i)) x) (w) :
    Tendsto (fun i => V.deg ((s.link w).src i) (F.g.cut (v w i))) U
      (𝓝 ((w.lim U).R * (D.deg (B z) x / (z.lim U).R))) := by
  rw [← h.tgt z]
  refine ((w.tendsto_R U).mul (recov.lim.div (z.tendsto_R U)
    (z.lim U).R_pos.ne')).congr' ?_
  filter_upwards [g.scale z, g.scale w] with i e f
  rw [Pi.div_apply, f, e, mul_div_cancel_left₀ _ (z i).R_pos.ne']

lemma lower (recov : (s.link z).Recover (fun i => F.g.cut (v z i)) x) (w) :
    D.Reg (B w) x ∧ D.deg (B z) x / (z.lim U).R ≤ D.deg (B w) x / (w.lim U).R := by
  rw [← h.tgt w, le_div_iff₀' (w.lim U).R_pos]
  exact (s.link w).relax.lower (g.represents recov.cut w) (g.mapped w) (g.lim recov w)

end Stance

variable [Φ.Optimal]

lemma base [Pack.Family F L] (h : s.Shows Φ c P B) (hx : P.Wit x) :
    ∃ u v, Stance h x u v ∧
      ∀ z, (s.link z).g.Cut (fun i => F.g.cut (v z i)) x := by
  obtain ⟨u, q⟩ := (h.shadow_same.symm.wit hx).exists_quote
  have clear : ∀ᶠ i in U, W.Clear (s.clear i).obj (u i) := by
    filter_upwards [q.clear, h.clear_obj] with i a e
    rwa [e]
  have cu := clearPull h clear
  refine ⟨u, (fun z i => (s.interval z i).push ((s.pale i).pull (u i))),
    ⟨clear, q.cut, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro z
    filter_upwards [moveSlice h z, cu] with i m a
    rw [m.sat'.eta.pull_push']
    exact ((a.code Φ).inf m.target.hi).sup m.target.lo
  · intro z
    filter_upwards [moveSlice h z, cu] with i m a
    have b := a.core Φ
    rw [m.sat.eta.pull_push', m.sat'.eta.pull_push',
      (b.inf m.hi.core).tr_sup m.lo.core, b.tr_inf m.hi.core, m.lower, m.upper, a.tr]
  · intro z
    filter_upwards [moveSlice h z, cu] with i m a
    rw [← m.host'] at a
    exact m.sat'.reg_push a.reg
  · intro z
    refine ((h.align z).symm.move q.cut).congr ?_
    filter_upwards [moveSlice h z, h.clear_sat, clear, cu] with i m e a b
    rw [← m.host'] at b
    rw [e.eta.pull_map F.g a.reg.le, m.sat'.eta.push_map F.g b.reg.le]

lemma moveOptimizer (s t : ℝ) (A : W.C.Ob) (p : Pens Unit W.G.Cut) :
    (W.D ((W.place none).shift s A)).PHi p t = (W.D A).PHi p (t + s) := by
  have e : ((W.D A).penalize p |>.shift s).Same
      ((W.D ((W.place none).shift s A)).penalize p) := by
    refine ⟨fun _ => (Place.reg_shift ..).symm, ?_⟩
    intro X hx
    change W.Reg A X at hx
    simp [Deg.shift, Deg.penalize, (W.place none).deg_shift s hx]
    ring
  rw [Deg.PHi, ← e.hi, Deg.hi_shift, Deg.PHi, neg_add', sub_eq_add_neg]

/-- Pin at the scaled cost, around a moving target v. -/
def optimize (s : Slide F L G) (c : ι → ℝ) (v : ZSeq G ι → ι → W.G.Cut) (t : ι → ℝ)
    (z : ZSeq G ι) (i : ι) : W.G.Cut :=
  (W.D (s.terms c z i)).PHi (.single ((z i).R * (t i + t i)) (v z i)) ((z i).R * t i)

lemma optimize_eq (t : ι → ℝ) (z : ZSeq G ι) (i : ι) :
    optimize s c v t z i =
      (W.D (s.slice z i).obj).PHi (.single ((z i).R * (t i + t i)) (v z i))
        ((z i).R * (t i + c i)) := by
  rw [optimize, Slide.terms, rotated, moveOptimizer, ← mul_add]

lemma optimize_stance (g : Stance h x u v) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Stance h x u (optimize s c v t) := by
  have nn (z : ZSeq G ι) i : 0 ≤ (z i).R * (t i + t i) :=
    mul_nonneg (z i).R_pos.le (add_nonneg (ht i) (ht i))
  refine ⟨g.clear, g.cut, ⟨?_, ?_⟩, ?_⟩
  · intro z
    filter_upwards [moveSlice h z, g.dancing.code z] with i m k
    rw [optimize_eq]
    refine m.target.code_pull_PHi ?_ ?_ _
    · exact fun _ => nn z i
    · exact fun _ => k
  · intro z
    filter_upwards [moveSlice h z, g.dancing.code 1, g.dancing.tr z] with i m k tr
    rw [optimize_eq, optimize_eq, ZSeq.one_apply, Z.R_one, one_mul, one_mul]
    refine m.tr_pull_PHi ?_ ?_ ?_ _
    · exact fun _ => add_nonneg (ht i) (ht i)
    · exact fun _ => k
    exact Pens.ext rfl (funext fun _ => tr)
  · intro z
    filter_upwards [h.sat z] with i sat
    rw [optimize_eq]
    refine sat.obj.good.closedLaw.PHi_reg ?_ _
    exact fun _ => nn z i

variable [FreeUl U] [Pack.Family F L] {z : ZSeq G ι}

lemma optimize_recover (h : s.Shows Φ c P B) (hx : P.Wit x) (rx : D.Reg (B z) x) :
    ∃ u v, Stance h x u v ∧ (s.link z).Recover (fun i => F.g.cut (v z i)) x := by
  obtain ⟨u, v, g, rep⟩ := base h hx
  rw [← h.tgt z] at rx
  obtain ⟨t, pos, win⟩ := pin _ (rep z) rx
  let r i := t i / (z i).R
  have hr i : 0 ≤ r i := div_nonneg (pos i) (z i).R_pos.le
  refine ⟨_, _, optimize_stance g hr, win _ ?_⟩
  filter_upwards [h.src z, g.shifted z] with i e a
  have eq : (z i).R * r i = t i := mul_div_cancel₀ _ (z i).R_pos.ne'
  rw [optimize, mul_add, eq, e]
  have nn : (Pens.single (t i + t i) (v z i)).Nonneg := fun _ => add_nonneg (pos i) (pos i)
  exact F.popt nn (fun _ => a.le) (a.bundle.good.closedLaw.PHi_opt nn (t i))

public lemma cost (b : Bare Φ c P B) (hx : P.Wit x) (rx : D.Reg (B z) x) (w) :
    D.Reg (B w) x ∧
      D.deg (B z) x / (z.lim U).R = D.deg (B w) x / (w.lim U).R := by
  obtain ⟨s, h⟩ := b.exists_slide
  obtain ⟨_, _, g, r⟩ := optimize_recover h hx rx
  obtain ⟨rw, le⟩ := g.lower r w
  obtain ⟨_, _, g', r'⟩ := optimize_recover h hx rw
  exact ⟨rw, le.antisymm (g'.lower r' z).2⟩

public theorem witnessLaws : Slide.Shows.Laws F L Φ where
  witness h hx rx := by
    obtain ⟨_, _, g, r⟩ := optimize_recover h hx rx
    refine ⟨_, _, g.clear, g.cut, g.dancing, g.reg, g.shifted, fun w => ?_, fun w => ?_⟩
    · obtain ⟨reg, eq⟩ := cost h.bare hx rx w
      rw [← h.tgt w] at reg eq
      refine ⟨g.represents r.cut w, reg, g.mapped w, ?_⟩
      have l := g.lim r w
      rwa [eq, mul_div_cancel₀ _ (w.lim U).R_pos.ne'] at l
    · simpa only [dist_self] using g.distance_limit w (g.represents r.cut w)

end OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
