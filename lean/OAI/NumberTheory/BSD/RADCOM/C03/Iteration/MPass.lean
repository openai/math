module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Tight
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Slice

/-!
# Bounded-moment bundle limits via tight intervals

The cell in a tight slice has UI by exact convergence of calls and puts:
its segment transform about absolute degrees and ranks converges to
the raw transform. Subtract the endpoint offsets to get UI. Hence an
actual bundle limit to realize the profile.

We relate arbitrary BM-limit bundle to ambient sequence by `MPass`.
No uniqueness needed. The price claim is exact: every finite coming-in
price is attained or improved after subtracting p, and every regular
cut of bundle has a recovery sequence with price getting +p.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open OAI.NumberTheory.HeckeWeil.AR Sheet Filter Topology

variable [UPTheory] {ι : Type*} [Small.{1} ι]
  {U : Ultrafilter ι} {W : ι → Coh} {X : Coh}
  {L : Limit U W X}

namespace Row

variable {a b : Row L}
variable {s t : ∀ i, (W i).C.Slice} {m n : L.g.UPLink}

namespace Tight
variable (h : a.Tight s m)
include h

theorem eta : ∀ᶠ i in U, (W i).η.ob (cell s i) = m.src i :=
  h.slices.src_obj.mono fun _ h => h.symm

theorem tgt : m.tgt = a.g.tgt := h.slices.tgt_obj

variable [∀ i, (W i).Core] [FreeUl U]

theorem H (t : ℝ) :
    Tendsto (fun i => ((a.grading i).onSeg (lo s i) (hi s i)).H t) U (𝓝 (a.raw.H t)) := by
  have same : (a.raw.onSeg ⊥ a.top).Same a.raw := {
    iff _ := ⟨And.left, fun hx => ⟨hx,bot_le,a.relaxed.le hx⟩⟩
    eq _ := rfl }
  rw [← same.H]
  exact (a.relaxed.restrict_Icc a.laws h.lower h.upper
    (.of_forall fun i => (Row.slices s i).lo_le_hi)).tendsto_H tendsto_const_nhds

omit [FreeUl U] in
theorem segment : ∀ᶠ i in U, (a.grading i).Segment (lo s i) (hi s i) ∧
    (W i).slope (cell s i) = (a.grading i).seg (lo s i) (hi s i) := by
  filter_upwards [h.sat] with i hs
  unfold grading
  rw [← h.host i]
  exact ⟨hs.host.good.segment hs.reg_lo hs.reg_hi (Row.slices s i).lo_le_hi, hs.slope_eq⟩

theorem call (t) :
    Tendsto (fun i => ((W i).slope (cell s i)).call t) U (𝓝 (a.C t - a.p)) := by
  rw [← a.score_bot t]
  refine ((h.H t).sub (a.relaxed.tendsto_score h.lower tendsto_const_nhds)).congr' ?_
  filter_upwards [h.segment] with i hi
  rw [hi.2,hi.1.call]

theorem put (t) :
    Tendsto (fun i => ((W i).slope (cell s i)).put t) U (𝓝 (a.P t - a.q)) := by
  rw [← a.sub_score_top t]
  refine ((h.H t).sub (a.relaxed.tendsto_score h.upper tendsto_const_nhds)).congr' ?_
  filter_upwards [h.segment] with i hi
  rw [hi.2,hi.1.put]

theorem adm : Adm U W (cell s) := by
  refine ⟨h.obj_bundle, ⟨a.r + 1, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [h.obj_bundle,h.rank_cell.eventually (ge_mem_nhds (lt_add_one _))]
      with i hi le
    rw [hi.slope_mass]
    exact le
  obtain ⟨t,hc,hp⟩ := ((a.call_tail.eventually
    (gt_mem_nhds (show a.p < ε + a.p from lt_add_of_pos_left _ hε))).and
    ((a.put_tail.comp tendsto_neg_atTop_atBot).eventually
      (gt_mem_nhds (show a.q < ε + a.q from lt_add_of_pos_left _ hε)))).exists
  exact ⟨t, ((h.call t).eventually (ge_mem_nhds (sub_lt_iff_lt_add.mpr hc))).and
    ((h.put (-t)).eventually (ge_mem_nhds (sub_lt_iff_lt_add.mpr hp)))⟩

variable {B : X.C.Ob} {x : X.G.Cut}

theorem lower_price (pass : L.Pass (cell s) m B) (hx : a.raw.Reg x) :
    X.Reg B x ∧ a.raw.deg x - a.p ≤ X.deg B x := by
  obtain ⟨xs,xsrec,bt⟩ := a.relax.recover_between a.valCone.repLat a.laws h.lower h.upper hx
    bot_le (a.relaxed.le hx)
  have cut := h.slices.push xsrec.rep
  rw [Ob.push_whole, inf_eq_left.mpr (a.relaxed.le hx)] at cut
  have ev : ∀ᶠ i in U, (W i).Reg ((s i).host) (xs i) :=
    xsrec.ev.mono fun i hi => by rw [h.host]; exact hi
  apply (L.passLaw.relax pass).lower cut
    ((h.sat.and ev).mono fun _ hi => hi.1.reg_push hi.2)
  refine (xsrec.lim.sub h.lower.lim).congr' ?_
  filter_upwards [h.sat,ev] with i hs hi
  obtain ⟨l,u⟩ := bt i (Row.slices s i).lo_le_hi
  have eq := hs.deg_push hi l u
  rw [h.host] at eq
  exact eq.symm

omit [FreeUl U] [∀ i, (W i).Core] in
theorem upper_price (pass : L.Pass (cell s) m B) (hx : X.Reg B x) :
    ∃ xs, a.g.Cut xs x ∧ (∀ᶠ i in U, (W i).Reg (a.src i) (xs i)) ∧
      Tendsto (fun i => (W i).deg (a.src i) (xs i)) U (𝓝 (X.deg B x + a.p)) := by
  obtain ⟨ys,yr⟩ := (L.passLaw.relax pass).upper hx
  have host : x ≤ a.g.tgt.full := by
    rw [← h.tgt, ← (L.passLaw.typed pass).2.2.2]
    exact hx.le
  have cut := h.slices.pull yr.rep
  rw [Ob.pull_whole, inf_eq_left.mpr host] at cut
  refine ⟨_,cut, ?_, (yr.lim.add h.lower.lim).congr' ?_⟩
  · filter_upwards [h.sat,yr.ev] with i hs hi
    rw [← h.host]
    exact hs.reg_pull hi
  · filter_upwards [h.sat,yr.ev] with i hs hi
    have eq := hs.deg_pull hi
    rw [h.host] at eq
    exact eq.symm

end Tight
end Row

variable (L)

def MPass (A : ∀ i, (W i).C.Ob) (l : L.g.UPLink) (B : X.C.Ob) : Prop :=
  ∃ a : Row L, (∀ᶠ i in U, A i = a.src i) ∧ a.g = l ∧
    ∃ s m, a.Tight s m ∧ L.Pass (Row.cell s) m B

namespace MPass

variable {L} {A A' : ∀ i, (W i).C.Ob} {l l' : L.g.UPLink} {B B' : X.C.Ob}

theorem congr (h : L.MPass A l B) (e : ∀ᶠ i in U, A i = A' i) : L.MPass A' l B :=
  let ⟨a,ea,k⟩ := h
  ⟨a, (e.and ea).mono fun _ h => h.1.symm.trans h.2, k⟩

theorem eta (h : L.MPass A l B) : X.η.ob B = l.tgt :=
  let ⟨_,_,eq,_,_,t,p⟩ := h
  eq ▸ (L.passLaw.typed p).2.2.2.trans t.tgt

theorem bundle (h : L.MPass A l B) : X.Bundle B :=
  let ⟨_,_,_,_,_,_,p⟩ := h
  (L.passLaw.typed p).2.2.1

variable [∀ i, (W i).Core] [FreeUl U]

theorem mul (h : L.MPass A l B) (k : L.MPass A' l' B') :
    L.MPass (A * A') (l*l') (B*B') := by
  obtain ⟨a,e,rfl,_,_,t,p⟩ := h
  obtain ⟨b,f,rfl,_,_,u,q⟩ := k
  exact ⟨a.mul b, (e.and f).mono (fun _ h => congrArg₂ (· * ·) h.1 h.2), rfl,
    _, _, t.mul u, L.passLaw.pass_mul p q⟩

theorem plus (h : L.MPass A l B) (k : L.MPass A' l' B') :
    L.MPass (fun i => A i ⊞ A' i) (l.plus l') (B ⊞ B') := by
  obtain ⟨a,e,rfl,_,_,t,p⟩ := h
  obtain ⟨b,f,rfl,_,_,u,q⟩ := k
  exact ⟨a.plus b, (e.and f).mono (fun _ h => congrArg₂ (· ⊞ ·) h.1 h.2), rfl,
    _, _, t.plus u, L.passLaw.pass_plus p q⟩

theorem exists_of_row (a : Row L) : ∃ B, L.MPass a.src a.g B := by
  obtain ⟨s,m,t⟩ := a.exists_tight
  obtain ⟨_,p⟩ := L.passLaw.exists_pass t.adm m t.eta
  exact ⟨_,a,.of_forall fun _ => rfl,rfl,s,m,t,p⟩

theorem of_pass (hp : L.Pass A l B) : L.MPass A l B := by
  let b : L.BLink := ⟨_,_,_,hp⟩
  let a : Row L := {
    g := l
    src := A
    bundle := b.bundle_src
    eta := b.eta_src
    d := _
    degree := b.d
    bdd := b.adm.ui.call 0 }
  exact ⟨a,.of_forall fun _ => rfl,rfl,_,_,a.tight_whole b.adm,hp⟩

variable (A l B)

structure Profile (p q : ℝ) : Prop where
  p_nonneg : 0 ≤ p
  q_nonneg : 0 ≤ q
  lower {xs x r} : l.Cut xs x → (∀ᶠ i in U, (W i).Reg (A i) (xs i)) →
    Tendsto (fun i => (W i).deg (A i) (xs i)) U (𝓝 r) →
    X.Reg B x ∧ r - p ≤ X.deg B x
  upper {x} : X.Reg B x →
    ∃ xs, l.Cut xs x ∧ (∀ᶠ i in U, (W i).Reg (A i) (xs i)) ∧
      Tendsto (fun i => (W i).deg (A i) (xs i)) U (𝓝 (X.deg B x + p))
  call (t) : Tendsto (fun i => ((W i).slope (A i)).call t) U (𝓝 ((X.slope B).call t + p))
  put (t) : Tendsto (fun i => ((W i).slope (A i)).put t) U (𝓝 ((X.slope B).put t + q))

variable {A l B}

theorem profile (h : L.MPass A l B) : ∃ p q, Profile A l B p q := by
  obtain ⟨a,e,rfl,_,_,tight,pass⟩ := h
  let b : L.BLink := ⟨_,_,_,pass⟩
  refine ⟨_,_,a.p_nonneg,a.q_nonneg,?_,?_,?_,?_⟩
  · intro xs x r cut ev lim
    obtain ⟨rx,le⟩ := a.relax.lower cut ((e.and ev).mono fun i h =>
      show (W i).Reg (a.src i) (xs i) from h.1 ▸ h.2)
      (lim.congr' (e.mono fun i eq => congrArg₂ (W i).deg eq rfl))
    obtain ⟨rX,ge⟩ := tight.lower_price pass rx
    exact ⟨rX,(sub_le_sub le le_rfl).trans ge⟩
  · intro x rx
    obtain ⟨xs,cut,ev,lim⟩ := tight.upper_price pass rx
    exact ⟨xs,cut, (e.and ev).mono fun _ h => h.1 ▸ h.2,
      lim.congr' (e.mono fun _ eq => congrArg₂ _ eq.symm rfl)⟩
  · intro t
    rw [show (X.slope B).call t = a.C t - a.p from
      tendsto_nhds_unique (b.slope.slCall t) (tight.call t), sub_add_cancel]
    apply (a.call t).congr'
    filter_upwards [e] with i hi
    rw [hi]
  · intro t
    rw [show (X.slope B).put t = a.P t - a.q from
      tendsto_nhds_unique (b.slope.slPut t) (tight.put t), sub_add_cancel]
    apply (a.put t).congr'
    filter_upwards [e] with i hi
    rw [hi]

end MPass
end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
