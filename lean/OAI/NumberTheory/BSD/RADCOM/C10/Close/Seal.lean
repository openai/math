module
public import OAI.NumberTheory.BSD.RADCOM.C10.Close.Cover
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Approx
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Ten
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Ten
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift

/-!
# A good cover gives the seated slots

* Apply `Platen` and then recovery.
* From the rank-and-degree recovery of OK cuts and our price law,
  get price witnesses.
* Turn the ticket into a final replay by absorbing its extension.
  Extend replay by continuity in penalty targets (uniformly).

-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology

/-! ## From positive width, and by continuity -/

namespace CanReplay
open OAI.NumberTheory.HeckeWeil.AR

variable {X ι : Type*} [ValLat X] [OrderBot X] [LenZero X] [Fintype ι]
  {vis : X → Prop} {h v : Deg X ℝ} {p : Pens ι X} {t m : ℝ} {c : X}

theorem of_push_bot (w : ℝ)
    (H : CanReplay vis h v (p.push w ⊥) (t+w) m c) :
    CanReplay vis h v p t m c := by
  have hshift (g : Deg X ℝ) (d : X) :
      g.clamped (p.push w ⊥) (t+w) d d m = g.clamped p t d d m := by
    unfold Deg.clamped
    congr 1
    refine Deg.P_congr (fun _ => .rfl) fun x _ => ?_
    simp only [Deg.pObj_push, gap_of_ge bot_le, LenZero.len_bot]
    unfold Deg.pObj
    ring
  simpa only [CanReplay, hshift, Deg.P_push_bot,
    show t+w+m-w=t+m by ring, show t+w-m-w=t-m by ring] using H

theorem of_tendsto [TopologicalSpace X] [ContinuousInf X] [ContinuousLen X]
    (hh : h.Feasible) (hv : v.Feasible) (hp : p.Nonneg)
    {q : ℕ → Pens ι X} (ht : Tendsto q atTop (𝓝 p)) (hw : ∀ n, (q n).w = p.w)
    (H : ∀ n, CanReplay vis h v (q n) t m c) :
    CanReplay vis h v p t m c := by
  let err (b : Pens ι X) := ∑ i, p.w i * gap (b.tgt i) (p.tgt i)
  have he : Continuous err := by unfold err; fun_prop
  have cont : Continuous (fun b => dueReplay h v b t m c - err b) := by
    have hc {g : Deg X ℝ} (hg : g.Feasible) :
        Continuous (fun b : Pens ι X => g.clamped b t c c m) :=
      (hg.continuous_P' (by fun_prop) continuous_const).sub continuous_const
    exact ((((hc hh).add (hc hv)).sub (((hv.continuous_P' continuous_id continuous_const).add
      (hv.continuous_P' continuous_id continuous_const)).div_const _))).sub he
  have lim := (cont.tendsto p).comp ht
  simp only [show err p = 0 by simp [err], sub_zero] at lim
  intro ε hpε
  obtain ⟨n,hn⟩ := (lim.eventually
    (lt_mem_nhds (sub_lt_self _ (half_pos hpε)))).exists
  obtain ⟨d, hd, hy⟩ := H n _ (half_pos hpε)
  have loss : h.clamped (q n) t d d m - h.clamped p t d d m ≤ err (q n) := by
    rw [Deg.clamped, Deg.clamped, sub_sub_sub_cancel_right]
    refine hh.sub_P_le_of_loss (fun x _ => ?_) _
    simpa only [Pens.loss_push, add_sub_add_right_eq_sub] using hp.loss_change (hw n).symm x
  change _ < dueReplay h v (q n) t m c - err (q n) at hn
  change dueReplay h v (q n) t m c - ε / 2 ≤ _ at hy
  refine ⟨d, hd, ?_⟩
  change dueReplay h v p t m c - ε ≤ _
  linarith only [hn, hy, loss]

end CanReplay

/-! ## Bundle and pack facts for letters -/

open Sheet Diag Cfg OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

namespace Close
section Letter
universe u
variable [UPTheory]
  {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D} {G : QGroup}
  {r : Realize G F L ℍ} {M : D.G.Ob}
  {C : Type} [Fintype C]

public theorem nl_blank [FreeUl U] [Pack.Theory.{u}]
    (hr : r.Valid M) {P : Pack F L} (hp : P.NL) :
    (r.letterPack (C := C) 0 P).NL :=
  (Pack.NL.ten_univ (fun _ => hr.blank)).mul hp

end Letter
variable [UPTheory]
  {ι : Type 1} {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D} {G : QGroup}
  {I : Type 1} [Preorder I] {s : Kit} {Ω : Samples}
  {Φ : s.N.Map D.G}

namespace Cover.Good
variable [Φ.PP] [Φ.Sym] {p : Portfolio s Ω I} {ext : Φ.Link → Pack F L}
  {R : Cover G p ext} (hr : R.Good)
  {C : Type} [Fintype C]

include hr

theorem form (c : C → Cfg G ι) (y : Φ.Link) :
    D.Form (R.r.letterObj c (ext y)) (R.slots.host C y) :=
  (D.form_ten_univ (fun i => hr.valid.form (c i))).mul
    ⟨(ext y).bundle, hr.extLaw.base y⟩

theorem full (c : C → Cfg G ι) (y : Φ.Link) :
    (R.δ c y).FullOn (R.slots.host C y).full := by
  rw [← (hr.form c y).eta]
  exact (hr.form c y).bundle.fullOn

omit [D.Here] in
theorem pressureH [Nonempty C] (i) (y : Φ.Link) (x : QCol C)
    {J : Type} [Fintype J] {b : Pens J ((p.prog i).Tpl C y.src)} (hb : b.Nonneg) (t : ℝ) :
    (R.δ (allH x) y).P (b.map (R.eval i y)) t =
      ((p.prog i).allStage C y.src).W 0 x b t := by
  rw [hr.pressure _ _ _ hb, probe_allH]

section

variable [FreeUl U] [Pack.Theory.{1}]

theorem neutral_letter (c : C → Cfg G ι) (y : Φ.Link) :
    D.Neutral (R.r.letterObj c (ext y)) :=
  (Coh.neutral_ten (fun i _ => hr.neutral (c i))).mul
    (hr.extLaw.nl y).neutral

theorem presses : R.recd.Presses R.slots where
  toCoherent := hr.coherent
  vis_eq := rfl
  rk := hr.rk
  len a i y T := (hr.len i y T).trans (Prog.ρ_allStage _ a _ T)
  full y x := hr.full (allH x) y
  deg_nonpos h := (hr.neutral_letter _ _).le h
  deg_host y x := by
    rw [← (hr.form (allH x) y).eta]
    exact (D.deg_full _).trans (hr.neutral_letter (allH x) y).eq
  exact_P a i y _ _ x _ hb t :=
    (hr.pressureH i y _ hb t).trans (Prog.W_allStage ..)

end

/-! ## Make the replay -/

variable [Nonempty C] {J : Type} [Fintype J]

omit [D.Here] in
theorem payment (i) (y : Φ.Link) (x : QCol C)
    {b : Pens J ((p.prog i).Tpl C y.src)} (hb : b.Nonneg)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (T) :
    ((p.prog i).allStage C y.src).payment x b t m T =
      (R.δ (allH x) y).clamped (b.map (R.eval i y)) t (R.eval i y T) (R.eval i y T) m := by
  rw [Stage.payment, Deg.clamped, hr.len, ← Pens.map_push, ← Pens.map_push,
    hr.pressureH i y _ ((hb.push hm T).push hm T)]

section
omit [D.Here]

variable [s.Law] (y : Φ.Link) (x : QCol C)

theorem replay_pos (i) {b : Pens J ((p.prog i).Tpl C y.src)}
    (hb : b.Nonneg) {t m c} (hm : 0 < m) (ht : m < t)
    (hc : (R.pack (C := C) 0 y).Wit c) :
    CanReplay (R.slots.Vis C y) (R.δ (allH x) y) (R.δ (allV x) y)
      (b.map (R.eval i y)) t m c := by
  intro ε hε
  obtain ⟨S,e,T,hT⟩ := hr.ticket i y x hb hm ht hc hε
  obtain ⟨j,hij,f,hef⟩ : ∃ j, ∃ hij : i ≤ j, ∃ f : S.Ext ((p.prog j).allStage C y.src),
      ∀ U, (e.trans f).lift U = (p.step hij).lift U := by
    obtain ⟨j,hij,f,hef⟩ := hr.port.absorb (a := .refl C) e
    exact ⟨j,hij,f,fun U => hef.lift_eq U⟩
  have bp : (b.map e.lift).Nonneg := hb
  have bq : ((b.map e.lift).map f.lift).Nonneg := hb
  have be : ((b.map e.lift).map f.lift).map (R.eval j y) = b.map (R.eval i y) := by
    rw [Pens.map_map, Pens.map_map]
    congr 1
    funext W
    rw [← Stage.Ext.trans_lift, hef]
    exact hr.coherent.lift hij y W
  refine ⟨R.eval j y (f.lift T), subset_closure ⟨j,_,rfl⟩, hT.trans_eq ?_⟩
  rw [← f.payment_lift x bp hm.le,
    hr.payment j y x bq hm.le, be]

theorem replay_eval (i) {b : Pens J ((p.prog i).Tpl C y.src)}
    (hb : b.Nonneg) (t : ℝ) {m c} (hm : 0 < m)
    (hc : (R.pack (C := C) 0 y).Wit c) :
    CanReplay (R.slots.Vis C y) (R.δ (allH x) y) (R.δ (allV x) y)
      (b.map (R.eval i y)) t m c := by
  obtain ⟨w,hw⟩ := exists_gt (max 0 (m-t))
  obtain ⟨hw,hw'⟩ := max_lt_iff.mp hw
  have h := hr.replay_pos y x i (hb.push hw.le ⊥) hm (sub_lt_iff_lt_add'.mp hw') hc
  have e : R.eval (C := C) i y ⊥ = ⊥ := (hr.coherent.natural i).bot ..
  rw [Pens.map_push, e] at h
  exact .of_push_bot w h

end

/-! ## With the record closure laws -/

section

variable (hs : R.recd.StageLaw R.slots)
include hs

theorem replay [s.Law] (y : Φ.Link) (x : QCol C) :
    Replay (R.slots.Vis C y) (R.pack (C := C) 0 y).Wit
      (R.δ (allH x) y) (R.δ (allV x) y) := by
  intro J _ b hb hv t m hm c hc
  obtain ⟨i, w, hw, hlim⟩ := (hs.law (.refl C) y).approx_pens hv
  refine .of_tendsto (hr.full _ _).feasible (hr.full _ _).feasible hb hlim hw fun n =>
    hr.replay_eval y x (i n) ?_ t hm hc
  exact fun k => show 0 ≤ (w n).w k from (hw n).symm ▸ hb k

theorem pressure_vis (c : C → Cfg G ι)
    {y} {b : Pens J D.G.Cut} (hb : b.Nonneg)
    (hv : ∀ j, R.slots.Vis C y (b.tgt j)) (t : ℝ) :
    (R.δ c y).P b t = (R.δ (allH (probe U c)) y).P b t := by
  obtain ⟨i, w, hw, hlim⟩ := (hs.law (.refl C) y).approx_pens hv
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hr.full _ _).feasible.tendsto_P hlim tendsto_const_nhds)
    ((hr.full _ _).feasible.tendsto_P hlim tendsto_const_nhds)
    (Eventually.of_forall fun n => ?_)
  have hw' : (w n).Nonneg := fun k => (hw n).symm ▸ hb k
  exact (hr.pressure _ _ _ hw' t).trans (hr.pressureH _ _ _ hw' t).symm

variable [s.Recovery] [FreeUl U] [Pack.Theory.{1}]

theorem wit {A : Type} [Fintype A] [Nonempty A] {a : A ↪ C} {y u}
    (hu : (R.slots.read a y).OK u) (x : QCol A) :
    (R.pack (allH ((QMat.select a).adj * x)) y).Wit u := by
  have h := Kit.Recovery.out (hs.law a y)
  obtain ⟨i,T,Q,hQ,ht,hq,-⟩ := h.recover hu
  let P := R.pack (allH ((QMat.select a).adj * x)) y
  have he : ((R.slots.read a y).q u).quad x = D.deg P.tgt u := by
    rw [h.quadratic hu, show P.tgt = _ from R.r.letterPack_tgt (isH_allH _) _]
    rfl
  have hp (n) : P.Price (R.eval (i n) y (T n)) ((Q n).quad x) :=
    hr.price _ _ ((Prog.bare_allStage ..).mpr ((hQ n).bare x))
  refine ⟨?_⟩
  rw [← he]
  exact P.closed_price.mem_of_tendsto
    (ht.prodMk_nhds ((HMat.continuous_quad.tendsto _).comp
      (hq.prodMk_nhds tendsto_const_nhds)))
    (Eventually.of_forall hp)

theorem blank {y u} (hu : R.slots.Vis C y u) :
    (R.pack (C := C) 0 y).Wit u := by
  have hc := (nl_blank (C := C) hr.valid (hr.extLaw.nl y)).closed
  refine closure_minimal ?_ hc hu
  rintro _ ⟨i,T,rfl⟩
  have h := hr.wit hs ((Kit.Recovery.out (hs.law (.refl C) y)).ok i T) 0
  rw [QMat.mul_zero] at h
  have same : (R.pack (allH (0 : QCol C)) y).Same (R.pack (C := C) 0 y) :=
    (Pack.Same.ten_univ (fun _ => hr.H_zero)).mul (.refl _)
  exact same.wit h

theorem seated [s.Law] : R.slots.Seated ext R.r where
  valid := hr.valid
  H_zero := hr.H_zero
  V_zero := hr.V_zero
  degree _ _ := rfl
  pressure := fun c => fun hb => hr.pressure_vis hs c hb
  out := hr.blank hs
  wit := hr.wit hs
  replay := hr.replay hs

end

public theorem finalize_cover [FreeUl U] [Pack.Theory.{1}]
    [s.Law] [s.CostLimit] [s.Recovery] [Nonempty I] [IsDirectedOrder I]
    [Φ.Total] [Φ.LengthPreserving] [Platen] :
    R.recd.StageLaw R.slots ∧ R.slots.Law ∧ R.slots.Seated ext R.r := by
  obtain ⟨hs, h⟩ := Platen.close hr.port hr.presses
  exact ⟨hs, h, hr.seated hs⟩

end Cover.Good
end Close

end OAI.NumberTheory.BSD.RADCOM.C10
