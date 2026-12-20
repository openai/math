module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr

/-!
# Chart relaxation

Suppose lawful charts `ci i` converge along an ultrafilter to a relaxed
chart `c`, in the sense of degree relaxation at linked frames, including
recovery at bottom and full cuts. This is `c.Relax ci L` (`L` the frame link
predicate).

Then `c` is lawful; matched frames, integral arrows, isometries etc pass
to the limit. This does *not* require the PP functor out of the generic
ultraproduct to be faithful or surjective on cuts. (Length hypotheses often
useful to construct a relaxed chart are not needed here.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Filter Topology Sheet

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {G : Sheet} {Gi : ι → Sheet} [∀ i, (Gi i).Length] {F : (UP U Gi).Map G}
  {S : Shell G} {Si : ∀ i, Shell (Gi i)}

/-- A frame link predicate, relating a limit frame, a family of frames,
and a link on the underlying carriers. -/
abbrev Shell.Links (S : Shell G) (Si : ∀ i, Shell (Gi i)) (F : (UP U Gi).Map G) :=
  S.F → (∀ i, (Si i).F) → F.UPLink → Prop

structure Shell.Linked (L : S.Links Si F) : Prop where
  ok {A a l} : L A a l → S.Ok A
  ev {A a l} : L A a l → ∀ᶠ i in U, (Si i).Ok (a i)
  src {A a l} : L A a l → ∀ᶠ i in U, l.src i = (Si i).η (a i)
  tgt {A a l} : L A a l → l.tgt = S.η A
  exists_link {A} : S.Ok A → ∃ a l, L A a l
  plus {A a l B b m} : L A a l → L B b m →
    L (S.plus A B) (fun i => (Si i).plus (a i) (b i)) (l.plus m)

namespace Chart

variable [F.PP] (c : Chart S ℝ) (ci : ∀ i, Chart (Si i) ℝ)

abbrev Recover (A : S.F) (a : ∀ i, (Si i).F) (l : F.UPLink) :=
  Deg.Recover U l.Cut (fun i => (ci i).D (a i)) (c.D A)

structure Relax (L : S.Links Si F) : Prop extends Shell.Linked L where
  laws : ∀ᶠ i in U, (ci i).Law
  ok_of_reg {A X} : c.Reg A X → S.Ok A
  relax {A a l} : L A a l →
    Deg.Relax U l.Cut (fun i => (ci i).D (a i)) (c.D A)
  recover_bot {A a l} : L A a l → c.Recover ci A a l ⊥ ⊥
  recover_full {A a l} : L A a l →
    c.Recover ci A a l (fun i => ((Si i).η (a i)).full) (S.η A).full

namespace Relax
variable {c ci} {L : S.Links Si F} (h : c.Relax ci L)
  {A B : S.F} {a b : ∀ i, (Si i).F} {l m n : F.UPLink}
  {X Y : G.Cut}
  {fs : ∀ i, (Gi i).Arr} {f : G.Arr}
include h

open Sheet.Ob Sheet.Arr Sheet.Map.UPLink

theorem tendsto_d (ha : L A a l) :
    Tendsto (fun i => (ci i).d (a i)) U (𝓝 (c.d A)) :=
  (h.recover_full ha).lim

theorem upper (ha : L A a l) (hx : c.Reg A X) :
    ∃ xs, c.Recover ci A a l xs X :=
  (h.relax ha).upper hx

theorem le (hx : c.Reg A X) : X ≤ (S.η A).full := by
  obtain ⟨_, _, ha⟩ := h.exists_link (h.ok_of_reg hx)
  obtain ⟨_, hr⟩ := h.upper ha hx
  rw [← h.tgt ha]
  exact hr.rep.le_full

theorem deg_law (ha : S.Ok A) : (c.D A).Law := by
  obtain ⟨a, l, ha⟩ := h.exists_link ha
  exact (h.relax ha).law
    ⟨fun x y => x.sup y, fun x y => x.inf y⟩
    ((h.laws.and (h.ev ha)).mono fun _ hi => hi.1.law hi.2)
    (h.recover_bot ha)

private theorem separate (oa : S.Ok A) (ob : S.Ok B) (hx : c.Reg (S.plus A B) X) :
    c.Reg A (((S.η A).fst (S.η B)).map X) ∧
    c.Reg B (((S.η A).inr (S.η B)).comap X) ∧
    c.deg (S.plus A B) X ≤ c.deg A (((S.η A).fst (S.η B)).map X) +
      c.deg B (((S.η A).inr (S.η B)).comap X) := by
  obtain ⟨a, l, ha⟩ := h.exists_link oa
  obtain ⟨b, m, hb⟩ := h.exists_link ob
  obtain ⟨xs, hr⟩ := h.upper (h.plus ha hb) hx
  rw [← h.tgt ha, ← h.tgt hb]
  have ev := ((h.ev ha).and ((h.ev hb).and (hr.ev.and h.laws))).mono
    (fun _ hi => hi.2.2.2.separate_right hi.1 hi.2.1 hi.2.2.1)
  have src := (h.src ha).and (h.src hb)
  refine And.imp_right (And.imp_right And.left) <| (h.relax ha).lower_two (h.relax hb)
    ((Arr.fst l m).map hr.rep) ((Arr.inr l m).comap hr.rep) ?_ ?_ hr.lim ?_
  all_goals
    filter_upwards [ev, src] with i hi si
    rw [si.1, si.2]
  · exact hi.1
  · exact hi.2.1
  · exact hi.2.2

private theorem of_box (oa : S.Ok A) (ob : S.Ok B)
    (lx : X ≤ (S.η A).full) (ly : Y ≤ (S.η B).full)
    (r : c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y)) :
    c.Reg A X ∧ c.Reg B Y ∧
      c.deg (S.plus A B) ((S.η A).box (S.η B) X Y) ≤ c.deg A X + c.deg B Y := by
  have s := h.separate oa ob r
  rwa [map_fst_box, comap_inr_box, inf_eq_left.mpr lx, inf_eq_left.mpr ly] at s

private theorem box (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) ∧
      c.deg (S.plus A B) ((S.η A).box (S.η B) X Y) = c.deg A X + c.deg B Y := by
  have oa := h.ok_of_reg hx
  have ob := h.ok_of_reg hy
  obtain ⟨a, l, ha⟩ := h.exists_link oa
  obtain ⟨b, m, hb⟩ := h.exists_link ob
  obtain ⟨xs, rx⟩ := h.upper ha hx
  obtain ⟨ys, ry⟩ := h.upper hb hy
  have r := rx.rep.box ry.rep
  rw [h.tgt ha, h.tgt hb] at r
  have ev := ((h.src ha).and (h.src hb)).and (h.laws.and (rx.ev.and ry.ev))
  obtain ⟨reg, ge⟩ := (h.relax (h.plus ha hb)).lower r
    (by
      filter_upwards [ev] with i hi
      rw [hi.1.1, hi.1.2]
      exact hi.2.1.box hi.2.2.1 hi.2.2.2)
    ((rx.lim.add ry.lim).congr' (by
      filter_upwards [ev] with i hi
      rw [hi.1.1, hi.1.2]
      exact (hi.2.1.deg_box hi.2.2.1 hi.2.2.2).symm))
  exact ⟨reg, ge.antisymm' (h.of_box oa ob (h.le hx) (h.le hy) reg).2.2⟩

section Corr
variable {T : Shell G} {Ti : ∀ i, Shell (Gi i)} {c' : Chart T ℝ}
  {ci' : ∀ i, Chart (Ti i) ℝ} {L' : T.Links Ti F} (h' : c'.Relax ci' L')
  {B : T.F} {b : ∀ i, (Ti i).F}
include h'

/-- Matching arrows between frames pass to the limit. -/
theorem corr (ha : L A a l) (hb : L' B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Corr (ci' i) (a i) (b i) (fs i)) :
    c.Corr c' A B f := by
  have on : f :ₒ S.η A ⟶ T.η B := by rw [← h.tgt ha, ← h'.tgt hb]; exact p.on
  have iso := p.iso (ev.mono fun _ hi => hi.iso)
  have fwd {X} (hx : c.Reg A X) : c'.Reg B (f.map X) ∧ c.deg A X ≤ c'.deg B (f.map X) := by
    obtain ⟨_, rx⟩ := h.upper ha hx
    exact (h'.relax hb).lower (p.map rx.rep)
      (((ev.and h.laws).and rx.ev).mono fun _ hi => hi.1.1.map hi.1.2 hi.2)
      (rx.lim.congr' ((ev.and rx.ev).mono fun _ hi => (hi.1.eq hi.2).symm))
  have rev {X} (lx : X ≤ (S.η A).full) (hy : c'.Reg B (f.map X)) :
      c.Reg A X ∧ c'.deg B (f.map X) ≤ c.deg A X := by
    obtain ⟨_, ry⟩ := h'.upper hb hy
    have ev' := ev.and (h'.laws.and ry.ev)
    have rep := p.comap ry.rep
    rw [Arr.comap_map, iso.mono.ker, on.src, inf_eq_left.mpr lx, bot_sup_eq] at rep
    exact (h.relax ha).lower rep
      (ev'.mono fun _ hi => hi.1.comap hi.2.1 hi.2.2)
      (ry.lim.congr' (ev'.mono fun _ hi => (hi.1.deg_comap hi.2.1 hi.2.2).symm))
  exact ⟨h.ok ha, h'.ok hb, on, iso,
    fun lx => ⟨fun hx => (fwd hx).1, fun hy => (rev lx hy).1⟩,
    fun hx => (fwd hx).2.antisymm' (rev (h.le hx) (fwd hx).1).2⟩

end Corr

theorem match_of (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Match (a i) (b i) (fs i)) :
    c.Match A B f :=
  h.corr h ha hb p ev

/-- Pole of a limit arrow, given bounds converging. -/
theorem rational (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Rational (a i) (b i) (fs i))
    {r : ι → ℝ} {s : ℝ} (lim : Tendsto r U (𝓝 s))
    (le : ∀ᶠ i in U, (ci i).pole (a i) (b i) (fs i) ≤ r i) :
    c.Rational A B f ∧ c.pole A B f ≤ s := by
  have on : f :ₒ S.η A ⟶ S.η B := by rw [← h.tgt ha, ← h.tgt hb]; exact p.on
  obtain ⟨reg, ge⟩ := (h.relax (h.plus ha hb)).lower_bound p.graph
    (ev.mono fun _ hi => hi.reg) ((h.tendsto_d ha).sub lim)
    (le.mono fun _ hi => sub_le_comm.mp hi)
  exact ⟨⟨h.ok ha, h.ok hb, on, reg⟩, sub_le_comm.mp ge⟩

theorem integral (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Integral (a i) (b i) (fs i)) :
    c.Integral A B f := by
  obtain ⟨rat, le⟩ := h.rational ha hb p (ev.mono fun _ hi => hi.toRational)
    tendsto_const_nhds (ev.mono fun _ hi => hi.pole_eq.le)
  have ge := (h.separate rat.ok_src rat.ok_tgt rat.reg).2.2
  rw [rat.on.isGraph.total, rat.on.isGraph.single] at ge
  have db : c.deg B ⊥ = 0 := (h.deg_law rat.ok_tgt).deg_bot
  rw [db, add_zero] at ge
  exact ⟨rat, le.antisymm (sub_nonneg.mpr ge)⟩

theorem law : c.Law where
  ok := h.ok_of_reg
  le := h.le
  law := h.deg_law
  full oa := by
    obtain ⟨_, _, ha⟩ := h.exists_link oa
    exact (h.recover_full ha).reg
  reg_box_iff oa ob lx ly :=
    ⟨fun r => ⟨(h.of_box oa ob lx ly r).1, (h.of_box oa ob lx ly r).2.1⟩,
      fun hr => (h.box hr.1 hr.2).1⟩
  deg_box hx hy := (h.box hx hy).2
  match_swap oa ob := by
    obtain ⟨a, l, ha⟩ := h.exists_link oa
    obtain ⟨b, m, hb⟩ := h.exists_link ob
    rw [← h.tgt ha, ← h.tgt hb]
    refine h.match_of (h.plus ha hb) (h.plus hb ha)
      ((Arr.snd l m).pair (Arr.fst l m)) ?_
    filter_upwards [h.src ha, h.src hb, h.ev ha, h.ev hb, h.laws] with i sa sb ua ub hi
    rw [sa,sb]
    exact hi.match_swap ua ub
  match_assoc oa ob oc := by
    obtain ⟨a, l, ha⟩ := h.exists_link oa
    obtain ⟨b, m, hb⟩ := h.exists_link ob
    obtain ⟨k, n, hk⟩ := h.exists_link oc
    rw [← h.tgt ha, ← h.tgt hb, ← h.tgt hk]
    refine h.match_of (h.plus (h.plus ha hb) hk) (h.plus ha (h.plus hb hk))
      (((Arr.fst l m).comp (Arr.fst _ n)).pair
        (((Arr.snd l m).comp (Arr.fst _ n)).pair (Arr.snd _ n))) ?_
    filter_upwards [h.src ha, h.src hb, h.src hk, h.ev ha, h.ev hb, h.ev hk, h.laws]
      with i sa sb sk ua ub uk hi
    simp only [Map.UPLink.src_plus, sa, sb, sk]
    exact hi.match_assoc ua ub uk
  match_swap23 oa ob oc := by
    obtain ⟨a, l, ha⟩ := h.exists_link oa
    obtain ⟨b, m, hb⟩ := h.exists_link ob
    obtain ⟨k, n, hk⟩ := h.exists_link oc
    rw [← h.tgt ha, ← h.tgt hb, ← h.tgt hk]
    refine h.match_of (h.plus ha (h.plus hb hk)) (h.plus ha (h.plus hk hb))
      ((Arr.id l).plus ((Arr.snd m n).pair (Arr.fst m n))) ?_
    filter_upwards [h.src ha, h.src hb, h.src hk, h.ev ha, h.ev hb, h.ev hk, h.laws]
      with i sa sb sk ua ub uk hi
    simp only [sa, sb, sk]
    exact hi.match_swap23 ua ub uk
  integral_id oa := by
    obtain ⟨a, l, ha⟩ := h.exists_link oa
    rw [← h.tgt ha]
    refine h.integral ha ha (Arr.id l) ?_
    filter_upwards [h.src ha, h.ev ha, h.laws] with i sa ua hi
    rw [sa]
    exact hi.integral_id ua

theorem isom (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Isom (a i) (b i) (fs i)) :
    c.Isom A B f :=
  (h.integral ha hb p (ev.mono fun _ hi => hi.toIntegral)).isom h.law
    (p.iso (ev.mono fun _ hi => hi.iso))
    (le_of_tendsto_of_tendsto (h.tendsto_d hb) (h.tendsto_d ha)
      ((ev.and h.laws).mono fun _ hi => (hi.1.d_eq hi.2).le))

/-- Preservation of tightness if and only if kernel and image recover. -/
theorem tight_iff (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Tight (a i) (b i) (fs i)) :
    c.Tight A B f ↔
      c.Recover ci A a l (fun i => (fs i).ker) f.ker ∧
      c.Recover ci B b m (fun i => (fs i).im) f.im := by
  constructor
  · intro hf
    exact ((h.relax ha).lower_two (h.relax hb) p.ker p.im
      ((ev.and h.laws).mono fun _ hi => hi.1.ker hi.2)
      ((ev.and h.laws).mono fun _ hi => hi.1.im hi.2)
      (h.tendsto_d ha) (ev.mono fun _ hi => hi.deg_ker_im.ge)).2.2.2 hf.deg_ker_im.le
  · rintro ⟨rk, ri⟩
    exact ⟨h.integral ha hb p (ev.mono fun _ hi => hi.toIntegral),
      tendsto_nhds_unique (rk.lim.add ri.lim)
        ((h.tendsto_d ha).congr' (ev.mono fun _ hi => hi.deg_ker_im.symm))⟩

theorem recover_box (ha : L A a l) (hb : L B b m) {xs ys}
    (rx : c.Recover ci A a l xs X) (ry : c.Recover ci B b m ys Y) :
    c.Recover ci (S.plus A B) (fun i => (Si i).plus (a i) (b i)) (l.plus m)
      (fun i => ((Si i).η (a i)).box ((Si i).η (b i)) (xs i) (ys i))
      ((S.η A).box (S.η B) X Y) := by
  have r := rx.rep.box ry.rep
  rw [h.tgt ha, h.tgt hb] at r
  have ev := h.laws.and (rx.ev.and ry.ev)
  refine ⟨r.congr ?_, h.law.box rx.reg ry.reg,
    ev.mono (fun _ hi => hi.1.box hi.2.1 hi.2.2), ?_⟩
  · filter_upwards [h.src ha, h.src hb] with i sa sb
    rw [sa,sb]
  · change Tendsto _ _ (𝓝 (c.deg _ _))
    rw [h.law.deg_box rx.reg ry.reg]
    exact (rx.lim.add ry.lim).congr'
      (ev.mono fun _ hi => (hi.1.deg_box hi.2.1 hi.2.2).symm)

end Relax
end Chart
end OAI.NumberTheory.BSD.RADCOM
