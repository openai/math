module
public import OAI.NumberTheory.BSD.C07.Pair.One.Rich
public import OAI.NumberTheory.BSD.C07.Pair.Fiber
import OAI.NumberTheory.BSD.C07.Pair.One.Shave
import OAI.NumberTheory.BSD.C04.Panel.Stable

noncomputable section

open Filter Set OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.BSD.C07

variable {L : Type*} [RankLat L] {B : Box} {slot : Box → L}
  {G : Type*} [Infinite G]

open BoxLaw

@[expose] public section

section Panels

/-- Stability of the box slots for a panel. -/
def Acts (B : Box) (slot : Box → L) (p : Panel L G) : Prop :=
  ∀ ⦃b : Box⦄, b ≤ B → p.Stable (slot b)

variable {p q : Panel L G}

namespace Acts

variable (hp : Acts B slot p) (hs : BoxLaw B slot) (t : ℝ)

include hp hs in
theorem bandStable (g : G) (d : ℝ) : BandStable B slot (p.pkt g d) := by
  intro l r h
  rw [← Panel.Stable.pkt_inf_sup (hp h.left_le) (hp h.right_le), (h.isCompl hs).sup_eq_top,
    inf_top_eq]

def fiber : Panel (hs.Fiber t) G where
  width := p.width
  pos := p.pos
  pkt g r := hs.eval t (p.pkt g r)
  mono g := (hs.eval_mono t).comp (p.mono g)
  law s d := by
    rw [← hs.eval_finset_sup t (f := fun g => p.pkt g (d g))
      (fun g _ => hp.bandStable hs g (d g)), len_top, total_fiber]
    refine tendsto_nhds_unique (hs.tendsto_len_eval t _)
      (tendsto_const_nhds.congr fun n => ?_)
    rw [inf_comm _ (slot _), (hp (B.leftZoom_le t n)).len_inf_span s d,
      ← mul_assoc, hs.zoom_len]

theorem stable {x} (hx : p.Stable x) : (hp.fiber hs t).Stable (hs.eval t x) := by
  apply Panel.stable_of_le
  intro g r
  change _ ≤ len (_ ⊓ hs.eval t (p.pkt g r))
  rw [← hs.eval_inf]
  refine le_of_tendsto_of_tendsto'
    ((hs.tendsto_len_eval t x).mul_const _) (hs.tendsto_len_eval t _) (fun n => ?_)
  rw [inf_right_comm x (p.pkt g r), (hx.inf (hp (B.leftZoom_le t n))).len_inf_pkt, ← mul_assoc]
  exact le_rfl

theorem comm (hq : Acts B slot q) (h : p.Comm q) :
    (hp.fiber hs t).Comm (hq.fiber hs t) :=
  fun g r => hp.stable hs t (h g r)

omit [Infinite G] in
theorem stable_age (hp : Acts B slot p) (u : ℝ) : p.Stable (ageCut B slot u) := by
  rw [ageCut]
  split
  · exact hp ⟨le_rfl, min_le_left _ _⟩
  · exact p.stable_bot

end Acts

private theorem stable_scale {x} (hx : p.Stable x) {r : ℝ} (hr : 0 < r) :
    (p.scale r hr).Stable x := by
  refine Panel.stable_of_le fun g d => ?_
  rw [Panel.scale_width, Panel.scale_pkt, hx.len_inf_pkt]
  have hm : Monotone (fun t => t / r) :=
    fun _ _ h => div_le_div_of_nonneg_right h hr.le
  have he : max (d / r) 0 = max d 0 / r := by rw [hm.map_max, zero_div]
  rw [he, div_mul_eq_div_div]

end Panels

namespace Coupling

namespace GlobalFits

variable {p q : Coupling L G} (hp : p.GlobalFits B slot) (t : ℝ)

omit [Infinite G] in
theorem acts_v (hp : p.GlobalFits B slot) : Acts B slot p.v :=
  fun _ hb => (hp.stable hb).1

omit [Infinite G] in
theorem acts_h (hp : p.GlobalFits B slot) : Acts B slot p.h :=
  fun _ hb => (hp.stable hb).2

/-- Pair on frequency fiber, in physical units. -/
def fiber : Coupling (hp.law.Fiber t) G where
  v := (hp.acts_v.fiber hp.law t).scale (Real.exp t) (Real.exp_pos t)
  h := hp.acts_h.fiber hp.law t

theorem width_v : (hp.fiber t).v.width = Real.exp t * p.v.width := rfl

theorem width_h : (hp.fiber t).h.width = p.h.width := rfl

theorem eval_v (g : G) (d : ℝ) :
    hp.law.eval t (p.v.pkt g d) = (hp.fiber t).v.pkt g (Real.exp t * d) := by
  change _ = hp.law.eval t (p.v.pkt g (_ / _))
  rw [mul_div_cancel_left₀ _ (Real.exp_pos t).ne']

theorem eval_h (g : G) (d : ℝ) :
    hp.law.eval t (p.h.pkt g d) = (hp.fiber t).h.pkt g d := rfl

theorem eval_rect (g : G) (d k : ℝ) :
    hp.law.eval t (p.rect g d k) = (hp.fiber t).rect g (Real.exp t * d) k := by
  rw [rect, rect, eval_inf, eval_v, eval_h]

theorem fiber_stable {x} (hx : p.Stable x) :
    (hp.fiber t).Stable (hp.law.eval t x) :=
  ⟨stable_scale (hp.acts_v.stable hp.law t hx.1) (Real.exp_pos _), hp.acts_h.stable hp.law t hx.2⟩

theorem fiber_fits : (hp.fiber t).Fits (hp.law.fage t) where
  vh g d := stable_scale (hp.acts_v.stable hp.law t (hp.vh g d)) (Real.exp_pos _)
  stable u := hp.fiber_stable t ⟨hp.acts_v.stable_age u, hp.acts_h.stable_age u⟩

theorem fiber_comm (hq : q.GlobalFits B slot) (h : p.Comm q) :
    (hp.fiber t).Comm (hq.fiber t) := by
  obtain ⟨hv, hv', hh', hh⟩ := h
  exact ⟨fun g _ => stable_scale (hp.acts_v.stable hp.law t (hv g _)) (Real.exp_pos _),
          fun g _ => stable_scale (hp.acts_v.stable hp.law t (hv' g _)) (Real.exp_pos _),
          fun g _ => hp.acts_h.stable hp.law t (hh' g _),
          fun g _ => hp.acts_h.stable hp.law t (hh g _)⟩

end GlobalFits
end Coupling

private theorem zoom_age (hs : BoxLaw B slot) (t : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ B.h) :
    ageCut B slot u ⊓ slot (B.leftZoom t n) =
      withAge slot (B.leftZoom t n).band u := by
  rw [hs.ageCut_inf_slot (B.leftZoom_le t n) (B.leftZoom_h t n), withAge]
  split
  · rename_i h
    rw [ageCut_of_le h (hu.trans (B.leftZoom_h t n).ge)]
  · rename_i h
    rw [ageCut_of_nonpos (le_of_not_gt h)]

namespace Coupling.GlobalFits

omit [Infinite G] in
private theorem pkt_left (P : Panel L G) (g : G) (d : ℝ) :
    Tendsto (P.pkt g) (𝓝[<] d) (𝓝 (P.pkt g d)) := by
  have hc : Continuous (fun x => len (P.pkt g x)) := by simp_rw [P.len_pkt]; fun_prop
  rw [tendsto_iff_dist_tendsto_zero, ← sub_self (len (P.pkt g d))]
  refine (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto d))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (dist_rank_of_le (P.mono g (show x < d from hx).le)).symm

variable {p : Coupling L G}

omit [Infinite G] in
private theorem le_plain (I : Band) (g : G) {u cap b c T : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ cap) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : u + b + c / I.lower ≤ T) :
    withAge slot I u ⊓ p.rect g b c ≤ p.plainDiag slot I cap T := by
  unfold plainDiag
  exact le_iSup_of_le g (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hu'
    (le_iSup_of_le b (le_iSup_of_le hb (le_iSup_of_le c (le_iSup_of_le hc
      (le_iSup_of_le h le_rfl))))))))

private def zoomDiag (B : Box) (slot : Box → L) (p : Coupling L G) (t cap T : ℝ) (n : ℕ) :
    Iic (slot (B.leftZoom t n)) :=
  ⟨p.plainDiag slot (B.leftZoom t n).band cap T ⊓ _, inf_le_right⟩

private theorem diag_le_lim (hp : p.GlobalFits B slot) {t : ℝ} (ht : t ∈ B.band.Ioc)
    {cap : ℝ} (hc : cap ≤ B.h) (e : ℝ) :
    (hp.fiber t).diag (hp.law.fage t) cap (Real.exp t) e ≤
      (hp.law.fiberRLim t).lim (zoomDiag B slot p t cap (e / Real.exp t)) := by
  refine diag_le fun g u hu hu' b hb c hc₀ bound => ?_
  rw [rect]
  rcases eq_or_ne c 0 with rfl | hc'
  · rw [Panel.pkt_zero, inf_bot_eq, inf_bot_eq]
    exact bot_le
  refine le_of_tendsto
    (tendsto_const_nhds.inf_nhds (tendsto_const_nhds.inf_nhds (pkt_left (hp.fiber t).h g c))) ?_
  filter_upwards [Ioo_mem_nhdsLT (hc₀.lt_of_ne (Ne.symm hc'))] with d hd
  have he := Real.exp_pos t
  have htend : Tendsto (fun n =>
      u + b / Real.exp t + d / (B.leftZoom t n).band.lower)
      atTop (𝓝 (u + b / Real.exp t + d / Real.exp t)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div (Box.tendsto_leftZoom ht).rexp he.ne')
  have hstrict : u + b / Real.exp t + d / Real.exp t < e / Real.exp t := by
    rw [lt_div_iff₀ he, add_mul, add_mul, div_mul_cancel₀ d he.ne', div_mul_cancel₀ b he.ne',
      mul_comm u]
    exact (add_lt_add_right hd.2 _).trans_le bound
  change hp.law.eval t (ageCut B slot u) ⊓
    (hp.law.eval t (p.v.pkt g (b / Real.exp t)) ⊓ hp.law.eval t (p.h.pkt g d)) ≤ _
  rw [← eval_inf, ← eval_inf]
  refine (hp.law.fiberRLim t).lim_mono (zoomUltra_le ?_)
  filter_upwards [htend.eventually (gt_mem_nhds hstrict)] with n hn
  refine Subtype.coe_le_coe.mp (le_inf ?_ inf_le_right)
  rw [coe_zoomSeq, inf_right_comm, zoom_age hp.law t n (hu'.trans hc)]
  exact le_plain _ g hu hu' (div_nonneg hb he.le) hd.1.le (le_of_lt hn)

private theorem scale_identity {ν a c h : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (hc : 0 < c) (hh : 0 < h) (w m e cap u : ℝ) :
    w * (m * (a * ν + c) / (h * a * c) *
      ((max (e / ν - u) 0 ^ 2 - max (e / ν - cap) 0 ^ 2) / 2)) =
    (w * m) * (primitive ν e cap - primitive ν e u) / (h * harm (ν * a) c) := by
  have hm (x : ℝ) : max (e / ν - x) 0 = max (e - ν * x) 0 / ν := by
    rw [← max_div_div_right hν.le, zero_div, sub_div, mul_div_cancel_left₀ _ hν.ne']
  rw [hm, hm, primitive, primitive, harm, mul_comm a ν]
  field_simp
  ring

private theorem ageHeight_eq (B : Box) (slot : Box → L) (t : ℝ) (n : ℕ) :
    withAge slot (B.leftZoom t n).band B.h = slot (B.leftZoom t n) := by
  rw [withAge, dite_eq_left B.pos]
  exact congrArg slot (Box.ext rfl (B.leftZoom_h t n).symm)

theorem fiber_upper (hp : p.GlobalFits B slot) (hupp : p.GlobalUpper B slot)
    {t : ℝ} (ht : t ∈ B.band.Ioc) :
    (hp.fiber t).Upper (hp.law.fage t) (Real.exp t) := by
  intro u cap e hu hu' hc he
  refine (gap_mono_left (hp.diag_le_lim ht hc e) _).trans ?_
  rw [← eval_ageCut, eval, fage_height, width_v, width_h, total_fiber]
  apply le_of_tendsto' ((hp.law.fiberRLim t).tendsto_gap ..)
  intro n
  change zoomScale B t n *
    gap (p.plainDiag slot (B.leftZoom t n).band cap (e / Real.exp t) ⊓ _)
      (ageCut B slot u ⊓ slot (B.leftZoom t n)) ≤ _
  rw [zoom_age hp.law t n (hu'.trans hc), ← hp.law.zoom_len t n,
    ← scale_identity (Real.exp_pos t) p.v.pos p.h.pos B.pos]
  refine mul_le_mul_of_nonneg_left (?_) (zoomScale_pos t n).le
  refine (gap_mono_left inf_le_left _).trans
    ((hupp _ (B.leftZoom_le t n).1 u cap _ hu hu' hc ?_).trans ?_)
  · have h := (le_min_iff.mp he).1
    rw [width_v] at h
    rw [sub_le_iff_le_add, div_le_iff₀ (Real.exp_pos t), mul_comm, mul_add]
    exact sub_le_iff_le_add.mp h
  · rw [ageHeight_eq, Band.upper, Box.leftZoom_hi ht]

end Coupling.GlobalFits

end

section Lift

variable {L' : Type*} [RankLat L'] {slot' : Box → L'}

private structure Liftable (B : Box) (slot : Box → L) (slot' : Box → L')
    (f : L → L') : Prop where
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  gap_le : ∃ C, ∀ x y, gap (f x) (f y) ≤ C * gap x y
  map_slot {b} (hb : b ≤ B) : f (slot b) = slot' b
  bot : f ⊥ = ⊥

namespace Liftable

variable {f : L → L'} (hf : Liftable B slot slot' f) (hs : BoxLaw B slot)
  (hs' : BoxLaw B slot') (t : ℝ)

include hf in
private theorem mono : Monotone f := by
  intro x y h
  rw [← sup_eq_right, ← hf.sup, sup_eq_right.mpr h]

private abbrev Zoom (B : Box) (slot : Box → L) (t : ℝ) :=
  ∀ n, Iic (slot (B.leftZoom t n))

private def send (x : Zoom B slot t) : Zoom B slot' t := fun n =>
  ⟨f (x n), (hf.mono (x n).property).trans_eq (hf.map_slot (B.leftZoom_le t n))⟩

private def lift : hs.Fiber t → hs'.Fiber t :=
  (hs.fiberRLim t).lift (fun x => (hs'.fiberRLim t).lim (hf.send t x))

private theorem send_mono (x y : Zoom B slot t)
    (h : (hs.fiberRLim t).lim x ≤ (hs.fiberRLim t).lim y) :
    (hs'.fiberRLim t).lim (hf.send t x) ≤ (hs'.fiberRLim t).lim (hf.send t y) := by
  obtain ⟨C, hC⟩ := hf.gap_le
  rw [← gap_eq_zero]
  refine le_antisymm ?_ (gap_nonneg ..)
  rw [← mul_zero C]
  refine le_of_tendsto_of_tendsto' ((hs'.fiberRLim t).tendsto_gap ..)
    (((hs.fiberRLim t).lim_le_iff.mp h).const_mul C) (fun n => ?_)
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC (x n) (y n)) (zoomScale_pos t n).le

private theorem lift_lim (x : Zoom B slot t) :
    hf.lift hs hs' t ((hs.fiberRLim t).lim x) = (hs'.fiberRLim t).lim (hf.send t x) :=
  (hs.fiberRLim t).lift_lim _
    (fun _ _ h => le_antisymm (hf.send_mono hs hs' t _ _ h.le)
      (hf.send_mono hs hs' t _ _ h.ge)) _

private theorem lift_sup (x y : hs.Fiber t) :
    hf.lift hs hs' t (x ⊔ y) = hf.lift hs hs' t x ⊔ hf.lift hs hs' t y := by
  obtain ⟨x, rfl⟩ := (hs.fiberRLim t).surj x
  obtain ⟨y, rfl⟩ := (hs.fiberRLim t).surj y
  rw [← RLim.lim_sup, lift_lim, lift_lim, lift_lim, ← RLim.lim_sup]
  exact congrArg _ (funext fun n => Subtype.ext (hf.sup (x n) (y n)))

private theorem lift_eval (x : L) (y : L')
    (h : ∀ b ≤ B, b.h = B.h → f (x ⊓ slot b) = y ⊓ slot' b) :
    hf.lift hs hs' t (hs.eval t x) = hs'.eval t y := by
  rw [eval, lift_lim, eval]
  exact congrArg _ (funext fun n => Subtype.ext
    (h _ (B.leftZoom_le t n) (B.leftZoom_h t n)))

private theorem lift_age (u : ℝ) :
    hf.lift hs hs' t ((hs.fage t).boxlet u) = (hs'.fage t).boxlet u := by
  apply hf.lift_eval
  intro b hb he
  rw [hs.ageCut_inf_slot hb he, hs'.ageCut_inf_slot hb he, ageCut, ageCut]
  split
  · exact hf.map_slot ⟨hb.1, (min_le_left ..).trans hb.2⟩
  · exact hf.bot

end Liftable

namespace Coupling

variable {p : Coupling L G} {p' : Coupling L' G}
  (hp : p.GlobalFits B slot) (hp' : p'.GlobalFits B slot') (t : ℝ)
  {f : L → L'}

/-- Shortenings carry over to zoom limits. -/
private theorem fiber_shortens {g : G} {d : ℝ}
    (h : p.ShortensBox B slot slot' p' g d f) :
    ∃ F, (hp.fiber t).ShortensAge (hp.law.fage t)
      (hp'.fiber t) (hp'.law.fage t) g d F := by
  have hf : Liftable B slot slot' f :=
    ⟨h.map_sup, ⟨1, fun x y => (h.gap_le x y).trans_eq (one_mul _).symm⟩,
      h.map_slot, h.map_bot⟩
  refine ⟨hf.lift hp.law hp'.law t, {
    width := h.width
    map_sup := hf.lift_sup hp.law hp'.law t
    vwidth := congrArg (Real.exp t * ·) h.vwidth
    height := rfl
    age := hf.lift_age hp.law hp'.law t
    len_map := ?_
    pkt := ?_
    pkt_of_ne := ?_
    vpkt := ?_
  }⟩
  · intro X
    obtain ⟨x, rfl⟩ := (hp.law.fiberRLim t).surj X
    rw [Liftable.lift_lim, ← hp.eval_h, eval]
    refine tendsto_nhds_unique
      ((hp'.law.fiberRLim t).tendsto_len _)
      (((hp.law.fiberRLim t).tendsto_gap ..).congr fun n => ?_)
    suffices gap (x n : L) (p.h.pkt g d ⊓ slot (B.leftZoom t n)) =
        len (f (x n)) from congrArg (zoomScale B t n * ·) this
    rw [h.len_map, gap_eq, gap_eq, inf_comm (p.h.pkt g d), ← inf_assoc, inf_eq_left.mpr (x n).property]
  · intro c
    apply hf.lift_eval
    intro b hb _
    rw [inf_comm, h.stable_inf_pkt (hp.stable hb).2, h.map_slot hb, h.pkt, inf_comm]
  · intro i hi c
    apply hf.lift_eval
    intro b hb _
    rw [inf_comm, h.stable_inf_pkt (hp.stable hb).2, h.map_slot hb, h.pkt_of_ne i hi, inf_comm]
  · intro i b
    apply hf.lift_eval
    intro z hz _
    rw [h.stable_inf (hp.vh.symm _ _) (hp.stable hz).2, h.vpkt, h.map_slot hz]

private theorem coe_sup {z : L} {ι : Type*} (s : Finset ι) (x : ι → Iic z) :
    ((s.sup x : Iic z) : L) = s.sup fun i => (x i : L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sup_insert, Finset.sup_insert, Iic.coe_sup, ih]

private theorem direct_limit (hs : BoxLaw B slot) {u v : ℝ} (hu : u ≤ B.h) (hv : v ≤ B.h)
    {ι : Type*} (s : Finset ι) (x : L) (y : ι → L) (c d : ℝ)
    (h : ∀ I ≤ B.band,
      gap ((withAge slot I v ⊓ x) ⊔ s.sup (fun i => withAge slot I v ⊓ y i))
          (withAge slot I u) =
        (len (withAge slot I v) - len (withAge slot I u)) * c / d) :
    gap (((hs.fage t).boxlet v ⊓ hs.eval t x) ⊔
        s.sup (fun i => (hs.fage t).boxlet v ⊓ hs.eval t (y i))) ((hs.fage t).boxlet u) =
      (len ((hs.fage t).boxlet v) - len ((hs.fage t).boxlet u)) * c / d := by
  simp_rw [← hs.eval_ageCut, ← hs.eval_inf, eval]
  rw [← RLim.lim_finset_sup, ← RLim.lim_sup]
  refine tendsto_nhds_unique ((hs.fiberRLim t).tendsto_gap ..)
    (((((hs.fiberRLim t).tendsto_len _).sub ((hs.fiberRLim t).tendsto_len _)).mul_const c
      |>.div_const d).congr fun n => ?_)
  have hg (a b : Iic (slot (B.leftZoom t n))) : gap a b = gap (a : L) b := rfl
  have hl (a : Iic (slot (B.leftZoom t n))) : len a = len (a : L) := rfl
  have he (z : L) : (ageCut B slot v ⊓ z) ⊓ slot (B.leftZoom t n) =
      withAge slot (B.leftZoom t n).band v ⊓ z := by
    rw [inf_right_comm, zoom_age hs t n hv]
  rw [hg, hl, hl, Iic.coe_sup, coe_sup]
  simp_rw [coe_zoomSeq, he, zoom_age hs t n hu, zoom_age hs t n hv]
  rw [h _ (B.leftZoom_le t n).1, ← mul_sub, mul_assoc, mul_div_assoc]

private theorem fiber_appends {w : ℝ} {Y : Panel L' G}
    (h : p.AppendsTrialBox B slot slot' p' Y w f) :
    ∃ Y' F, (hp.fiber t).AppendsTrial (hp.law.fage t)
      (hp'.fiber t) (hp'.law.fage t) Y' w F := by
  have hf : Liftable B slot slot' f :=
    ⟨h.map_sup, ⟨w, fun x y => le_of_eq (h.gap_map x y)⟩, h.map_slot, h.map_bot⟩
  have hy : Acts B slot' Y := fun _ hb => h.stable hb
  have lift_eval (x) :
      hf.lift hp.law hp'.law t (hp.law.eval t x) = hp'.law.eval t (f x) := by
    apply hf.lift_eval
    intro b hb _
    rw [h.map_inf, h.map_slot hb]
  refine ⟨hy.fiber hp'.law t, hf.lift hp.law hp'.law t, {
    width := h.width
    map_sup := hf.lift_sup hp.law hp'.law t
    vwidth := congrArg (Real.exp t * ·) h.vwidth
    hwidth := h.hwidth
    height := rfl
    age := hf.lift_age hp.law hp'.law t
    vy := fun g d => stable_scale (hp'.acts_v.stable hp'.law t (h.vy g d)) (Real.exp_pos _)
    xy := hp'.acts_h.comm hp'.law t hy h.xy
    stable := fun u => hy.stable hp'.law t (hy.stable_age u)
    map_inf := ?_
    len_map := ?_
    vpkt := ?_
    hpkt := ?_
    direct := ?_
  }⟩
  · intro x y
    obtain ⟨x, rfl⟩ := (hp.law.fiberRLim t).surj x
    obtain ⟨y, rfl⟩ := (hp.law.fiberRLim t).surj y
    rw [← RLim.lim_inf, Liftable.lift_lim, Liftable.lift_lim, Liftable.lift_lim, ← RLim.lim_inf]
    exact congrArg _ (funext fun n => Subtype.ext (h.map_inf (x n) (y n)))
  · intro x
    obtain ⟨x, rfl⟩ := (hp.law.fiberRLim t).surj x
    rw [Liftable.lift_lim]
    refine tendsto_nhds_unique ((hp'.law.fiberRLim t).tendsto_len _)
      ((((hp.law.fiberRLim t).tendsto_len _).const_mul w).congr fun n => ?_)
    change w * (_ * len (x n : L)) = _ * len (f (x n))
    rw [h.len_map, mul_left_comm]
  · intro i b
    exact (lift_eval _).trans (congrArg (hp'.law.eval t) (h.vpkt i (b / Real.exp t)))
  · intro i c
    exact (lift_eval _).trans (congrArg (hp'.law.eval t) (h.hpkt i c))
  · intro u v hu huv hv s b c g hg d hd hd' hb hc hbc hsum
    simp only [rect]
    change gap ((_ ⊓ hp'.law.eval t (p'.h.pkt g d)) ⊔
      s.sup (fun i => _ ⊓ (hp'.law.eval t (p'.h.pkt i (b i)) ⊓ hp'.law.eval t (Y.pkt i (c i))))) _ = _
    simp_rw [← hp'.law.eval_inf]
    apply direct_limit t hp'.law (huv.trans hv) hv
    exact fun I hI => h.direct I hI u v hu huv hv s b c g hg d hd hd' hb hc hbc hsum

end Coupling
end Lift

namespace PairSystem

universe v
variable (S : PairSystem.{v} G B)

private inductive FiberValid (t : ℝ) :
    {K : Type v} → [RankLat K] → Coupling K G → Age K → Prop
  | intro {L : Type v} [RankLat L] {slot} {p : Coupling L G} (hp : S.valid slot p) :
    FiberValid t ((S.fits hp).fiber t) ((S.fits hp).law.fage t)

private def fiberSystem {t : ℝ} (ht : t ∈ B.band.Ioc) : DiagSystem.{v} G (Real.exp t) where
  pos := Real.exp_pos t
  valid := S.FiberValid t
  fits h := by
    cases h with | intro hp => exact (S.fits hp).fiber_fits t
  upper h := by
    cases h with | intro hp => exact (S.fits hp).fiber_upper (S.upper hp) ht
  widen h d hd := by
    cases h with | intro hp =>
      obtain ⟨_, _, _, _, hq, g⟩ := S.widen hp d hd
      exact ⟨_, _, _, _, FiberValid.intro hq, fun i =>
        (g i).elim fun _ hf => Coupling.fiber_shortens (S.fits hq) (S.fits hp) t hf⟩
  narrow h d hd hd' := by
    cases h with | intro hp =>
      obtain ⟨_, _, _, _, hq, g⟩ := S.narrow hp d hd hd'
      exact ⟨_, _, _, _, FiberValid.intro hq, fun i =>
        (g i).elim fun _ hf => Coupling.fiber_shortens (S.fits hp) (S.fits hq) t hf⟩
  trial {_ _ p} _ h w hw := by
    have hw' : 0 < w := by exact_mod_cast p.v.pos.trans hw
    cases h with | intro hp =>
      obtain ⟨_, _, _, _, _, _, hq, hf⟩ := S.trial hp w hw'
      obtain ⟨_, _, he⟩ := Coupling.fiber_appends (S.fits hp) (S.fits hq) t hf
      exact ⟨_, _, _, _, _, _, FiberValid.intro hq, he⟩

end PairSystem

/-- One-pair geometry in each frequency fiber. -/
public theorem PairRich.fiber_good [PairOneGood]
    {L : Type 1} [RankLat L] {slot : Box → L}
    {G : Type} [Infinite G] {p : Coupling L G}
    (h : PairRich B slot p) {t : ℝ} (ht : t ∈ B.band.Ioc) :
    (h.fits.fiber t).DiagGood (h.fits.law.fage t) (Real.exp t) := by
  obtain ⟨S, hp⟩ := h
  exact PairOneGood.diagGood (S.fiberSystem ht) (PairSystem.FiberValid.intro hp)

end OAI.NumberTheory.BSD.C07
