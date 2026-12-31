module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.PairSplit

/-! # Pulse pages and frequency bounds -/

@[expose] public section

noncomputable section

/-! ## Pulse pages and frequency bounds -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {G : Type*} [AddCommGroup G]
variable (D : Desk)

/-- Budget page of pulse elements. -/
abbrev page (c : D.U) : AddSubgroup (Pulse D.B G) := D.B.pulse G c

theorem turn : Monotone (D.page (G := G)) := fun _ _ h => Budget.pulse_mono D.closed h

theorem fold {v : Pulse D.B G} {c d} (h : v ∈ D.page c) (g : v ∈ D.page d) :
    v ∈ D.page (c ⊓ d) := by
  obtain ⟨w,rfl⟩ := Color.of_surjective _ v
  rw [page,Budget.of_mem_pulse D.closed] at h g ⊢
  intro i
  change _ ∈ D.B.ray _ _
  rw [D.B.ray_inf D.closed]
  exact ⟨h _,g _⟩

theorem page_closed {v : Pulse D.B G} {c d} (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → v ∈ D.page (c + ε • d)) : v ∈ D.page c :=
  (Shape.flat_regular (S := ℝ) D.closed).pulse_closed hd (le_refl 0) fun ε hε =>
    by simpa using h ε hε

theorem page_gone (x : Q) {c} (hw : D.span x c ≤ 0) :
    D.page (G := G) c = ⊥ := by
  obtain ⟨a,hp⟩ := D.exists_plate x
  refine bot_unique fun v hv => (feed_ray hv a).vanish fun J hj =>
    (hp.gone hj ?_).le
  rw [hp.shot_wid rfl]
  exact mul_nonpos_of_nonneg_of_nonpos J.lo_nonneg hw

variable (x : Q)

@[simp] theorem roofline_sup (c d) :
    D.roofline x (c ⊔ d) = max (D.roofline x c) (D.roofline x d) := by
  simp [roofline,add_max]

/-- Upper frequency subgroup. -/
def early (s : ℝ) : AddSubgroup (Pulse D.B G) where
  carrier := {v | ∃ c, v ∈ D.page c ∧ D.roofline x c ≤ s}
  zero_mem' := ⟨(s-D.ref x) • D.top x,AddSubgroup.zero_mem _, by simp [roofline]⟩
  add_mem' := by
    rintro _ _ ⟨c,hv,hc⟩ ⟨d,hw,hd⟩
    exact ⟨c ⊔ d, AddSubgroup.add_mem _ (D.turn le_sup_left hv) (D.turn le_sup_right hw),
      by rw [roofline_sup]; exact max_le hc hd⟩
  neg_mem' := by
    rintro _ ⟨c,hv,hc⟩
    exact ⟨c,AddSubgroup.neg_mem _ hv,hc⟩

/-- Lower frequency subgroup. -/
def late (s : ℝ) : AddSubgroup (Pulse D.B G) where
  carrier := {v | ∃ c, v ∈ D.page c ∧ D.lo x c ≤ -s}
  zero_mem' := ⟨(-s) • D.bot x,AddSubgroup.zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c,hv,hc⟩ ⟨d,hw,hd⟩
    exact ⟨c ⊔ d, AddSubgroup.add_mem _ (D.turn le_sup_left hv) (D.turn le_sup_right hw),
      max_le hc hd⟩
  neg_mem' := by
    rintro _ ⟨c,hv,hc⟩
    exact ⟨c,AddSubgroup.neg_mem _ hv,hc⟩

theorem early_mono : Monotone (D.early (G := G) x) := by
  rintro _ _ h _ ⟨c,hv,hc⟩; exact ⟨c,hv,hc.trans h⟩

theorem late_anti : Antitone (D.late (G := G) x) := by
  rintro _ _ h _ ⟨c,hv,hc⟩; exact ⟨c,hv,hc.trans (neg_le_neg h)⟩

variable {D x} {s t : ℝ} {v : Pulse D.B G} {c : D.U}

theorem fold_early (h : v ∈ D.early x s) (hv : v ∈ D.page c)
    (ht : s ≤ D.roofline x c + t) :
    v ∈ D.page (c + t • D.top x) := by
  obtain ⟨d,hd,hs⟩ := h
  exact D.turn (D.le_add_top inf_le_left ((D.hi_mono x inf_le_right).trans
    (by unfold roofline at *; linarith))) (D.fold hv hd)

theorem fold_late (h : v ∈ D.late x s) (hv : v ∈ D.page c)
    (ht : -s ≤ D.lo x c + t) :
    v ∈ D.page (c + t • D.bot x) := by
  obtain ⟨d,hd,hs⟩ := h
  exact D.turn (D.le_add_bot inf_le_left ((D.lo_mono x inf_le_right).trans
    (hs.trans ht))) (D.fold hv hd)

theorem early_closed (h : ∀ ε : ℝ, 0 < ε → v ∈ D.early x (s+ε)) : v ∈ D.early x s := by
  obtain ⟨c,hc,_⟩ := h 1 one_pos
  refine ⟨c + (s - D.roofline x c) • D.top x,
    D.page_closed (D.top_nonneg x) (fun ε hε => ?_), by simp [roofline_add]⟩
  rw [add_assoc,← add_smul (s - D.roofline x c) ε (D.top x)]
  exact fold_early (h ε hε) hc (by linarith)

theorem late_closed (h : ∀ ε : ℝ, 0 < ε → v ∈ D.late x (s-ε)) : v ∈ D.late x s := by
  obtain ⟨c,hc,_⟩ := h 1 one_pos
  refine ⟨c + (-s - D.lo x c) • D.bot x,
    D.page_closed (D.bot_nonneg x) (fun ε hε => ?_), by simp⟩
  rw [add_assoc,← add_smul (-s - D.lo x c) ε (D.bot x)]
  exact fold_late (h ε hε) hc (by linarith)

theorem early_late (h : v ∈ D.early x s) (g : v ∈ D.late x s) : v = 0 := by
  obtain ⟨c,hc,hs⟩ := g
  have := fold_early h hc (t := s-D.roofline x c) (by simp)
  rw [D.page_gone x (by simp [span_eq,roofline_add]; linarith)] at this
  exact this

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Intrinsic pulse divisibility -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {G : Type*} [AddCommGroup G]
variable (D : Desk) (p : Needle)

/-- Unrestricted order flag within the pulses of nonnegative frequency in p.x. -/
def gap (s : ℝ) : AddSubgroup (Pulse D.B G) where
  carrier := {v | ∃ c, v ∈ (D.div p).pulse G c s ∧ D.lo p.x c = 0}
  zero_mem' := ⟨0,AddSubgroup.zero_mem _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨c,hv,hc⟩ ⟨d,hw,hd⟩
    have h := D.div_regular p
    exact ⟨c ⊔ d, AddSubgroup.add_mem _
      (h.pulse_mono le_sup_left le_rfl hv) (h.pulse_mono le_sup_right le_rfl hw),
      by simp [hc,hd]⟩
  neg_mem' := by
    rintro _ ⟨c,hv,hc⟩; exact ⟨c,AddSubgroup.neg_mem _ hv,hc⟩

theorem gap_anti : Antitone (D.gap (G := G) p) := by
  rintro _ _ h _ ⟨c,hv,hc⟩
  exact ⟨c,(D.div_regular p).pulse_mono le_rfl h hv,hc⟩

variable {D p} {v : Pulse D.B G} {c a : D.U} {s : ℝ}

theorem feed_div (hv : v ∈ (D.div p).pulse G c s) (hc : D.lo p.x c ≤ 0)
    (hs : 0 ≤ s) (ha : D.lo p.x a = 0) :
    Feed v (fun J => panel (D.div p) J a (shot a c J) (J.lo*s)) :=
  feed_shape (D.div_regular p) hv (trail_div hc hs ha)

theorem gap_late (hv : v ∈ D.gap p s) : v ∈ D.late p.x 0 := by
  obtain ⟨c,hv,hc⟩ := hv
  exact ⟨c,(D.div_regular p).pulse_le_budget _ _ _ hv,by simp [hc]⟩

/-- Realize the gap test on any current page, so long as the lower charge
is not reduced. -/
theorem fold_gap (h : v ∈ D.gap p s) (hv : v ∈ D.page c) (hc : 0 ≤ D.lo p.x c) :
    v ∈ (D.div p).pulse G c s := by
  obtain ⟨d,hd,hd'⟩ := h
  rcases le_total s 0 with hs|hs
  · rwa [(D.div_regular p).pulse_nonpos hs]
  obtain ⟨a,hp⟩ := D.exists_plate p.x
  refine ((feed_div hd hd'.le hs hp.lo).meet (feed_ray hv a)).into (D.div_scene p) a hs ?_
  intro J hj u hu
  refine panel_div_meet hj hp.lo (mul_nonneg J.lo_nonneg hs) hu.1 hu.2 ?_
  rw [hp.shot_lo,hp.shot_lo]
  exact mul_le_mul_of_nonneg_left (hd'.trans_le hc) J.lo_nonneg

theorem into_gap (h : v ∈ (D.div p).pulse G c s) (hc : D.lo p.x c ≤ 0) :
    v ∈ D.gap p s :=
  ⟨c + (-D.lo p.x c) • D.bot p.x, (D.div_regular p).pulse_mono
    (le_add_of_nonneg_right (smul_nonneg (neg_nonneg.mpr hc) (D.bot_nonneg _))) le_rfl h, by simp⟩

theorem gap_nonpos (hs : s ≤ 0) (h : v ∈ D.late p.x 0) : v ∈ D.gap p s := by
  obtain ⟨c,hc,hc'⟩ := h
  exact into_gap (by rwa [(D.div_regular p).pulse_nonpos hs]) (hc'.trans (neg_zero.le))

theorem early_gap (h : v ∈ D.early p.x s) (g : v ∈ D.gap p s) : v = 0 := by
  rcases le_total s 0 with hs|hs
  · exact early_late (D.early_mono _ hs h) (gap_late g)
  obtain ⟨d,hd,hd'⟩ := g
  let c := d + (s-D.roofline p.x d) • D.top p.x
  have hc : v ∈ D.page c :=
    fold_early h ((D.div_regular p).pulse_le_budget _ _ _ hd) (by simp)
  have hcl : D.lo p.x c = 0 := by simp [c,hd']
  have hw : D.span p.x c = s := by simp [c,span_eq,roofline_add,hd']
  obtain ⟨a,hp⟩ := D.exists_plate p.x
  refine (feed_div (fold_gap (p := p) ⟨d,hd,hd'⟩ hc hcl.ge) hcl.le hs hp.lo).vanish ?_
  exact fun J hj => (panel_div_gone hj hp (mul_nonneg J.lo_nonneg hs)
    (hp.shot_wid hw J).le).le

theorem gap_closed (h : ∀ ε : ℝ, 0 < ε → v ∈ D.gap p (s-ε)) : v ∈ D.gap p s := by
  obtain ⟨c,hc,hc'⟩ := h 1 one_pos
  have r := D.div_regular p
  refine ⟨c,r.pulse_closed (le_refl 0) zero_le_one (fun ε hε => ?_),hc'⟩
  simpa using fold_gap (h ε hε) (r.pulse_le_budget _ _ _ hc) hc'.ge

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Unary uniqueness on pulses -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {G : Type*} [AddCommGroup G] {D : Desk} {x : Q} {v : Pulse D.B G} {s : ℝ}

/-- Exhibit a page normalized to frequencies [l,w]. -/
theorem show_band {l w} (h : v ∈ D.early x w) (g : v ∈ D.late x l) :
    ∃ c, v ∈ D.page c ∧ D.roofline x c = w ∧ D.lo x c = -l := by
  obtain ⟨c,hc,_⟩ := id h
  let d := c + (w-D.roofline x c) • D.top x
  have hd : v ∈ D.page d := fold_early h hc (by simp)
  exact ⟨d + (-l-D.lo x d) • D.bot x, fold_late g hd (by simp),
    by simp [d,roofline_add], by simp⟩

theorem shot_jet {b : Intpt} {a c} (h : v ∈ D.gap (stamp x b) s) (hs : 0 ≤ s)
    (hc : v ∈ D.page c) (hc' : D.lo x c = 0) (hp : D.Plate x a) :
    Feed v (fun J => panel (D.jet x b) J a (shot a c J) (J.lo*s)) :=
  feed_div (fold_gap h hc hc'.ge) hc'.le hs hp.lo

theorem gap_origin (D : Desk) (x : Q) (hs : 0 ≤ s) :
    D.gap (G := G) (stamp x 0) s = D.late x s := by
  obtain ⟨a,hp⟩ := D.exists_plate x
  apply le_antisymm
  · rintro v ⟨c,hv,hc⟩
    rw [stamp_x] at hc
    refine ⟨c - s • D.bot x, (feed_div hv hc.le hs hp.lo).ray a ?_,by simp [hc]⟩
    intro J hj
    have he := panel_origin hj hp.lo (mul_nonneg J.lo_nonneg hs) (shot a c J)
    rw [shot_sub,smul_smul]
    exact he.le
  · rintro v ⟨c,hv,hc⟩
    apply into_gap (c := c + s • D.bot x) ?_ (by simp; linarith)
    apply (feed_ray hv a).into (D.div_scene _) a hs
    intro J hj
    rw [shot_fee]
    exact (by simpa using
      (panel_origin hj hp.lo (mul_nonneg J.lo_nonneg hs)
        (shot a c J + (J.lo*s) • D.bot x)).ge)

theorem joint_gap {w} (S : Finset Intpt) (r : Intpt → ℝ)
    (hr : ∀ b ∈ S, 0 ≤ r b) (hw : w ≤ ∑ b ∈ S, r b)
    (h : v ∈ D.early x w) (g : v ∈ D.late x 0)
    (hm : ∀ b ∈ S, v ∈ D.gap (stamp x b) (r b)) :
    v = 0 := by
  obtain ⟨c,hc,hw',hc'⟩ := show_band h g
  rw [neg_zero] at hc'
  obtain ⟨a,hp⟩ := D.exists_plate x
  refine ((feed_ray hc a).fin S (fun b hb => shot_jet (hm b hb) (hr b hb) hc hc' hp)).vanish ?_
  rintro J hj u ⟨hu,hum⟩
  have ht (b) (hb : b ∈ S) := mul_nonneg J.lo_nonneg (hr b hb)
  apply gone_joint hj hp hu S (fun b => J.lo * r b) ht
  · rw [← Finset.mul_sum,hp.shot_wid (w := w) (by rw [span_eq,hw',hc',add_zero])]
    exact mul_le_mul_of_nonneg_left hw J.lo_nonneg
  · intro b hb
    have := AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hum b) hb
    rw [jet,panel_div hj (p := stamp x b) hp.lo (ht b hb)] at this
    exact this.2

theorem band_gap {b : Intpt} (hb : b ≠ 0) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (h : v ∈ D.early x (l+t)) (g : v ∈ D.late x l)
    (hm : v ∈ D.gap (stamp x b) t) : v = 0 := by
  classical
  refine joint_gap {0,b} (fun e => if e = 0 then l else t) ?_
    (by simp [hb,hb.symm]) h (D.late_anti x hl g) ?_
  · intro _ _; split <;> assumption
  · simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,ite_true,ite_eq_right hb,
      D.gap_origin x hl]
    exact ⟨g,hm⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
