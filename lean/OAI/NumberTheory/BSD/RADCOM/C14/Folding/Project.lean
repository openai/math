module
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.HN
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Folding

open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] [BackLocal]
  {v : W.Place} {b h : ℝ} {A B : W.C.Ob} {U V : W.C.Back.Cut}
  {X : W.G.Back.Cut}

def project [W.Metric] (v : W.Place) (b h : ℝ) (A : W.C.Ob) (U : W.C.Back.Cut) :=
  (hn W (v.toward h A U)).shift (b+h)

structure Target (v : W.Place) (h : ℝ) (A : W.C.Ob) (U : W.C.Back.Cut) : Prop where
  n : v.Normal
  pos : 0 ≤ h
  reg : W.Register A
  le : U ≤ (v.bred h A).full

attribute [wt_fwd] Target.pos Target.reg Target.le

namespace Target
variable (u : Target v h A U)
include u

theorem regular : W.Regular (v.toward h A U) X ↔ W.Regular A X :=
  v.regular_toward u.pos u.reg.bundle u.le _

theorem cost (x : W.Regular A X) :
    W.cost (v.toward h A U) X =
      W.cost A X + (h * len X - W.bmass (v.bar h A X ⊓ U)) := by
  rw [v.cost_toward u.pos x u.le, Charge.gap, u.n.bmass_bar u.pos x.toBHost]

theorem H : W.H (v.toward h A U) = W.H A :=
  v.H_toward u.pos u.reg.bundle u.le

theorem r : W.r (v.toward h A U) = W.r A :=
  v.r_toward u.pos u.reg.bundle u.le

theorem bundle : W.Bundle (v.toward h A U) :=
  v.bundle_toward u.pos u.reg.bundle u.le

variable [BackAPI]

theorem d : W.d (v.toward h A U) = h * W.r A - W.bmass U := by
  rw [← u.bundle.cost_full, u.H, u.cost u.reg.bundle.regular_full,
    u.reg.bundle.cost_full, u.reg.neutral.eq, len_full, rk_H, zero_add,
    v.bar_full u.pos u.reg.bundle, inf_of_le_right u.le]

theorem capped : Capped W (v.toward h A U) (-h) 0 := by
  have st := v.strict_bred u.pos A
  constructor
  · rw [neg_neg]
    refine ⟨u.bundle.regular_full, ?_⟩
    intro Y y _
    have y' := u.regular.mp y
    rw [u.bundle.cost_full, u.d, u.cost y', len_full, rk_H, u.r]
    have m : W.bmass (v.bar h A Y ⊓ U) ≤ W.bmass U :=
      st.mono_le u.le inf_le_right
    linarith only [m, y'.cost_nonneg u.reg.neutral]
  · intro Y y
    have y' := u.regular.mp y
    rw [neg_zero, zero_mul, v.cost_toward u.pos y' u.le]
    exact add_nonneg (y'.cost_nonneg u.reg.neutral) (st.gap_nonneg (by wt) _)

variable [W.Metric]

omit [BackAPI] in
theorem host : (project v b h A U).host = W.H A := u.H

theorem cap : (project v b h A U).InCap b (b+h) := by
  simpa only [project, show -h + (b+h) = b by ring, zero_add] using u.capped.inCap_hn.shift (b+h)

theorem mean :
    W.r A * (project v b h A U).mean = W.r A * b + W.bmass U := by
  have p : 0 < (W.H (v.toward h A U)).rk := by rw [rk_H, u.r]; exact u.reg.pos
  rw [project, NFlag.mean_shift (host_hn ..) p, ← u.r, mul_add,
    u.capped.mean_hn, u.d, u.r]
  ring

theorem cut (s : ℝ) :
    (project v b h A U).cut s = core W (v.toward h A U) (b+h-s) := by
  rw [project, NFlag.cut_shift, u.capped.cut_hn, neg_sub]

theorem aff (s : ℝ) :
    W.Affordable (v.toward h A U) (b+h-s) ((project v b h A U).cut s) := by
  rw [u.cut]
  exact affordable_core u.bundle _

theorem affordable (s : ℝ) :
    W.Affordable A (b+h-s) ((project v b h A U).cut s) := by
  let X := (project v b h A U).cut s
  have hx := u.aff (b:=b) s
  have x : W.Regular A X := u.regular.mp hx.toRegular
  refine ⟨x, ?_⟩
  intro Y y le
  have i : W.bmass.gap (v.bar h A Y) U ≤ W.bmass.gap (v.bar h A X) U :=
    (v.strict_bred u.pos A).gap_mono_left (by wt)
      (u.n.toExtended.bar_mono u.pos x.toBHost le) U
  refine le_trans ?_ (hx.diff (u.regular.mpr y) le)
  change W.cost A X - _ ≤ W.cost _ X - _
  rw [v.cost_toward u.pos x u.le, v.cost_toward u.pos y u.le]
  linarith only [i]

/-- Basic and tensor transfer. -/
theorem transfer (q : Target v h B V)
    {f : W.C.Back.Arr} (hf : f :ₒ A.back ⟶ B.back)
    (m : (v.bredArr h f).map U ≤ V) (s : ℝ) :
    (W.Harr f).map ((project v b h A U).cut s) ≤ (project v b h B V).cut s := by
  obtain ⟨g,hg,e⟩ := v.exists_toward_arr u.pos u.reg.bundle u.le q.reg.bundle q.le hf m
  rw [← e, q.cut]
  exact le_core (affordable_map (u.aff s) q.bundle hg)

section
variable [W.TensorCompat] {T : W.C.Ob} {t : ℝ}

theorem transfer_right (q : Target v h B V)
    (p : W.Affordable T t (W.H T).full) {f : W.C.Back.Arr}
    (hf : f :ₒ (A * T).back ⟶ B.back)
    (m : (v.bredArr h f).map (U ⊛ (v.bred h T).full) ≤ V) (s : ℝ) :
    (W.Harr f).map ((project v b h A U).cut s * (W.H T).full) ≤
      (project v b h B V).cut (s-t) := by
  have pt := p.bundle
  obtain ⟨g,hg,e⟩ := v.exists_toward_arr u.pos (by wt) (by wt) q.reg.bundle q.le hf m
  rw [v.toward_mul_right u.pos u.reg.bundle u.le pt] at hg
  rw [← e, q.cut, show b+h-(s-t) = (b+h-s) + t by ring]
  exact le_core (affordable_map (affordable_mul (u.aff s) p) q.bundle hg)

theorem transfer_left (q : Target v h B V)
    (p : W.Affordable T t (W.H T).full) {f : W.C.Back.Arr}
    (hf : f :ₒ (T * A).back ⟶ B.back)
    (m : (v.bredArr h f).map ((v.bred h T).full ⊛ U) ≤ V) (s : ℝ) :
    (W.Harr f).map ((W.H T).full * (project v b h A U).cut s) ≤
      (project v b h B V).cut (s-t) := by
  have pt := p.bundle
  obtain ⟨g,hg,e⟩ := v.exists_toward_arr u.pos (by wt) (by wt) q.reg.bundle q.le hf m
  rw [v.toward_mul_left u.pos pt u.reg.bundle u.le] at hg
  rw [← e, q.cut, show b+h-(s-t) = t + (b+h-s) by ring]
  exact le_core (affordable_map (affordable_mul p (u.aff s)) q.bundle hg)

end

/-! ### Window invariance -/

variable {k c : ℝ}

private theorem le_of_cost (q : Target v k A V)
    (e : ∀ ⦃X⦄, W.Regular A X →
      W.cost (v.toward h A U) X - (b+h)*len X =
      W.cost (v.toward k A V) X - (c+k)*len X) :
    project v b h A U ≤ project v c k A V := by
  rw [NFlag.le_iff_cut (by rw [u.host, q.host])]
  intro s
  have hx := u.aff (b:=b) s
  have x := u.regular.mp hx.toRegular
  rw [q.cut]
  refine le_core ⟨q.regular.mpr x, ?_⟩
  intro Y y le
  have y' := q.regular.mp y
  linarith only [hx.diff (u.regular.mpr y') le, e x, e y']

theorem eq_of_cost (q : Target v k A V)
    (e : ∀ ⦃X⦄, W.Regular A X →
      W.cost (v.toward h A U) X - (b+h)*len X =
      W.cost (v.toward k A V) X - (c+k)*len X) :
    project v b h A U = project v c k A V :=
  (u.le_of_cost q e).antisymm (q.le_of_cost u (fun _ x => (e x).symm))

theorem expand_right (l : h ≤ k) :
    project v b h A U = project v b k A ((v.paste h k A).map U) := by
  have q : Target v k A ((v.paste h k A).map U) :=
    ⟨u.n, u.pos.trans l, u.reg, by wt⟩
  apply u.eq_of_cost q
  intro X x
  rw [u.cost x, q.cost x]
  have e := W.bmass.gap_map (v.paste h k A) (U := U) (by wt) (v.bar k A X)
  rw [← Place.frontPart, u.n.toExtended.frontPart_bar u.pos l x.toBHost, Charge.gap,
    W.bmass.map_mono_arr (by wt) (by wt), Charge.gap, sub_right_inj,
    inf_comm U, inf_comm _ (v.bar k A X)] at e
  rw [e]
  ring

end Target

variable {s : ℝ}

theorem paste_le_tailPre (hs : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A)
    (m : V ≤ (v.bred (h-s) A).full) :
    (v.paste s h A).im ≤ v.tailPre s h A V := by
  have i := v.tailPre_tailPart hs l a (v.tailPre_le hs l A V)
  rw [v.tailPart_tailPre hs l a m] at i
  exact le_sup_left.trans_eq i.symm

theorem bmass_tailPre (n : v.Normal) (hs : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A)
    (m : V ≤ (v.bred (h-s) A).full) :
    W.bmass (v.tailPre s h A V) = s * W.r A + W.bmass V := by
  have g : v.frontPart s h A (v.tailPre s h A V) = (v.bred s A).full := by
    refine (v.frontPart_le hs l A _).antisymm ?_
    rw [Place.frontPart, ← map_le_iff_le_comap (by wt)]
    exact (map_le_im ..).trans (paste_le_tailPre hs l a m)
  rw [← v.bmass_split hs l a (v.tailPre_le hs l A V), g, n.bmass_bred hs a,
    v.tailPart_tailPre hs l a m]

theorem gap_tailPre (n : v.Normal) (hs : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A)
    (u : U ≤ (v.bred h A).full) (m : V ≤ (v.bred (h-s) A).full) :
    W.bmass.gap U (v.tailPre s h A V) = W.bmass.gap (v.tailPart s h A U) V := by
  have w : v.tailPart s h A U ⊔ V ≤ (v.bred (h-s) A).full := by wt
  have e : U ⊔ v.tailPre s h A V = v.tailPre s h A (v.tailPart s h A U ⊔ V) := by
    refine le_antisymm (sup_le ((v.tailPart_le_iff hs l u w).mp le_sup_left)
      (v.tailPre_mono _ _ _ le_sup_right)) ?_
    have i := v.tailPre_tailPart hs l a (sup_le u (v.tailPre_le hs l A V))
    rw [sup_of_le_right ((paste_le_tailPre hs l a m).trans le_sup_right)] at i
    refine le_trans (v.tailPre_mono _ _ _ (sup_le
      (v.tailPart_mono _ _ _ le_sup_left) ?_)) i.le
    exact (v.tailPart_tailPre hs l a m).ge.trans (v.tailPart_mono _ _ _ le_sup_right)
  rw [Charge.gap_eq_sup, Charge.gap_eq_sup, e,
    bmass_tailPre n hs l a w, bmass_tailPre n hs l a m, add_sub_add_left_eq_sub]

theorem Target.expand_left [BackAPI] [W.Metric] (u : Target v (h-s) A U)
    (hs : 0 ≤ s) (l : s ≤ h) :
    project v (b+s) (h-s) A U = project v b h A (v.tailPre s h A U) := by
  have q : Target v h A (v.tailPre s h A U) :=
    ⟨u.n, hs.trans l, u.reg, by wt⟩
  apply u.eq_of_cost q
  intro X x
  rw [v.cost_toward u.pos x u.le, v.cost_toward q.pos x q.le,
    gap_tailPre u.n hs l u.reg.bundle (by wt) u.le,
    u.n.toExtended.tailPart_bar hs l x.toBHost,
    show b+s+(h-s) = b+h by ring]

omit [W.Strict] [BackLocal] in
theorem project_shift [W.Metric] :
    project v (b+s) h A U = (project v b h A U).shift s := by
  rw [project, project, NFlag.shift_shift, add_right_comm]

end OAI.NumberTheory.BSD.RADCOM.Coh.Folding
