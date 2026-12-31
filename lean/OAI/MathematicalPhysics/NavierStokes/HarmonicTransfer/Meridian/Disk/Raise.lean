module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.Flow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.Escape
public import OAI.Analysis.AsymptoticField.StandardScale.Inverse


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian.Disk

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

/-! ### Problem data -/

structure Piece (f : Plane → Plane) (r : 𝓡) : Prop where
  av : AvReg f
  area : ∀ x, Limited x → jac f x = 1
  out : ∀ x, Limited x → r < rad x → f x = x

/-- Path from identity to right inverse. -/
def RightEnds (G : 𝓡 → Plane → Plane) (f : Plane → Plane) : Prop :=
  ∀ x, Limited x → G 0 x = x ∧ f (G 1 x) = x

/-- Family of maps, fixed below and beside the disk; for parameters
in `[0,1]` the displacement on the tail depends only on the first
coordinate, and at parameter `1` the tail is fixed. -/
structure Tail (G : 𝓡 → Plane → Plane) (T : 𝓡) : Prop where
  av : Av2 G
  height : Fat T
  pos : ∀ s, Limited s → ∀ x, Limited x → Fat (jac (G s) x)
  below : ∀ s, Limited s → ∀ x, Limited x → (1 < |x.1| ∨ x.2 < -1) → G s x = x
  crown : ∀ s ∈ Icc 0 1, ∀ x, Limited x → T ≤ x.2 →
    G s x - x = G s (x.1, T) - (x.1, T)
  end_top : ∀ x, Limited x → T ≤ x.2 → G 1 x = x

lemma strip_compact : ACompact (Icc (0 : 𝓡) 1 ×ˢ Icc (-1 : 𝓡) 1) :=
  (aCompact_Icc limited_zero limited_one).prod (aCompact_Icc limited_one.neg limited_one)

/-! ### Constancy outside a closed disk -/

lemma exterior {r : 𝓡} (hr : r < 2) {h : Plane → 𝓡}
    (hh : AvReg h)
    (hd : ∀ x, Limited x → r < rad x → ∀ v, fderiv 𝓡 h x v = 0)
    {x} (hx : Limited x) (he : r < rad x) : h x = h (2, 0) := by
  have ha : Limited (rad x) := by ptrop [hx]
  obtain ⟨t, ht, htx⟩ := polar x
  have hc : AvReg (fun s => rad x • circ s) := by disk_av
  calc h x
    _ = h (rad x • circ 0) := by
      conv_lhs => rw [← htx]
      refine endpoint (hh.comp hc) limited_zero (slim ht) ?_
      intro s hs
      rw [der_comp hh hc hs]
      exact hd _ (hc.limited hs) (by simpa [abs_of_nonneg (rad_nonneg x)]) _
    _ = h (rad x, 0) := by congr 1; ext <;> simp
    _ = _ := by
      refine endpoint_on (F := fun y => h (y, 0)) (by disk_av) fat_two.limited ha ?_
      intro y hy ly
      rw [der_horizontal (hh.reg (ly.prod limited_zero))]
      refine hd _ (ly.prod limited_zero) ?_ _
      exact ((lt_min hr he).trans_le hy.1).trans_le
        ((le_abs_self y).trans (abs_fst_le_rad (y, 0)))

lemma base_out {r : 𝓡} (hr : r < 2) (b : 𝓡) : r < rad (2, b) :=
  hr.trans_le ((le_abs_self _).trans (abs_fst_le_rad (2, b)))

/-! ### Integrating for an angle lift -/

section

private lemma turn_curve {n : 𝓡 → Plane} {f : 𝓡 → 𝓡}
    (hn : AvReg n) (hu : ∀ t, Limited t → rsq (n t) = 1)
    (hf : AvReg f)
    (hd : ∀ t, Limited t → deriv f t = wedge (n t) (deriv n t) / (2 * cpi))
    {t} (ht : Limited t) : deriv (fun s => rot (-f s) (n s)) t = 0 := by
  have hd₁ : deriv (fun s => rsq (n s)) t = 0 := by
    have h : (fun s => rsq (n s)) =ᶠ[𝓝 t] fun _ => 1 := (Asymptotic.Limited.loc ht).mono fun s => hu s
    rw [h.deriv_eq]; simp
  rw [der_comp (by disk_av) hn ht, fderiv_rsq, mul_eq_zero] at hd₁
  have h := dot_wedge_split (n t) (deriv n t)
  rw [hd₁.resolve_left (by norm_num), zero_smul, zero_add, hu t ht, one_smul] at h
  disk_cd [hf.reg ht, hn.reg ht]
  rw [← deriv_as_dirDerivWithin, ← deriv_as_dirDerivWithin,
    hd t ht, mul_neg, mul_div_cancel₀ _ (by ptrop)]
  conv_lhs => lhs; rw [← h, rot_smul, rot_perp]
  simp

attribute [local fun_prop] AvReg.ci

lemma lift_angle {N : Plane → Plane} (hn : AvReg N)
    (hu : ∀ x, Limited x → rsq (N x) = 1)
    (he : ∀ x, Limited x → 1 < rad x → N x = (0, 1)) :
    ∃ A : Plane → 𝓡, AvReg A ∧
      (∀ x, Limited x → rot (A x) (0, 1) = N x) ∧
      (∀ x, Limited x → 1 < rad x → A x = 0) := by
  let g (b a : 𝓡) := wedge (N (a, b)) (deriv (fun t => N (t, b)) a) / (2 * cpi)
  have hg : Av2 g := by unfold g; disk_av
  let A (x : Plane) := intervalIntegral 2 x.1 (g x.2)
  have ha : AvReg A := by unfold A; disk_av
  have base (b) : A (2, b) = 0 := by simp [A]
  have rotA : ∀ x, Limited x → rot (A x) (0, 1) = N x := by
    rintro ⟨a, b⟩ hx
    have lb : Limited b := hx.snd
    have h := endpoint (F := fun t => rot (-A (t, b)) (N (t, b)))
      (by disk_av) fat_two.limited hx.fst fun _ =>
        turn_curve (n := fun t => N (t, b)) (f := fun t => A (t, b))
          (by disk_av) (fun _ ht => hu _ (ht.prod lb)) (by disk_av)
          fun _ ht => der_intervalIntegral (hg.right lb) fat_two.limited ht
    rw [base, neg_zero, rot_zero,
      he _ (fat_two.limited.prod lb) (base_out (by norm_num) _)] at h
    rw [← h, ← rot_add, add_neg_cancel, rot_zero]

  refine ⟨A, ha, rotA, fun x hx hxe => (exterior (by norm_num) ha ?_ hx hxe).trans (base 0)⟩
  intro y hy hye v
  have c : (fun z => rot (A z) (0, 1)) =ᶠ[𝓝 y] fun _ => (0, 1) := by
    filter_upwards [Asymptotic.Limited.loc hy, loc_rad hye] with z hz hze
    exact (rotA z hz).trans (he z hz hze)
  have d : fderiv 𝓡 (fun z => rot (A z) (0, 1)) y v =
      (2 * cpi * fderiv 𝓡 A y v) • perp (0, 1) := by
    disk_cd [ha.reg hy]
    rw [dirDerivWithin_univ, rot_apply_zero, zero_add, rotA y hy, he y hy hye]
  rw [c.fderiv_eq] at d
  have h := congr_arg Prod.fst d.symm
  simpa [perp, show cpi ≠ 0 by ptrop] using h

end

/-! ### Homotopy of fields -/

structure Wind (X : 𝓡 → Plane → Plane) : Prop where
  av : Av2 X
  nonzero : ∀ s, Limited s → ∀ x, Limited x → Fat (rad (X s x))
  out : ∀ s, Limited s → ∀ x, Limited x → 1 < rad x → X s x = (0, 1)
  start : ∀ x, Limited x → X 0 x = (0, 1)

def Pulls (X : 𝓡 → Plane → Plane) (f : Plane → Plane) : Prop :=
  ∀ x, Limited x → fderiv 𝓡 f x (X 1 x) = (0, 1)

lemma rad_up : rad (0, 1) = 1 := by simp [rad, rsq]

private lemma turn {V : Plane → Plane}
    (hv : AvReg V) (hn : ∀ x, Limited x → Fat (rad (V x)))
    (he : ∀ x, Limited x → 1 < rad x → V x = (0, 1)) :
    ∃ X, Wind X ∧ ∀ x, Limited x → X 1 x = V x := by
  have ha := Asymptotic.AvReg.rad hv fun x hx => (hn x hx).unit
  obtain ⟨A, haA, hrot, hbase⟩ := lift_angle
    ((ha.inv (fun x hx => (hn x hx).unit)).smul hv)
    (fun x hx => by
      rw [rsq_smul, ← sq_rad, ← mul_pow, inv_mul_cancel₀ (hn x hx).ne, one_pow])
    (fun x hx ho => by rw [he x hx ho, rad_up, inv_one, one_smul])
  let R (s : 𝓡) (x : Plane) := (1 - cstep s) * 1 + cstep s * rad (V x)

  have hp : AvReg (fun p : 𝓡 × Plane => rad (V p.2)) := ha.comp AvReg.id.snd
  have hr : Av2 R := by unfold R; disk_av
  refine ⟨fun s x => R s x • rot (cstep s * A x) (0, 1), ⟨by disk_av, ?_, ?_, ?_⟩, ?_⟩
  · intro s _ x hx
    have h : Fat (R s x) := fat_one.mix (hn x hx) (step_range s)
    rwa [rad_smul, rad_rot, rad_up, mul_one, abs_of_pos h.pos]
  · intro s _ x hx ho
    simp [R, hbase x hx ho, he x hx ho, rad_up]
  · intro x hx; simp [R]
  · intro x hx; simp [R, hrot x hx, smul_inv_smul₀ (hn x hx).ne]

private lemma rad_preimage {f : Plane → Plane} (hf : AvReg f)
    {x v} (hx : Limited x) (hv : Limited v) (hp : fderiv 𝓡 f x v = (0, 1)) :
    Fat (rad v) := by
  have u : 1 ≼ₐ rad v := by
    rw [plane_apply] at hp
    ptrop [hp, rad_up,
      (hf hx).map.fderiv (limited_one.prod limited_zero),
      (hf hx).map.fderiv (limited_zero.prod limited_one)]
  exact ⟨by ptrop [u], by ptrop [hv], u⟩

lemma wind {f : Plane → Plane} {r} (hf : Piece f r) (hr : r ≤ 1) :
    ∃ X, Wind X ∧ Pulls X f := by
  let V x := jacAdj f x (0, 1)
  have hv : AvReg V := by
    have := hf.av
    unfold V jacAdj; disk_av
  have hp (x) (hx : Limited x) : fderiv 𝓡 f x (V x) = (0, 1) := by
    rw [push_jacAdj, hf.area x hx, one_smul]
  have ho (x) (hx : Limited x) (h : 1 < rad x) : V x = (0, 1) := by
    refine (jacAdj_congr ?_).trans (jacAdj_id _ _)
    filter_upwards [Asymptotic.Limited.loc hx, loc_rad (hr.trans_lt h)] using hf.out
  obtain ⟨X, hx, he⟩ := turn hv
    (fun x hx => rad_preimage hf.av hx (hv.limited hx) (hp x hx)) ho
  exact ⟨X, hx, fun x hx => by rw [he x hx, hp x hx]⟩

/-! ### Flow coordinates -/

structure Rising (X : Plane → Plane) (F : 𝓡 → Plane → Plane) : Prop where
  flow : Flows (fun _ => X) F
  nonzero : ∀ x, Limited x → Fat (rad (X x))
  out : ∀ x, Limited x → 1 < rad x → X x = (0, 1)

/-- The flow coordinate map: launch at height −2, and let height
play time in the flow. -/
def rise (F : 𝓡 → Plane → Plane) (x : Plane) := F (x.2 + 2) (x.1, -2)

namespace Rising

variable {X : Plane → Plane} {F : 𝓡 → Plane → Plane}
variable {x : Plane} {a b t : 𝓡}

lemma av (h : Rising X F) : AvReg (rise F) := by
  have := h.flow.av
  unfold rise; disk_av

lemma follow (h : Rising X F) (ha : Limited a) (hb : Limited b) (ht : Limited t) :
    rise F (a, b + t) = F t (rise F (a, b)) := by
  have h2 := fat_two.limited
  unfold rise
  rw [← h.flow.group ht (hb.add h2) (ha.prod h2.neg)]
  rw [show t + (b + 2) = b + t + 2 by ring]

lemma straight (h : Rising X F) (hx : Limited x) (ht : Limited t)
    (ho : ∀ s ∈ uIcc 0 t, 1 < rad (x + (0, s))) :
    F t x = x + (0, t) := by
  have hav : AvReg (fun s => x + (0, s)) := by disk_av

  refine traj_unique h.flow.field limited_zero ht (h.flow.av.left hx) hav
    (fun s _ hs => h.flow.dt s hs x hx) ?_ (by rw [h.flow.start _ hx]; ext <;> simp)
  intro s hs ls
  rw [h.out _ (hav.limited ls) (ho s hs)]
  disk_cd; simp

lemma straight_below (h : Rising X F) (hx : Limited x) (ht : Limited t)
    (ho : 1 < |x.1| ∨ x.2 < -1 ∧ x.2 + t < -1) : F t x = x + (0, t) := by
  refine h.straight hx ht fun s hs => ?_
  rcases ho with ho | ⟨ho, ho'⟩
  · refine lt_of_lt_of_le ?_ (abs_fst_le_rad _)
    simpa
  · refine lt_of_lt_of_le ?_ ((neg_le_abs _).trans (abs_snd_le_rad _))
    change 1 < -(x.2 + s)
    rcases le_max_iff.mp hs.2 with hl | hl <;> linarith

lemma below (h : Rising X F) (hx : Limited x)
    (ho : 1 < |x.1| ∨ x.2 < -1) : rise F x = x := by
  have h2 := fat_two.limited
  rw [rise, h.straight_below (hx.fst.prod h2.neg) (hx.snd.add h2)]
  · ext <;> simp
  · exact ho.imp id (fun h => by constructor <;> simp; linarith)

lemma above (h : Rising X F) (hx : Limited x) (ho : 1 < (rise F x).2)
    (hb : Limited b) (hle : x.2 ≤ b) :
    rise F (x.1, b) = rise F x + (0, b - x.2) := by
  have ht := hb.sub hx.snd

  conv_lhs => rw [show b = x.2 + (b - x.2) by ring]
  rw [h.follow hx.fst hx.snd ht]
  refine h.straight (h.av.limited hx) ht fun s hs => ?_
  rw [uIcc_of_le (sub_nonneg.mpr hle)] at hs
  exact ((ho.trans_le (le_add_of_nonneg_right hs.1)).trans_le
    ((le_abs_self _).trans (abs_snd_le_rad (rise F x + (0, s)))))

/-- If the point is below or off to the side, going back must have been straight. -/
lemma of_below (h : Rising X F) (hx : Limited x) (hle : -2 ≤ x.2)
    (ho : 1 < |(rise F x).1| ∨ (rise F x).2 < -1) : rise F x = x := by
  have he := h.straight_below (h.av.limited hx) (hx.snd.add fat_two.limited).neg
    (ho.imp id fun h => ⟨h, by linarith⟩)
  have h2 := fat_two.limited
  have eq : (x.1, -2) = rise F x + (0, -(x.2 + 2)) :=
    (h.flow.inverse.left _ (hx.snd.add h2) _ (hx.fst.prod h2.neg)).symm.trans he
  have := eq_sub_of_add_eq eq.symm
  rw [this]
  ext <;> simp

lemma pos (h : Rising X F) (hx : Limited x) : Fat (jac (rise F) x) := by
  let t := x.2 + 2
  let d : Plane := (0, t)
  have ht : Limited t := hx.snd.add fat_two.limited
  have hd : Limited d := limited_zero.prod ht
  have e : rise F =ᶠ[𝓝 x] fun y => F t (y - d) := by
    have hlo : (x - d).2 < -1 := by simp [d, t]
    filter_upwards [Asymptotic.Limited.loc hx,
      ((continuous_id.sub continuous_const).snd.continuousAt.eventually
      (gt_mem_nhds hlo))] with y hy hlo
    have hw := hy.sub hd
    conv_lhs => rw [show y = ((y - d).1, (y - d).2 + t) by ext <;> simp [d]]
    rw [h.follow hw.fst hw.snd ht, Prod.mk.eta, h.below hw (.inr hlo)]
  have hm : AvReg (fun y => y - d) := AvReg.id.sub (AvReg.const hd)
  have hj : jac (fun y => y - d) x = 1 := by
    have df (v) : fderiv 𝓡 (fun y => y - d) x v = v := by disk_cd; simp
    simp [jac, wedge, df]
  rw [jac_congr e, jac_comp_av (h.flow.av.right ht) hm hx, hj, mul_one]
  exact h.flow.fat_jac ht (hx.sub hd)

/-- If f pushes the field to vertical, the flow coordinates give a right inverse. -/
lemma pulls (h : Rising X F) {f} (hf : Piece f 1)
    (hp : ∀ y, Limited y → fderiv 𝓡 f y (X y) = (0, 1))
    (hx : Limited x) : f (rise F x) = x := by
  let z : Plane := (x.1, -2)
  have h2 := fat_two.limited
  have hz : Limited z := hx.fst.prod h2.neg

  have h0 : f z = z := hf.out _ hz (lt_of_lt_of_le (by norm_num [z]) (abs_snd_le_rad z))
  have ha := hf.av.comp (h.flow.av.left hz)
  have hb : AvReg (fun s => z + (0, s)) := by disk_av
  have e : f (F (x.2 + 2) z) - (z + (0, x.2 + 2)) = f (F 0 z) - (z + (0, 0)) := by
    refine endpoint (ha.sub hb) limited_zero (hx.snd.add h2) fun s hs => ?_
    disk_cd [ha.reg hs]
    rw [← deriv_as_dirDerivWithin, der_comp hf.av (h.flow.av.left hz) hs, h.flow.dt s hs z hz,
      hp _ (h.flow.av.lim hs hz), zero_add, sub_self]
  rw [h.flow.start _ hz, h0, show z + (0, 0) = z by ext <;> simp, sub_self,
      show z + (0, x.2 + 2) = x by ext <;> simp [z]] at e
  exact sub_eq_zero.mp e

end Rising

/-! ### Escape on standard parts -/

namespace Rising

variable {X : Plane → Plane} {F : 𝓡 → Plane → Plane}
variable {a : 𝓡}

attribute [local fun_prop] AvReg.ci

def chord (X : Plane → Plane) (F : 𝓡 → Plane → Plane) (t : 𝓡) (x : Plane) :=
  intervalIntegral 0 1 (fun s => X (F (s * t) x))

lemma av_chord (h : Rising X F) : Av2 (chord X F) := by
  have hx : AvReg X := h.flow.field.right limited_zero
  have hf := h.flow.av
  unfold chord; disk_av

lemma chord_mul (h : Rising X F) {t} (ht : Limited t) {x} (hx : Limited x) :
    F t x - x = t • chord X F t x := by
  have hv := h.flow.av.left hx
  have hw := (h.flow.field.right limited_zero).comp hv
  have hs : uIcc 0 t ⊆ {s | Limited s} := fun _ => limited_zero.uIcc ht
  have hm := hw.regOn.ni.mono hs
  have e := hm.intervalIntegral_eq_sub (hv.regOn.ni.mono hs) (fun s hs' => by
    have ls := hs (uIoo_subset_uIcc_self hs')
    rw [← h.flow.dt s ls x hx]
    exact (hv.reg ls).diff.hasDerivAt)
  rw [intervalIntegral_unit hm, h.flow.start x hx] at e
  simpa [chord] using e.symm

lemma chord_nonzero (h : Rising X F) (x : ℝ × ℝ) :
    avResidue (Function.uncurry (chord X F)) (0, x) ≠ 0 := by
  let y := sfixed Plane x
  have hy : Limited y := limited_sfixed x
  have he := h.av_chord.residue_eq (limited_zero.prod hy)
  have e : chord X F 0 y = X y := by simp [chord, h.flow.start _ hy, intervalIntegral_const]
  rw [residue_prod limited_zero hy, residue_zero, residue_sfixed, Function.uncurry, e] at he
  rw [← he]
  have hr := h.nonzero y hy
  have hl := (h.flow.field.right limited_zero).limited hy
  have hu : 1 ≼ₐ cmag (X y) := by ptrop [hr.unit]
  rw [unit_iff_residue (limited_cmag.mpr hl), residue_cmag hl] at hu
  simpa using hu

def ray (F : 𝓡 → Plane → Plane) (a : 𝓡) (b : 𝓡) := rise F (a, b)

lemma av_ray (h : Rising X F) (ha : Limited a) : AvReg (ray F a) :=
  h.av.comp ((AvReg.const ha).prod AvReg.id)

lemma ray_inj (h : Rising X F) (ha : Limited a) :
    Function.Injective (avResidue (ray F a)) := by
  intro b c he
  let t := -2 - max b c
  have ht := limited_fixed t
  have low d (hd : d + t ≤ -2) :
      avResidue (F (fixed t)) (avResidue (ray F a) d) = (residue a, d + t) := by
    have ld := limited_fixed d
    have hr := h.av_ray ha

    have eh : residue (ray F a (fixed d)) = avResidue (ray F a) d := by
      simpa using hr.residue_eq ld
    rw [← eh, ← (h.flow.av.right ht).residue_eq (hr.limited ld), ray, ← h.follow ha ld ht]
    have l : fixed d + fixed t < -1 := by
      have e := fixed_lt.mpr (show d + t < -1 by linarith)
      simpa [fixed_add, fixed_neg] using e
    rw [h.below (ha.prod (ld.add ht)) (.inr l), residue_prod ha (ld.add ht), residue_add ld ht]
    simp
  have hb := low b (by unfold t; linarith [le_max_left b c])
  rw [he, low c (by unfold t; linarith [le_max_right b c])] at hb
  simpa using hb.symm

lemma ray_chord (h : Rising X F) (ha : Limited a) (b c : ℝ) :
    avResidue (ray F a) c - avResidue (ray F a) b =
      (c - b) • avResidue (Function.uncurry (chord X F)) (c - b, avResidue (ray F a) b) := by
  have hr := h.av_ray ha
  have hb := limited_fixed b
  have hc := limited_fixed c
  have ht := hc.sub hb
  have hy := hr.limited hb
  have e : ray F a (fixed c) - ray F a (fixed b) =
      (fixed c - fixed b) •
        Function.uncurry (chord X F) (fixed c - fixed b, ray F a (fixed b)) := by
    conv_lhs => rw [show fixed c = fixed b + (fixed c - fixed b) by ring,
      ray, h.follow ha hb ht]
    exact h.chord_mul ht hy
  have H := congr_arg residue e
  rw [residue_sub (hr.limited hc) hy, residue_smul ht (h.av_chord.limited (ht.prod hy)),
    h.av_chord.residue_eq (ht.prod hy), residue_prod ht hy, residue_sub hc hb,
    hr.residue_eq hc, hr.residue_eq hb] at H
  simpa using H

lemma high (h : Rising X F) (ha : Limited a) (ha' : |a| ≤ 1) :
    ∃ b : ℝ, 2 < (rise F (a, fixed b)).2 := by
  have hr := h.av_ray ha
  obtain ⟨b, hb, he⟩ := Escape.plane hr.continuous_avResidue (h.ray_inj ha)
    h.av_chord.continuous_avResidue h.chord_nonzero (h.ray_chord ha) (isCompact_closedBall 0 2)
  refine ⟨b, ?_⟩
  let y := rise F (a, fixed b)
  have ly := hr.limited (limited_fixed b)
  have hm : 2 < cmag y := by
    apply lt_of_residue_lt fat_two.limited (limited_cmag.mpr ly)
    rw [show (2 : 𝓡) = fixed 2 by rw [fixed_ofNat], residue_fixed, residue_cmag ly]
    change 2 < ‖residue (ray F a (fixed b))‖
    rw [hr.residue_eq (limited_fixed b), residue_fixed]
    simpa [Metric.mem_closedBall] using he
  have hb' : 0 ≤ fixed b := by simpa using fixed_le.mpr hb
  have hl : ¬(1 < |y.1| ∨ y.2 < -1) := by
    intro ho
    have e : y = (a, fixed b) := h.of_below (ha.prod (limited_fixed b))
      (by dsimp; linarith) ho
    rw [e] at ho
    rcases ho with hl | hl <;> dsimp at hl <;> linarith
  push Not at hl
  change 2 < y.2
  rw [cmag_prod, cmag_real, cmag_real, lt_max_iff] at hm
  rcases hm with l | l
  · linarith [hl.left]
  · rcases lt_abs.mp l with l | l <;> linarith [hl.right]

end Rising

/-! ### Uniform escape height -/

private theorem uniform {X : 𝓡 → Plane → Plane}
    {F : 𝓡 → 𝓡 → Plane → Plane}
    (ha : Av2 (fun s => rise (F s)))
    (hr : ∀ s, Limited s → Rising (X s) (F s)) :
    ∃ T, Fat T ∧ ∀ s ∈ Icc 0 1, ∀ a, Limited a → 1 < (rise (F s) (a, T)).2 := by
  have h : ∀ᶠ t : ℝ in atTop, ∀ p ∈ Icc 0 1 ×ˢ Icc (-1) 1, 1 < (rise (F p.1) (p.2, fixed t)).2 := by
    apply strip_compact.uniform
    intro p hp
    have lp := strip_compact.limited hp
    obtain ⟨b, hb⟩ := (hr _ lp.fst).high lp.snd (abs_le.mpr hp.2)
    have lb := limited_fixed b
    have hw : AvReg (fun q : Plane => (rise (F q.1) (q.2, fixed b)).2 - 1) :=
      ((ha.comp (AvReg.id.fst.prod (AvReg.id.snd.prod (AvReg.const lb)))).snd).sub
        (AvReg.const limited_one)
    have hf := fat_one.mono (hw.limited lp) (by linarith)
    filter_upwards [prod_mem_prod (eventually_ge_atTop b)
      (lp.eventually.and ((hw lp).tendsto.eventually hf.eventually))]
    rintro ⟨t, s, a⟩ ⟨(ht : b ≤ t), lsa, h⟩
    have hi : 1 < (rise (F s) (a, fixed b)).2 := sub_pos.mp h.pos

    have le := fixed_le.mpr ht
    change 1 < (rise (F s) (a, fixed t)).2
    rw [(hr _ lsa.fst).above (lsa.snd.prod lb) hi (limited_fixed _) le]
    exact hi.trans_le (le_add_of_nonneg_right (sub_nonneg.mpr le))
  obtain ⟨t, ht, h⟩ := ((eventually_gt_atTop 1).and h).exists
  refine ⟨_, fat_fixed (zero_lt_one.trans ht), fun s hs a la => ?_⟩
  rcases le_or_gt |a| 1 with hl | hl
  · exact h (s, a) ⟨hs, abs_le.mp hl⟩
  · rw [(hr s (slim hs)).below (la.prod (limited_fixed _)) (.inl hl)]
    simpa using fixed_lt.mpr ht

theorem raise_path {f} (hf : Piece f 1) :
    ∃ G T, Tail G T ∧ RightEnds G f := by
  obtain ⟨X, hx, hp⟩ := wind hf le_rfl
  obtain ⟨F, hF, h⟩ := flow (X := fun s _ => X s)
    (hx.av.comp (AvReg.id.fst.prod AvReg.id.snd.snd)) limited_one
    (limited_zero.prod limited_one) (fun s hs _ _ => hx.out s hs)
  have hr s (hs : Limited s) : Rising (X s) (F s) :=
    ⟨(h s hs).1, hx.nonzero s hs, hx.out s hs⟩
  let G s := rise (F s)
  have hg : Av2 G := by
    exact hF.comp (AvReg.id.fst.prod ((AvReg.id.snd.snd.add (AvReg.const fat_two.limited)).prod
      (AvReg.id.snd.fst.prod (AvReg.const fat_two.limited.neg))))
  obtain ⟨T, hT, hT'⟩ := uniform hg hr
  have he : RightEnds G f := by
    have hi : Piece (fun x => x) 1 :=
      ⟨AvReg.id, fun x _ => jac_id x, by simp⟩
    intro x hxx
    exact ⟨(hr _ limited_zero).pulls hi (fun y hy => by simpa using hx.start y hy) hxx,
      (hr _ limited_one).pulls hf hp hxx⟩
  have hi s (hs : s ∈ Icc 0 1) x (lx : Limited x) (hle : T ≤ x.2) :
      G s x = G s (x.1, T) + (0, x.2 - T) :=
    (hr s (slim hs)).above (lx.fst.prod hT.limited) (hT' s hs _ lx.fst) lx.snd hle

  refine ⟨G, T, ⟨hg, hT, fun s hs _ => (hr s hs).pos, fun s hs _ => (hr s hs).below, ?_, ?_⟩, he⟩
  · intro s hs x lx hle
    rw [hi s hs x lx hle]
    ext <;> simp
    ring
  · intro x lx hle
    have h1 : (1 : 𝓡) ∈ Icc 0 1 := by simp
    have hy : 1 < (G 1 x).2 := by
      rw [hi 1 h1 x lx hle]
      exact (hT' 1 h1 _ lx.fst).trans_le (le_add_of_nonneg_right (sub_nonneg.mpr hle))
    exact (hf.out _ (hg.lim limited_one lx)
      ((hy.trans_le (le_abs_self _)).trans_le (abs_snd_le_rad _))).symm.trans (he x lx).2

end HarmonicTransfer.Meridian.Disk

end

end OAI.MathematicalPhysics.NavierStokes
