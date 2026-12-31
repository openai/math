module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftMist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftAPI

/-!
# Splitting inputs to the soft solver

To estimate the solver on a soft source one can by additivity
assume a single sheet and short-scale decomposition; likewise
for variation (with the appropriate condition on the source).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

open scoped FilterAll Ultra.Grow

open Filter Topology

variable [Setup]

namespace Cut

def bump : ContDiffBump (0 : V 2) := ⟨1,2, by norm_num, by norm_num⟩

section
variable [UIdx] {α : ℝ}

def mark (α : ℝ) (z : V 4) := bump ((w^α)⁻¹ • transverse z)

lemma cd : ContDiff ℝ ∞ (mark α) :=
  bump.contDiff.comp ((contDiff_const (c := (w^α)⁻¹)).smul transverseL.contDiff)

lemma per : RayPer (mark α) := by
  intro z k
  rw [mark, transverse_add, transverse_deck, add_zero]
  rfl

lemma on {z : V 4} (h : z ∈ disc (w^α)) : mark α z = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (wppos α)).le]
  simpa [bump] using (inv_mul_lt_iff₀ (wppos α)).mpr
    (show ‖transverse z‖ < w^α * 1 by rwa [mul_one]) |>.le

lemma off {z : V 4} (h : z ∉ disc (2*w^α)) : mark α z = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (wppos α)).le]
  exact (le_inv_mul_iff₀ (wppos α)).mpr (by rw [mul_comm]; exact not_lt.mp h)

def cover [Load] (α : ℝ) (s : Bool) := viaRay s (mark α)

lemma cover_off [Load] {s : Bool} {x : V 4} (h : x ∉ tube s (2*w^α)) :
    cover α s x = 0 := viaRay_supp (fun _ _ => off) h

end

variable {α : ℝ}

lemma tilt (ha : Short α) (z : Hy (V 4)) :
    TiltAt loss 1 (cost q z) (mark α) z := by
  by_cases h : Ev (z ∈ disc (3*w^α))
  · have hg : girth z ≲[loss] w^α :=
      .add (by simpa using wp_bound ha.one.le)
        (.trans (.of_le (.of_forall (norm_nonneg _)) (h.mono fun hi => le_of_lt hi))
          (by vgrow []))
    let y : HF (V 2) := fun z => (w^α)⁻¹ • transverse z
    refine TiltAt.post_centered (f := y) ?_ (AllJetAt.of_compact
      (isCompact_closedBall (0 : V 2) 3) (fun _ _ => bump.contDiff.contDiffAt) ?_)
    · simp only [y, ← smul_sub]
      refine (tilt_transverse_delta.const_smul (.refl _)).mono ?_
      vgrow [hg, girth_posEv z, inv_girth_rate (p := q) (z := z)]
    · filter_upwards [h] with i h
      rw [Metric.mem_closedBall, dist_zero_right, show y z = _ from rfl,
        norm_smul, Real.norm_of_nonneg (inv_pos.mpr (wppos α)).le]
      exact (inv_mul_le_iff₀ (wppos α)).mpr (by rw [mul_comm]; exact le_of_lt h)
  · refine (TiltAt.zero cost_nz).congr ?_
    filter_upwards [ev_not.mpr h] with i h
    have ht := lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (show (2:ℝ) < 3 by norm_num) (wppos α)) (not_lt.mp h)
    filter_upwards [(isOpen_lt continuous_const transverseL.continuous.norm).mem_nhds ht]
      with y hy using off (not_lt.mpr (le_of_lt hy))

variable [Ready] [Pick]

lemma profile (ha : Short α) (s : Bool) : Rod q s 0 0 (cover α s) := by
  have hr : Ev (2*w^α ≤ r/2) :=
    filter_all _ => by linarith [¡(wp_lt ha.pos (show 0 < r/4 by linarith [Setup.r_pos]))]
  refine Rod.ofTilt ?_ ?_ fun z hz => ?_
  · exact filter_all _ => (¡loaded).via_fine s ((¡hr).trans_lt (half_lt_self Setup.r_pos))
      per (fun _ _ => off) (fun _ _ => cd.contDiffAt)
  · exact filter_all _ => fun _ h => cover_off (fun h' => h
      (subset_closure (tube_mono ¡hr h')))
  · simp only [Real.rpow_zero,pow_zero,one_mul]
    exact (tilt ha z).congr (filter_all _ =>
      ((disc_open _).eventually_mem (¡hz).2).mono fun _ hy => (¡loaded).via_chart s per hy)

lemma one_germ (ha : Short α) {s : Bool} {x : Hy (V 4)}
    (hx : Ev (x ∈ tube s (w^α))) :
    Ev (cover α s =ᶠ[𝓝 x] (fun _ => 1)) := by
  filter_upwards [loaded,hx,wp_lt ha.pos Setup.r_pos] with i L hx hr
  filter_upwards [(L.open_tube s hr.le).eventually_mem hx] with y hy
  obtain ⟨z,hz,h⟩ := hy
  have hp : OnRay s y z := ⟨disc_mono hr.le hz,h⟩
  rw [cover, hp.via_eq L per, on hz]

end Cut

variable [Ready] [Pick] {e s : Bool} {α v : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : HF E} {j : ℕ}

/-- Late vanishing if enabled -/
def Tail (e : Bool) (f : HF E) :=
  e = true → Ev (∀ x ∈ slab, crossing + w^q ≤ x 0 → f x = 0)

lemma cut (ha : Short α) (hv : 2 ≤ v) (hj : j ≤ 2) (hf : Rod q s j v f)
    (hq : Ev (Quiet f)) (ht : Tail e f) :
    Puff α e s j v (fun x => Cut.cover α s x • f x) ∧
      Spot slab α 1.975 (f - (fun x => Cut.cover α s x • f x)) := by
  have p := Cut.profile ha s
  have b := p.bi biSMul hf
  simp only [zero_add] at b
  refine ⟨⟨b,filter_all _ => (¡hq).post biSMul ¡p.fine, ⟨2,by norm_num,.of_forall ?_⟩,?_⟩, ?_⟩
  · intro _ x _ hx
    by_contra hn
    exact hx (by rw [Cut.cover_off hn, zero_smul])
  · intro h
    refine ⟨1,one_pos,?_⟩
    filter_upwards [ht h] with _ ht x hx hn
    rw [one_mul]
    by_contra! h
    exact hn (by rw [ht x hx h.le, smul_zero])
  · have fee : 1.975 ≤ v-α*j := by
      have h := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ 2 by exact_mod_cast hj) ha.pos.le
      have g := ha.hi
      unfold q at g
      linarith only [h,g,hv]
    have h := hf.sub b
    refine Spot.ofTilt h.fine fun x hx => ?_
    by_cases hc : Ev (x ∈ tube s (w^α))
    · refine (TiltAt.zero (rate_nz _)).congr ?_
      filter_upwards [Cut.one_germ ha hc] with _ he
      filter_upwards [he] with y hy
      rw [Pi.sub_apply, hy, one_smul, sub_self]
    · exact ((h.spot_outer (by norm_num [q₀,q]) ha.lo.le).mono fee).tilt
        (filter_all _ => ⟨¡hx,¡(ev_not.mpr hc)⟩)

/-- Turn on over a time ≪ the initial buffer. Optionally also
taper off by `crossing + w^q`. -/
def fade [UIdx] (e : Bool) : Fld ℝ :=
  if e then ramp rest (w^q) - ramp crossing (w^q) else ramp rest (w^q)

def veil [UIdx] (e : Bool) (f : Fld E) (x : V 4) := fade e x • f x

section
omit [Ready] [Pick]

lemma fade_spot : Spot slab q 0 (fade e) := by
  have h : Size (-q) (w^q)⁻¹ := by simpa only [inv_wp] using Size.wp (-q)
  cases e
  · exact spot_ramp rest h
  · exact (spot_ramp rest h).sub (spot_ramp crossing h)

lemma fade_quiet : Ev (Quiet (fade e)) := by
  filter_upwards [(fade_spot (e := e)).fine] with _ hf
  refine ⟨hf, fun x hx => ?_⟩
  have hr : rest ≤ crossing := by unfold rest; linarith [τpos]
  rw [fade]
  split
  · rw [Pi.sub_apply,ramp_zero (wppos q) hx.2,ramp_zero (wppos q) (hx.2.trans hr), sub_zero]
  · exact ramp_zero (wppos q) hx.2

lemma veil_quiet (hf : Ev (Fine f)) : Ev (Quiet (veil e f)) :=
  filter_all _ => ⟨(¡(fade_spot (e := e)).fine).bi (L := fun (r : ℝ) (x : E) => r • x) biSMul ¡hf,
    fun x hx => by rw [veil,(¡(fade_quiet (e := e))).still x hx, zero_smul]⟩

omit [FiniteDimensional ℝ E] in
lemma veil_tail : Tail e (veil e f) := by
  rintro rfl
  refine .of_forall ?_
  intro _ x _ hx
  have hr : rest ≤ crossing := by unfold rest; linarith [τpos]
  have h' := (add_le_add hr le_rfl).trans hx
  change veil true f x = 0
  rw [veil,fade,ite_eq_left rfl,Pi.sub_apply,ramp_one (wppos q) h',ramp_one (wppos q) hx,
    sub_self,zero_smul]

end

lemma veil_rod (h : Rod q s j v f) : Rod q s j v (veil e f) :=
  (h.bi_spot (L := fun x (r : ℝ) => r • x)
    (reverse_bi (L := fun (r : ℝ) (x : E) => r • x) biSMul)
    (fade_spot (e := e)) (by norm_num [q₀,q])).mono (by simp)

lemma veil_mist (ha : Short α) (hv : 2 ≤ v) (hj : j ≤ 2) (h : Rod q s j v f) :
    Mist α e s j v (veil e f) := by
  obtain ⟨p,d⟩ := cut ha hv hj (veil_rod (e := e) h) (veil_quiet h.fine) veil_tail
  exact ⟨veil_quiet h.fine,_,p,d⟩

lemma veil_split (ha : Short α) (hv : 2 ≤ v) (hj : j ≤ 2)
    (h : Fog q j v 1.98 f) (e : Bool) :
    ∃ g : HF E, Mist α e true j v g ∧ Mist α e false j v (veil e f - g) := by
  obtain ⟨a,b,pa,pb,d⟩ := h
  have m : Mist α e false j v (veil e (f-(a+b))) :=
    .ofSpot (veil_quiet d.fine)
      ((((fade_spot (e := e)).bi biSMul d).rate ha.lo.le).mono (by norm_num))
  refine ⟨veil e b, veil_mist ha hv hj pb, ((veil_mist ha hv hj pa).add m).congr (.of_forall ?_)⟩
  intro _
  funext x
  simp only [Pi.sub_apply, veil, Pi.add_apply, ← smul_sub, ← smul_add]
  congr 1; abel

end

/-- One sheet and one smooth remainder. Source profiles have
depths 1 for the lower slots (E,F) and 2 overall. -/
structure Input (α : ℝ) (e s : Bool) (v : ℝ) (f : HF Res) : Prop where
  whole : Mist α e s 2 v f
  first : Mist α e s 1 v (Res.E ∘ f)
  second : Mist α e s 1 v (Res.F ∘ f)

namespace Input
variable {f g : HF Res}

lemma ofPieces (ha : Short α)
    (he : Mist α e s 1 v (Res.E ∘ f)) (hf : Mist α e s 1 v (Res.F ∘ f))
    (hg : Mist α e s 2 v (Res.G ∘ f)) (hh : Mist α e s 2 v (Res.H ∘ f)) : Input α e s v f :=
  ⟨(he.deeper ha).pair ((hf.deeper ha).pair (hg.pair hh)), he,hf⟩

lemma split (ha : Short α) (hv : 2 ≤ v)
    (h : FogSource q v 1.98 f) (e : Bool) :
    ∃ g : HF Res, Input α e true v g ∧ Input α e false v (veil e f - g) := by
  obtain ⟨E,et,ef⟩ := veil_split ha hv (by decide) h.eFog e
  obtain ⟨F,ft,ff⟩ := veil_split ha hv (by decide) h.fFog e
  obtain ⟨G,gt,gf⟩ := veil_split ha hv le_rfl h.gFog e
  obtain ⟨H,ht,hf⟩ := veil_split ha hv le_rfl h.hFog e
  exact ⟨fun x => (E x,F x,G x,H x), ofPieces ha et ft gt ht, ofPieces ha ef ff gf hf⟩

lemma ofSpot (hq : Ev (Quiet f)) (h : Spot slab α 1.975 f) : Input α e s v f :=
  ⟨.ofSpot hq h,
   (Mist.ofSpot hq h).map Rules.linear.Res.E,
   (Mist.ofSpot hq h).map Rules.linear.Res.F⟩

end Input

/-- Single short-scale aligned input. -/
structure Head (α : ℝ) (s : Bool) (f : HF Res) : Prop where
  slots : Ev (∀ x, (f x).E = 0 ∧ (f x).F = 0)
  aligned : Ev (∀ x ∈ slab, ∃ r : ℝ, (f x).H = r • pp s x)
  whole : Puff α false s 2 2 f

variable {f g : HF Res}

omit [Ready] in
lemma Head.input (h : Head α s f) : Input α false s 2 f :=
  ⟨.ofPuff h.whole,
   Mist.zero.congr (filter_all _ => funext fun x => ((¡h.slots) x).1.symm),
   Mist.zero.congr (filter_all _ => funext fun x => ((¡h.slots) x).2.symm)⟩

lemma lead_split (ha : Short α) (h : Lead s f) :
    ∃ g : HF Res, Head α s g ∧ Input α false s 2.5 (veil false f - g) := by
  have q := veil_quiet (e := false) h.profile.fine
  obtain ⟨p,d⟩ := cut ha le_rfl le_rfl (veil_rod h.profile) q veil_tail
  refine ⟨_, ⟨?_, ?_,p⟩, Input.ofSpot (filter_all _ => (¡q).sub ¡p.quiet) d⟩
  · filter_upwards [h.slots] with _ h x
    simp only [veil,Rules.linear.Res.E.map_smul, Rules.linear.Res.F.map_smul,
      (h x).1,(h x).2,smul_zero,and_self]
  · filter_upwards [h.aligned] with _ h x hx
    obtain ⟨_,h⟩ := h x hx
    simp only [veil, Rules.linear.Res.H.map_smul, h, smul_smul]
    exact ⟨_,rfl⟩

/-- Additive predicate on sources (such as giving a soft output, or
giving a particular speed-variation bound). -/
def Additive (P : HF Res → Prop) : Prop :=
  ∀ ⦃f g : HF Res⦄, P f → P g → P (f+g)

namespace Additive

variable {P : HF Res → Prop}

omit [Pick] [Ready] [Setup] in
lemma join (h : Additive P) (p : P (f-g)) (q : P g) : P f := by
  have he : (fun [UIdx] => f-g+g) = @f := funext fun _ => sub_add_cancel ..
  rw [← he]
  exact h p q

lemma veiled (h : Additive P) (ha : Short α) (hv : 2 ≤ v)
    (p : ∀ s (f : HF Res), Input α e s v f → P f)
    (hf : FogSource q v 1.98 f) : P (veil e f) := by
  obtain ⟨_,h₁,h₂⟩ := Input.split ha hv hf e
  exact h.join (p _ _ h₂) (p _ _ h₁)

lemma conclude (h : Additive P)
    (p : ∀ f : HF Res, Input α e s v f → P f)
    (hq : Ev (Quiet f)) (hg : Ev (Quiet g))
    (eq : Ev (slab.EqOn f g)) (pg : P g) : P f := by
  have hd : Ev (Quiet (f-g)) := filter_all _ => (¡hq).sub ¡hg
  refine h.join (p _ (.ofSpot hd (Spot.zero.eqOn (filter_all _ => (¡span).start)
    (filter_all _ => (¡hd).toFine) ?_))) pg
  exact filter_all _ => fun _ hx => (sub_eq_zero.mpr ((¡eq) hx)).symm

omit [Ready] in
lemma same (hp : Ev (past.EqOn f 0)) :
    Ev (slab.EqOn f (veil false f)) := by
  have h : w^q ≺ τ := by
    unfold τ
    exact (wp_strict (by unfold q; linarith [Setup.b_le])).strict
  have hr : w^q ≺ τ/2 := by vgrow [h]
  filter_upwards [hp,hr.lt] with _ hp hr x hx
  by_cases ht : x 0 ≤ mark
  · rw [veil,hp ⟨hx,Or.inr ht⟩, Pi.zero_apply, smul_zero]
  rw [veil, fade, ite_eq_right (by decide), ramp_one (wppos _) _, one_smul]
  rw [abs_of_pos (wppos _), abs_of_pos (half_pos τpos)] at hr
  unfold mark at ht
  unfold rest
  linarith [τpos]

lemma source (h : Additive P) (ha : Short α)
    (p : ∀ s (f : HF Res), Input α false s 2 f → P f)
    (hq : Ev (Quiet f)) (hp : Ev (past.EqOn f 0)) (hf : FogSource q 2 1.98 f) :
    P f :=
  h.conclude (p false) hq (veil_quiet (filter_all _ => (¡hq).toFine))
    (same hp) (h.veiled ha le_rfl p hf)

lemma directed (h : Additive P) (ha : Short α)
    (quick : ∀ s (f : HF Res), Input α false s 2.5 f → P f)
    (early : ∀ s (f : HF Res), Input α true s 2 f → P f)
    (main : ∀ s (f : HF Res), Head α s f → P f)
    (hq : Ev (Quiet f)) (hp : Ev (past.EqOn f 0)) (hf : Directed f) :
    P f := by
  obtain ⟨a,d,l,r,eq,h₁,h₂,hd,hl,hr⟩ := hf
  have lead {s} {u : HF Res} (hu : Lead s u) : P (veil false u) := by
    obtain ⟨_,head,hi⟩ := lead_split ha hu
    exact h.join (quick s _ hi) (main s _ head)
  refine h.conclude (quick false) hq ?_ ?_
    (h (h (h (h.veiled ha (by norm_num) quick h₁) (h.veiled ha le_rfl early h₂))
      (lead hl)) (lead hr))
  · have z : 0 ≤ q := by norm_num [q]
    filter_upwards [veil_quiet (e := false) (h₁.all z).fine,
      veil_quiet (e := true) (h₂.all z).fine, veil_quiet (e := false) hl.profile.fine,
      veil_quiet (e := false) hr.profile.fine] with _ A B C D using ((A.add B).add C).add D
  · filter_upwards [same hp, eq, hd] with _ h eq hd x hx
    have v : veil false d x = veil true d x := by
      rcases le_total crossing (x 0) with ht | ht
      · rw [veil, veil, hd x hx ht, smul_zero, smul_zero]
      · simp only [veil,fade, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply,
          ramp_zero (wppos q) ht,sub_zero]
    rw [h hx,eq]
    simp only [Pi.add_apply, ← v]
    simp only [veil, Pi.add_apply, smul_add]

end Additive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft
