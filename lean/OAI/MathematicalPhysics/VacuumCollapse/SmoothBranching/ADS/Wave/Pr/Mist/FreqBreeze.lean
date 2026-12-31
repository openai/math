module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist.FreqFlight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Localization of the periodic packet

Here we take advantage of sharp estimates on the Diamond curvature
field, in conjunction with the exact three-packet primitive of
`Seed` and `Flight`. In particular we get a support front for the
*metric*, a rough amplitude bound with the appropriate radial decay,
and the reduction of a transverse plane-profile description to
conormality. We then prove the conormality itself, along suitably
slow paths tangent to one of the fronts.

Highlights:
* `packet_support`, `packet_rough`; `Plait.tail` quantifies the
  approximation by the leading term (the beacon).
* `Outer.null`: where radius is large relative to wavelength,
  and away from an edge at the wall, the packet has a local plane
  profile.
* `polar_passage`: along a front and away from tip and edge,
  conormality, in a wide version so it persists under derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [Collar.Theory] [DiracTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

variable {U E Z p r : ℝ} {q u : K} {x : Rad} {y : KV 4}

abbrev angle (y : KV 4) := (eye y).chi
abbrev radial (y : KV 4) := krad (tail y)
abbrev bearing (y : KV 4) : KS2 := KSph.toSph (tail y)
abbrev lam (y : KV 4) := Collar.factor (tail y)

theorem cos_angle (y) : K.cos (angle y) = z y :=
  (eye y).cos_chi.trans (KESU.z_unstereo y)

theorem lam_pos (y) : 0 < lam y := by
  unfold lam Collar.factor
  rw [← krad_sq]
  positivity

theorem xyz_eye (y) : (eye y).xyz = lam y • tail y := by
  rw [KS3.xyz,eye,lens,Hyp.val_kUnstereo,imQ_packQ]
  rfl

theorem sin_angle (y) : K.sin (angle y) = lam y * radial y := by
  rw [angle,KS3.sin_chi,xyz_eye,krad_smul,abs_of_pos (lam_pos y)]

theorem radius_vec (y) : radial y • (bearing y).val = tail y := KSph.krad_smul_toSph _

theorem polar_eye (y) : KS3.polar (angle y) (bearing y) = eye y :=
  KS3.ext_xyz_z (by rw [KS3.xyz_polar,sin_angle,mul_smul,radius_vec,xyz_eye])
    (by rw [KS3.z_polar,angle,KS3.cos_chi])

theorem angle_rev (y) : angle (rev y) = angle y := by
  rw [angle,eye_rev, KS3.chi_inv]

theorem p_eye_sub {v} (hy : y ∈ deck) (h : Price p (v-y)) :
    Price p ((eye v).val - (eye y).val) := by
  refine Price.close ?_
  intro q hq
  rcases le_total q 0 with t|t
  · exact ((p_sph _).sub (p_sph _)).mono t
  · have k : High q ((eye v).val - (eye y).val) :=
      lens_tight.snd.mapsTo t y hy ⟨_,hq,h⟩
    exact k.price

theorem p_angle_sub {v} (hy : y ∈ deck) (h : Price p (v-y)) :
    Price p (angle v - angle y) :=
  (p_eye_sub hy h).chi_sub

theorem p_z_sub {v} (hy : y ∈ deck) (h : Price p (v-y)) :
    Price p (z v - z y) := by
  change Price p (kZ v - kZ y)
  rw [← KESU.z_unstereo,← KESU.z_unstereo]
  exact (p_eye_sub hy h).apply 3

theorem p_tail {p} {v : KV 4} (h : Price p v) : Price p (tail v) :=
  fun i => h.apply i.succ

theorem p_rad_sub {v} (h : Price p (v-y)) : Price p (radial v - radial y) :=
  price_krad_sub (p_tail h)

abbrev latitudes : Set K := Set.Icc 0 (K.pi/2)

theorem polar_half {χ} (h : χ ∈ latitudes) (t : K) (n : KS2) :
    (t,KS3.polar χ n) ∈ KESU.half := by
  have e := KS3.chi_polar n h.1 (h.2.trans K.pi_div_two_mem_Icc.2)
  exact (KS3.z_nonneg_iff _).mpr (e.symm ▸ h.2)

theorem tip_tube {χ} (h : χ ∈ latitudes) (t : K) (n : KS2) :
    polarTip t χ n ∈ kTube :=
  KESU.mapsTo_stereo (polar_half h t n)

theorem tip_lens {χ} (h : χ ∈ latitudes) (t : K) (n : KS2) :
    lens (polarTip t χ n) = (t,KS3.polar χ n) :=
  KESU.unstereo_stereo_thick le_rfl (subset_kThick (polar_half h t n))

theorem tip_angle {χ} (h : χ ∈ latitudes) (t : K) (n : KS2) :
    angle (polarTip t χ n) = χ := by
  rw [angle,eye,tip_lens h]
  exact KS3.chi_polar n h.1 (h.2.trans K.pi_div_two_mem_Icc.2)

theorem polar_plus_pi (χ : K) (n : KS2) :
    KS3.polar (χ+K.pi) n = -KS3.polar χ n := by
  apply KS3.ext_xyz_z
  · rw [KS3.xyz_neg,KS3.xyz_polar,KS3.xyz_polar,K.sin_add_pi,neg_smul]
  · rw [KS3.z_neg,KS3.z_polar,KS3.z_polar,K.cos_add_pi]

/-! ## Price support -/

def Ahead (r : ℝ) (q : K) (y : KV 4) : Prop :=
  (¬ Price r (K.sin (y 0 - q - angle y))) ∧
  (¬ Price r (K.sin (y 0 - q + angle y)))

theorem Ahead.rev (h : Ahead r q y) : Ahead r q (rev y) := by
  unfold Ahead
  rw [angle_rev,rev_eq]
  exact h

theorem Ahead.mono (h : Ahead r q y) (k : r ≤ p) : Ahead p q y :=
  ⟨fun t => h.1 (t.mono k), fun t => h.2 (t.mono k)⟩

theorem Ahead.near {v} (h : Ahead r q y) (hy : y ∈ deck) (d : Price r (v-y)) :
    Ahead r q v := by
  have keep {a b : K} (h : ¬ Price r (K.sin a)) (k : Price r (b-a)) : ¬ Price r (K.sin b) :=
    fun e => h (by simpa using e.sub k.sin_sub)
  constructor
  · apply keep h.1
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_right]
    exact (d.apply 0).sub (p_angle_sub hy d)
  · apply keep h.2
    rw [add_sub_add_comm,sub_sub_sub_cancel_right]
    exact (d.apply 0).add (p_angle_sub hy d)

theorem p_sin_double {a : K} (h : Price p (K.sin (a/2))) : Price p (K.sin a) := by
  rw [show a = 2 * (a/2) by ring, K.sin_two_mul]
  zprice [h]

theorem Gust.red_ahead (g : Gust U p u x) (h : Ahead (U-4*p) q y) :
    red q u x y = 0 := by
  have f {c : K} (hn : ¬ Price (U-4*p) (K.sin (y 0 - q - c)))
      (hp : ¬ Price (U-4*p) (K.sin (y 0 - q + c))) :
      Diamond.ray u (left x) (y 0-q) (KS3.polar c (bearing y)) = 0 := by
    by_contra e
    exact (g.fan.support e).elim (fun k => hn (p_sin_double k)) (fun k => hp (p_sin_double k))
  change color q u x (y 0,eye y) = _
  rw [g.scheme,← polar_eye,f h.1 h.2,← polar_plus_pi, f,add_zero,smul_zero]
  · rw [← sub_sub,K.sin_sub_pi]
    exact fun t => h.1 (by simpa using t.neg)
  · rw [← add_assoc,K.sin_add_pi]
    exact fun t => h.2 (by simpa using t.neg)

theorem Gust.vane_ahead (g : Gust U p u x) (h : Ahead (U-4*p) q y) :
    vane q u x y = 0 := by
  change twinLin (red q u x y, blue q u x y) = _
  rw [g.swap,g.red_ahead h.rev,mul_zero,zero_mul,g.red_ahead h]
  exact twinLin.map_zero

open Filter

theorem Gust.ahead (g : Gust U p u x) (h : Ahead (U-4*p) q y) (hy : y ∈ deck) :
    wavePacket q u x =ᶠ[hood y] 0 := by
  obtain ⟨a,b,c,R⟩ := g.rigging
  refine (R.lifted q le_rfl).draft_support g.large g.scale g.wide.le hy ?_
  intro v d
  have k := h.near hy (d.mono (by linarith [g.pos]))
  exact ⟨R.ga.vane_ahead k,R.gb.vane_ahead k,R.gc.vane_ahead k⟩

theorem packet_support (g : Gust U p u x) {t χ : K}
    (hr : χ ∈ latitudes) (n : KS2)
    (h₁ : ¬ Price (U - 10^6*p) (K.sin (t-q+χ)))
    (h₂ : ¬ Price (U - 10^6*p) (K.sin (t-q-χ))) :
    wavePacket q u x =ᶠ[hood (polarTip t χ n)] 0 := by
  have h : Ahead (U-10^6*p) q (polarTip t χ n) := by
    unfold Ahead
    rw [tip_angle hr]
    exact ⟨h₂,h₁⟩
  exact g.ahead (h.mono (by linarith [g.pos])) (subset_kThick (tip_tube hr t n))

/-! ## Rough estimates -/

/-- A depth parameter, not counting scales sharper than the pulse width. -/
def Depth (U E : ℝ) (a : K) := E = U ∨ E < U ∧ Low E a

theorem lower_right {a b : K} (ha : 0 ≤ a) (hb : a ≤ b) (p₁ : Low p a) : Low p b :=
  fun ⟨_,h,q⟩ => p₁ ⟨_,h,q.of_le ha hb⟩

theorem Depth.near {a b} (h : Depth U E a) (d : Price U (b - a)) : Depth U E b := by
  rcases h with h|⟨k,h⟩
  · exact .inl h
  · exact .inr ⟨k, by zprice [k,h,d]⟩

theorem Depth.sine (hy : y ∈ deck) (h : Depth U E (radial y)) :
    Depth U E (K.sin (angle y)) := by
  rw [sin_angle]
  rcases h with h|⟨k,h⟩
  · exact .inl h
  · have d : ExactPrice 0 (lam y) := factor_price (deck_price hy)
    exact .inr ⟨k, by zprice [h,d]⟩

theorem Depth.lower {a} (h : Depth U E a) (hu : ExactPrice U u) (up : 0 ≤ u) :
    Low E (u + |a|) := by
  rcases h with rfl|⟨k,h⟩
  · exact lower_right up (le_add_of_nonneg_right (abs_nonneg _)) hu.low
  · exact lower_right (abs_nonneg _) (le_add_of_nonneg_left up) (by zprice [h])

def loud (U E p : ℝ) : ℝ := -1.5*U - E - 200*p

structure Mild (U p : ℝ) (u : K) (x : Rad) : Prop extends Gust U p u x where
  mild : Price (-(9*p)) x

theorem Mild.left_price (g : Mild U p u x) : Price (-(9*p)) (left x) :=
  fun z => (g.mild.apply z).apply 0

theorem Mild.p_ray (g : Mild U p u x)
    {χ} (k : Low E (u + |K.sin χ|)) (t) (n : KS2) :
    Price (-2*U-E-109*p) (Diamond.ray u (left x) t (KS3.polar χ n)) := by
  zprice [k,g.scale,g.toGust.fan.price g.left_price t χ n]

theorem Mild.p_color (g : Mild U p u x)
    {s : KS3} (h : Depth U E (K.sin s.chi)) (q t) :
    Price (loud U E p) (color q u x (t,s)) := by
  rw [g.toGust.scheme]
  have k := h.lower g.scale g.u_pos.le
  generalize hc : s.chi = c at k
  have e := KS3.polar_chi s
  rw [hc] at e
  rw [← e,← polar_plus_pi]
  have k' : Low E (u + |K.sin (c+K.pi)|) := by rwa [K.sin_add_pi,abs_neg]
  unfold loud
  zprice [g.p_ray k (t-q) (KSph.toSph s.xyz),
    g.p_ray k' (t-q) (KSph.toSph s.xyz), g.scale,g.pos]

theorem p_mask (y) : Price 0 (mask y) := p_orth (mask_good y).1
theorem p_glaze (y) : Price 0 (glaze y) := p_zmat (p_mask y)

theorem Mild.p_united (g : Mild U p u x) (hy : y ∈ deck) (h : Depth U E (radial y)) (q) :
    Price (loud U E p) (united q u x y) := by
  have k := h.sine hy
  have d : Depth U E (K.sin (angle (rev y))) := by rwa [angle_rev]
  have p' : Price (loud U E p) (red q u x (rev y)) := g.p_color d q _
  refine ⟨g.p_color k q _,?_⟩
  change Price _ (blue q u x y)
  rw [g.toGust.swap]
  zprice [p_glaze y,p']

theorem Mild.p_vane (g : Mild U p u x) (hy : y ∈ deck) (h : Depth U E (radial y)) (q) :
    Price (loud U E p) (vane q u x y) :=
  p_both (g.p_united hy h q).fst (g.p_united hy h q).snd

structure Plait (U p : ℝ) (u : K) (x a b c : Rad) : Prop extends Rigging U p u x a b c where
  good : PulseGood U p u x

theorem plait (g : PulseGood U p u x) : ∃ a b c, Plait U p u x a b c := by
  obtain ⟨_,_,_,R⟩ := (gust g).rigging
  exact ⟨_,_,_,R,g⟩

variable {a b c : Rad}

namespace Plait

theorem ma (R : Plait U p u x a b c) : Mild U p u a :=
  ⟨R.ga,(R.pa R.good.price).mono (by linarith [R.good.pos])⟩
theorem mb (R : Plait U p u x a b c) : Mild U p u b :=
  ⟨R.gb,(R.pb R.good.price).mono (by linarith)⟩
theorem mc (R : Plait U p u x a b c) : Mild U p u c :=
  ⟨R.gc,(R.pc R.good.price).mono (by linarith [R.good.pos])⟩

theorem tail (R : Plait U p u x a b c) (hy : y ∈ deck) (h : Depth U E (radial y)) (q) :
    Price (1.5*U-E-300*p)
      (wavePacket q u x y - beacon u y (vane q u b y)) := by
  rw [show 1.5*U-E-300*p = 3*U+loud U E p-(width U p-U) by unfold loud width; ring]
  refine (R.lifted q le_rfl).draft_tail R.gust.large R.gust.scale R.gust.wide.le hy ?_
  intro v d
  have hv := deck_close hy ⟨_,R.gust.large,d⟩
  have k := h.near (p_rad_sub d)
  exact ⟨R.ma.p_vane hv k q,R.mb.p_vane hv k q,R.mc.p_vane hv k q⟩

end Plait

theorem packet_price (g : PulseGood U p u x) (hy : y ∈ deck) (h : Depth U E (radial y))
    (hZ : Z ≤ U) (hz : Price Z (z y)) (q) :
    Price (0.5*U + Z - E - 300*p) (wavePacket q u x y) := by
  obtain ⟨_,_,_,R⟩ := plait g
  have k := p_beacon hy g.scale hz (R.mb.p_vane hy h q)
  unfold loud at k
  zprice [R.tail hy h q,k,g.pos,hZ]

theorem Depth.exists_add {a : K} (ha : 0 ≤ a) (hu : ExactPrice U u) (up : 0 < u) :
    ∃ E ≤ U, ExactPrice E (a+u) ∧ Price E a ∧ Depth U E a := by
  obtain ⟨E,h⟩ := exists_exact (add_pos_of_nonneg_of_pos ha up).ne'
  have le : E ≤ U := by
    zprice [h, lower_right up.le (show u ≤ a+u by linarith) hu.low]
  refine ⟨_,le,h,by zprice [le,h,hu],?_⟩
  rcases le.eq_or_lt with k|k
  · exact .inl k
  · exact .inr ⟨k, by zprice [h,hu,k]⟩

theorem packet_rough (g : PulseGood U p u x) (hy : y ∈ kThick (pulseCost U p) kTube) (q) :
    Price (0.5*U - 10^6*p) (((radial y + u)/(z y + u)) • wavePacket q u x y) := by
  have w : U < pulseCost U p := by unfold pulseCost; linarith [g.pos]
  obtain ⟨v,hv,d⟩ := hy
  change High _ (y-v) at d
  have h₀ : v ∈ deck := subset_kThick hv
  have h₁ := deck_close h₀ (d.mono ((gust g).large.trans w).le)
  obtain ⟨E,_,hr,_,h⟩ := Depth.exists_add (show 0 ≤ radial y from krad_nonneg _) g.scale g.u_pos
  obtain ⟨Z,hZ,hz,pz,_⟩ := Depth.exists_add (show 0 ≤ z v from (kTube_iff v).mp hv) g.scale g.u_pos
  have k := p_z_sub h₀ d.price
  have ly : Low Z (z y + u) := by
    have e : Price (pulseCost U p) ((z y + u) - (z v + u)) := by simpa
    zprice [e,hZ,w,hz]
  have py : Price Z (z y) := by zprice [k,hZ,w,pz]
  zprice [ly,hr,packet_price g h₁ h hZ py q,g.pos]

/-! ## Plane profile

We work at a point `y` in the outer region. Here we use conormality in
the following form. Through every point on the short vertical axis, take
an even longer affine arc tangent to a front of the packet, i.e., in
a direction in the kernel of the normal `k`. The desired hypothesis
will be that packets (including Weyl curvature) are arc-analytic
on this arc; see `tracks`.
-/

abbrev reach (U : ℝ) : ℝ := 0.999984*U
abbrev margin (U : ℝ) : ℝ := 0.000016*U

def pivot (U p : ℝ) (y : KV 4) (s : K) := y + slide (pulseScale U p * s)

def glide (U p : ℝ) (y : KV 4) (s : K) (d : KV 4) (t : K) :=
  pivot U p y s + (mon (reach U) * t) • d

abbrev charge (U E Z : ℝ) := 0.5*U+Z-E
abbrev goal (U E Z : ℝ) := charge U E Z + 0.00001*U

abbrev raised (y k : KV 4) := (kBg y)⁻¹ *ᵥ k
abbrev gloss (v : KV 4) := cc ∘ v

variable {k d : KV 4} {s t : K}

structure Outer (U E Z p : ℝ) (y : KV 4) : Prop where
  pos : 0 < p
  gap : 10^30*p ≤ U
  hE : E ≤ 0.99996*U
  hZ : Z ≤ 0.001*U
  tube : y ∈ kTube
  rad : ExactPrice E (radial y)
  wall : ExactPrice Z (z y)

structure Jetway (U E Z p : ℝ) (y k : KV 4) (q : K) : Prop extends Outer U E Z p y where
  k0 : k 0 = 1
  pk : Price 0 k
  iso : k ⬝ᵥ raised y k = 0
  tracks {u : K} {x : Rad} : Gust U p u x → ∀ {s d}, Price 0 s → Price 0 d → k ⬝ᵥ d = 0 →
    Arc (united q u x ∘ glide U p y s d) ∧ Arc (wavePacket q u x ∘ glide U p y s d)

theorem scale_price : ExactPrice (U+10^8*p) (pulseScale U p) := by
  unfold pulseScale
  zprice []

theorem price_slide (h : Price p t) : Price p (slide t) :=
  p_cons h Price.zero

theorem glide_zero (U p y s d) : glide U p y s d 0 = pivot U p y s := by simp [glide]

theorem pivot_tube (hy : y ∈ kTube) : pivot U p y s ∈ kTube := by
  exact slide_tube hy _

namespace Outer
variable (o : Outer U E Z p y)
include o

theorem large : 0 < U := by linarith [o.gap,o.pos]

theorem hy : y ∈ deck := subset_kThick o.tube

theorem p_y : Price 0 (tail y) := deck_price o.hy

theorem glide_d (hs : Price 0 s) (hd : Price 0 d) (ht : t ∈ delta) :
    Price (reach U) (glide U p y s d t - y) := by
  have k : Price (reach U) (slide (pulseScale U p * s)) :=
    price_slide (by unfold reach; zprice [scale_price (U := U) (p := p),hs,o.pos,o.large])
  unfold glide pivot
  rw [add_assoc,add_sub_cancel_left]
  zprice [k,hd,show High 0 t from ht]

theorem zone {v} (d : Price (reach U) (v-y)) :
    v ∈ deck ∧ ExactPrice E (radial v) ∧ ExactPrice Z (z v) := by
  have w : 0 < reach U := by unfold reach; linarith [o.large]
  refine ⟨deck_close o.hy ⟨_,w,d⟩,?_,?_⟩
  · have b : E < reach U := by unfold reach; linarith [o.hE,o.large]
    zprice [p_rad_sub d,o.rad,b]
  · have b : Z < reach U := by unfold reach; linarith [o.hZ,o.large]
    zprice [p_z_sub o.hy d,o.wall,b]

theorem E_lt : E < U := by linarith [o.hE,o.large]
theorem Z_lt : Z < U := by linarith [o.hZ,o.large]

end Outer

namespace Jetway
variable (j : Jetway U E Z p y k q)
include j

theorem across (g : PulseGood U p u x) (hs : Price 0 s) (hd : Price 0 d) (e : k ⬝ᵥ d = 0) :
    Price (goal U E Z) (wavePacket q u x (pivot U p y s + pulseScale U p • d) -
      wavePacket q u x (pivot U p y s)) := by
  have h := (j.tracks (gust g) hs hd e).2
  have hp (t) (ht : t ∈ delta) :
      Price (0.5*U+Z-E-300*p) (wavePacket q u x (glide U p y s d t)) := by
    obtain ⟨hv,a,b⟩ := j.zone (j.glide_d hs hd ht)
    exact packet_price g hv (.inr ⟨j.toOuter.E_lt,a.low⟩) j.toOuter.Z_lt.le b.price q
  let t := pulseScale U p / mon (reach U)
  have pt : Price (margin U) t := by
    unfold t margin reach pulseScale
    zprice [g.pos]
  have ht : t ∈ delta := ⟨_,by unfold margin; linarith [j.toOuter.large],pt⟩
  have k' := h.price_sub hp ht zero_mem_delta (q := margin U) (by rwa [sub_zero])
  rw [Function.comp_apply, Function.comp_apply, glide_zero, glide,
      mul_div_cancel₀ _ (mon_pos _).ne'] at k'
  exact k'.mono (by unfold goal charge margin; linarith [g.gap,g.pos])

end Jetway

/-! Transversality. One step further down the energy ladder the two
divergence identities imply transverse polarization of the `b`-packet
(the curvature giving the metric profile), to better order. The idea
is that divergence has leading term a pure time derivative, by
conormality; the energy ladder incurs no integration loss. -/

abbrev up : KV 4 := Pi.single 0 1

theorem up_slide (t : K) : t • up = slide t := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [up, slide, put]

theorem along {f : KV 4 → M3 KC} {v} (h : HolAt f v) (d : KV 4) :
    difZ (fun t : K => f (v + t • d)) 0 1 = difZ f v d := by
  refine HasDifZ.difZ ?_
  simpa [HasDifZ] using h.hasDifZ d

abbrev mark (k v : KV 4) : KV 3 := tail ((Hyp.frame v)ᵀ *ᵥ k)

theorem mark_eq (k v : KV 4) (i : Fin 3) :
    mark k v i = k ⬝ᵥ column v i.succ :=
  dotProduct_comm _ k

theorem up_dot (k : KV 4) : k ⬝ᵥ up = k 0 := by simp [up]

abbrev glass (v : KV 3) := cc ∘ v

namespace Jetway
variable (j : Jetway U E Z p y k q)
include j

theorem tangent (hd : Price 0 d) :
    Price 0 (d - (k ⬝ᵥ d) • up) ∧ k ⬝ᵥ (d - (k ⬝ᵥ d) • up) = 0 := by
  constructor
  · unfold up
    zprice [j.pk,hd,p_single (E := K) (0 : Fin 4)]
  · rw [dotProduct_sub,dotProduct_smul,up_dot,j.k0,smul_eq_mul,mul_one,sub_self]

section

variable {v : KV 4} {C : KV 4 → M3 KC} {B : M3 KC}
variable (hv : pivot U p y s = v) (hu : ExactPrice U u)
  (h : HolAt C v)
  (gl : ∀ d, Price 0 d → k ⬝ᵥ d = 0 → Arc (C ∘ glide U p y s d) ∧
    ∀ t ∈ delta, Price (loud U E p) (C (glide U p y s d t)))
  (time : HasDifZ (fun t => C (v + slide t)) 0 1 ((volt u)⁻¹ • B))
include hv hu h gl time

private theorem speed (hd : Price 0 d) :
    Price (loud U E p + margin U)
      (volt u • difZ C v d - (k ⬝ᵥ d) • B) := by
  have eqn : volt u • difZ C v up = B := by
    rw [← along h]
    simp_rw [up_slide]
    rw [time.difZ,smul_inv_smul₀ (volt_ne hu.low.ne_zero)]
  let d' := d - (k ⬝ᵥ d) • up
  obtain ⟨p',e⟩ := j.tangent hd
  obtain ⟨a,b⟩ := gl d' p' e
  have z := a.price_difZ b zero_mem_delta Price.one
  have ez : C ∘ glide U p y s d' = fun t => C (v + t • mon (reach U) • d') := by
    funext t
    rw [Function.comp_apply,glide,hv,mul_comm,mul_smul]
  rw [ez,along h, ← h.difZLinear_apply, map_smul] at z
  have w : Price (loud U E p + margin U) (volt u • h.difZLinear d') := by
    unfold reach at z
    unfold margin
    zprice [z,p_volt hu]
  unfold d' at w
  rwa [map_sub,map_smul,h.difZLinear_apply,h.difZLinear_apply,
      smul_sub, smul_comm (volt u) (k ⬝ᵥ d),eqn] at w

private theorem transverse {χ : KC} (hb : Stf B)
    (eqn : dirac χ (C v) (fdM C v) = 0) :
    Price (loud U E p + margin U) (B *ᵥ glass (mark k v)) := by
  have d : ∀ l, ∑ i : Fin 3, fdM C v i.succ i l = 0 :=
    congrFun (congrArg Prod.snd eqn)
  have pv : v ∈ deck := hv ▸ subset_kThick (pivot_tube j.tube)
  have pc (i) : Price 0 (column v i) := fun l => p_frame (deck_price pv) l i
  have pe (i : Fin 3) :
      Price (loud U E p + margin U) (volt u • fdM C v i.succ - mark k v i • B) := by
    rw [mark_eq, fdM_eq h]
    exact j.speed hv hu h gl time (pc _)
  rw [← hb.1]
  intro l
  have e : (Bᵀ *ᵥ glass (mark k v)) l =
      -∑ i : Fin 3, (volt u • fdM C v i.succ - mark k v i • B) i l := by
    simp only [Matrix.sub_apply,Matrix.smul_apply,Finset.sum_sub_distrib,← Finset.smul_sum,
      d,smul_zero,zero_sub,neg_neg]
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change B i l * cc _ = _
    rw [mul_comm,← smul_eq_mul,algebraMap_smul]
  rw [e]
  exact (Price.sum fun i _ => pe i i l).neg

end

theorem transverse_pair (R : Plait U p u x a b c) (hs : Price 0 s) {v} (e : pivot U p y s = v) :
    Price (loud U E p + margin U) ((red q u b v + blue q u b v) *ᵥ glass (mark k v)) := by
  have hv : v ∈ kTube := e ▸ pivot_tube j.tube
  have h := R.gc.regular q
  have t := R.gc.speed q v
  rw [R.ec] at t
  have p₁ (d) (hd : Price 0 d) (t) (ht : t ∈ delta) :
      Price (loud U E p) (united q u c (glide U p y s d t)) :=
    let ⟨m,re,_⟩ := j.zone (j.glide_d hs hd ht)
    R.mc.p_united m (.inr ⟨j.toOuter.E_lt,re.low⟩) q
  rw [Matrix.add_mulVec]
  apply Price.add
  · refine j.transverse (C := red q u c) e R.gust.scale
      ⟨_,h.fst.hol _ (subset_kThick hv)⟩ ?_ t.fst (R.gb.red_stf ..) (R.gc.red_dirac q hv)
    exact fun d hd kd => ⟨(j.tracks R.gc hs hd kd).1.fst,fun t ht => (p₁ d hd t ht).fst⟩
  · refine j.transverse (C := blue q u c) e R.gust.scale
      ⟨_,h.snd.hol _ (subset_kThick hv)⟩ ?_ t.snd (R.gb.blue_stf ..) (R.gc.blue_dirac q hv)
    exact fun d hd kd => ⟨(j.tracks R.gc hs hd kd).1.snd,fun t ht => (p₁ d hd t ht).snd⟩

end Jetway

theorem pivot_tail (U p y s) : tail (pivot U p y s) = tail y := by
  funext i
  change y i.succ + put _ 0 i.succ = _
  simp [put]; rfl

theorem raised_eq (y k) :
    raised y k = put (-k 0) ((lam y)⁻¹ ^ 2 • tail k) := by
  change (Collar.g y)⁻¹ *ᵥ k = _
  rw [g_inv]
  funext i
  rw [Matrix.mulVec_diagonal]
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [put,lam,tail]

theorem raised_pivot (U p y s k) : raised (pivot U p y s) k = raised y k := by
  rw [raised_eq,raised_eq,lam,pivot_tail]

theorem mark_identity (y k) :
    tail (Hyp.coframe y *ᵥ raised y k) = mark k y := by
  rw [raised_eq,Hyp.coframe, Collar.border, Collar.block_mulVec]
  unfold mark Hyp.frame
  conv_rhs => rw [← Collar.put_tail k, Collar.border_transpose, Collar.border, Collar.block_mulVec]
  rw [Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [Collar.tail_put,Collar.tail_put,smul_zero,zero_add,smul_zero,zero_add,
    Matrix.smul_mulVec,Matrix.mulVec_smul, Matrix.smul_mulVec,smul_smul,
    lam,sq,← mul_assoc,mul_inv_cancel₀ (factor_ne _), one_mul]

theorem panel_mark (y k) (A) :
    panel A *ᵥ ((Hyp.coframe y).map cc *ᵥ gloss (raised y k)) =
      put 0 (A *ᵥ glass (mark k y)) := by
  have h : (Hyp.coframe y).map cc *ᵥ gloss (raised y k) =
      gloss (Hyp.coframe y *ᵥ raised y k) := by
    funext i
    simp only [Matrix.mulVec,dotProduct,gloss,Function.comp_apply,map_sum,map_mul,Matrix.map_apply]
  rw [h, ← Collar.put_tail (gloss _)]
  change Collar.block 0 0 0 A *ᵥ put _ (glass (tail (Hyp.coframe y *ᵥ raised y k))) = _
  rw [mark_identity, Collar.block_mulVec]
  simp

namespace Jetway
variable (j : Jetway U E Z p y k q)
include j

theorem p_raised : Price 0 (gloss (raised y k)) := by
  apply p_zvec
  change Price 0 ((Collar.g y)⁻¹ *ᵥ k)
  zprice [p_gInv j.toOuter.p_y,j.pk]

theorem kill (g : PulseGood U p u x) (hs : Price 0 s) :
    Price (goal U E Z) (wavePacket q u x (pivot U p y s) *ᵥ gloss (raised y k)) := by
  obtain ⟨a,b,c,R⟩ := plait g
  obtain ⟨hv,er,ez⟩ := j.zone (show Price (reach U) (pivot U p y s - y) by
    simpa [glide_zero] using j.glide_d hs Price.zero zero_mem_delta)
  let v := pivot U p y s
  have f : flash v (vane q u b v) = _ := flash_twin v (red q u b v) (blue q u b v)
  have t : Price (goal U E Z) (beacon u v (vane q u b v) *ᵥ gloss (raised y k)) := by
    rw [← raised_pivot U p y s, beacon,f, Matrix.smul_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,panel_mark]
    have d := p_cons Price.zero (j.transverse_pair R hs (v := v) rfl)
    unfold loud margin at d
    unfold goal charge
    dsimp only [v,put] at d ⊢
    zprice [d,p_watt g.scale,ez,p_zmat (p_coframe (deck_price hv)),g.gap,g.pos]
  have l := R.tail hv (.inr ⟨j.toOuter.E_lt,er.low⟩) q
  have h : Price (goal U E Z)
      ((wavePacket q u x v - beacon u v (vane q u b v)) *ᵥ gloss (raised y k)) := by
    unfold goal charge
    dsimp only [v]
    zprice [l,j.p_raised,g.gap,g.pos,j.hZ]
  rw [Matrix.sub_mulVec] at h
  simpa using h.add t

end Jetway

def visor (v : V4 KC) : M4 KC := 1 + Matrix.vecMulVec v (Pi.single 0 1)

theorem visor_kill {v} (h : v 0 = (-1 : KC)) (A : M4 KC) :
    ((visor v)ᵀ * A * visor v) *ᵥ v = 0 := by
  rw [← Matrix.mulVec_mulVec]
  simp [visor, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, h]

theorem visor_err {v} (pv : Price 0 v) {A : M4 KC} (h : A.IsSymm)
    (d : Price r (A *ᵥ v)) :
    Price r (A - (visor v)ᵀ * A * visor v) := by
  have w : Price 0 (visor v) := by
    unfold visor
    exact Price.one.add (p_vv pv (p_single 0))
  have a : Price r (A - A * visor v) := by
    rw [visor,mul_add,mul_one,sub_add_cancel_left,Matrix.mul_vecMulVec]
    exact Price.neg (fun i j => ((d i).mul (p_single 0 j)).mono (by linarith))
  have b : Price r (A - (visor v)ᵀ * A) := by
    have t : Price r (A - A * visor v)ᵀ := by zprice [a]
    rwa [Matrix.transpose_sub,Matrix.transpose_mul,h.eq] at t
  rw [← sub_add_sub_cancel A (A * visor v), ← sub_mul]
  zprice [a,b,w]

theorem Jetway.plane (j : Jetway U E Z p y k q) (g : PulseGood U p u x) :
    NullPlane (wavePacket q u x) y U p (charge U E Z) := by
  let V := visor (gloss (raised y k))
  let h := wavePacket q u x
  let v := pivot U p y
  have H := (gust g).hull q le_rfl
  refine ⟨k,j.pk,j.k0,j.iso, (fun s => Vᵀ * h (v s) * V), ?_,?_,?_⟩
  · have e : RegularZ 0 v {s | Price 0 s} := by
      unfold v pivot
      simp_rw [← up_slide]
      exact (RegularZ.const y).add (((RegularZ.const _).mul .id').smul (.const up))
    have a : RegularZ 0 (fun s => h (v s)) {s | Price 0 s} := by
      refine H.reg.comp e (fun _ _ => subset_kThick (pivot_tube j.tube)) ?_
      intro s _ t d
      change High 0 (t-s) at d
      change High (width U p) (v t - v s)
      rw [show v t - v s = (pulseScale U p * (t-s)) • up by
        rw [mul_sub,sub_smul,up_slide,up_slide]
        exact add_sub_add_left_eq_sub _ _ _]
      unfold pulseScale up width
      zprice [d,g.pos,p_single (E := K) (0 : Fin 4)]
    exact r_mm (r_mm (.const _) a) (.const _)
  · intro s _
    constructor
    · change (Vᵀ * h (v s) * V)ᵀ = _
      rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
          show (h (v s))ᵀ = h (v s) from H.symm _, ← mul_assoc]
    · apply visor_kill
      change cc (raised y k 0) = _
      rw [raised_eq, Collar.put_zero, j.k0,map_neg,map_one]
  · intro X pX
    have hs : Price 0 (k ⬝ᵥ X) := by zprice [j.pk,pX]
    have a := visor_err j.p_raised (H.symm _) (j.kill g hs)
    obtain ⟨d,t⟩ := j.tangent pX
    have b := j.across g hs d t
    have e : y + pulseScale U p • X =
        v (k ⬝ᵥ X) + pulseScale U p • (X - (k ⬝ᵥ X) • up) := by
      rw [smul_sub,smul_smul,up_slide]
      unfold v pivot
      abel
    have c := b.add a
    rw [sub_add_sub_cancel] at c
    rw [e]
    exact c

/-! ## Sliding along fronts

We also give the packet side of the conormality argument here. We
work off the patch collar (`z` never of price as high as `U`),
in polar coordinates. The `Wake` condition measures relative cost
along a single normal:
the increment should be small relative to `u` plus sine distance.
-/

abbrev Sign (s : K) := s = 1 ∨ s = -1

def Wake (U p : ℝ) (base v : K) : Prop :=
  High (U+10*p) v ∨ ∃ r, Low r (K.sin base) ∧ High (r+10*p) v

abbrev front (q s : K) (v : KV 4) := v 0 - q + s * angle v

structure Sheet (U p : ℝ) (q : K) (v : K → KV 4) : Prop where
  path : Arc v
  range : ∀ a ∈ delta, v a ∈ deck
  slow : ∀ a ∈ delta, High 0 (v a - v 0)
  wall : ∀ a ∈ delta, ¬ Price U (z (v a))
  angle_arc : Arc (fun a => angle (v a))
  bearing_arc : Arc (fun a => bearing (v a))
  bearing_slow : ∀ a ∈ delta, High (10*p) ((bearing (v a)).val - (bearing (v 0)).val)
  wake : ∀ a ∈ delta, ∀ s, Sign s →
    Wake U p (front q s (v 0)) (front q s (v a) - front q s (v 0))

theorem l_sin_half {a : K} (h : Low r (K.sin a)) : Low r (K.sin (a/2)) :=
  fun ⟨_,g,p⟩ => h ⟨_,g,p_sin_double p⟩

theorem Wake.ratio {a b c} (h : Wake U p a c) (e : |K.sin b| = |K.sin a|)
    (up : 0 < u) (hu : ExactPrice U u) :
    High (10*p) (c / (u + |K.sin (b/2)|)) := by
  rcases h with h|⟨r,k,h⟩
  · have d : Low U (u + |K.sin (b/2)|) :=
      lower_right up.le (le_add_of_nonneg_right (abs_nonneg _)) hu.low
    zprice [h,d]
  · have a' : Low r |K.sin b| := by rw [e]; zprice [k]
    have b' := l_sin_half (show Low r (K.sin b) by zprice [a'])
    have d : Low r (u + |K.sin (b/2)|) :=
      lower_right (abs_nonneg _) (le_add_of_nonneg_left up.le) (by zprice [b'])
    zprice [h,d]

variable {v : K → KV 4}

theorem Gust.path (g : Gust U p u x) :
    Diamond.FanPath p U (fun _ => u) (fun _ => left x) where
  fan _ _ := g.fan
  du _ _ := by rw [sub_self]; exact .zero
  arc_u := .const u
  arc_x := .const _

namespace Sheet
variable (h : Sheet U p q v)
include h

theorem color_arc (g : Gust U p u x) {n : K → KS2}
    (an : Arc n) (dn : ∀ a ∈ delta, High (10*p) ((n a).val - (n 0).val)) :
    Arc (fun a => color q u x (v a 0, KS3.polar (angle (v a)) (n a))) := by
  have R (d : K) (hd : d = 0 ∨ d = K.pi) :
      Arc (fun a => Diamond.ray u (left x) (v a 0-q)
        (KS3.polar (angle (v a)+d) (n a))) := by
    refine g.path.polar ((h.path.apply 0).sub (.const q)) (h.angle_arc.add (.const d)) an
      ?_ ?_ dn
    · intro a ha
      have w := h.wake a ha (-1) (.inr rfl)
      simp only [front,neg_one_mul,← sub_eq_add_neg] at w
      rw [← sub_sub,← sub_sub (v 0 0-q),sub_sub_sub_cancel_right]
      refine w.ratio ?_ g.u_pos g.scale
      rcases hd with rfl|rfl
      · rw [sub_zero]
      · rw [K.sin_sub_pi,abs_neg]
    · intro a ha
      have w := h.wake a ha 1 (.inl rfl)
      simp only [front,one_mul] at w
      rw [← add_assoc,← add_assoc (v 0 0-q),add_sub_add_right_eq_sub]
      refine w.ratio ?_ g.u_pos g.scale
      rcases hd with rfl|rfl
      · rw [add_zero]
      · rw [K.sin_add_pi,abs_neg]
  have r := R 0 (.inl rfl)
  simp only [add_zero] at r
  simp only [g.scheme, ← polar_plus_pi]
  exact (Arc.const _).smul (r.add (R _ (.inr rfl)))

theorem road : Road 0 (v ∘ Token.val) tokens where
  reg := token_regular h.path 0
  price := by
    rw [thick_tokens]
    exact fun _ ha => deck_price (h.range _ ha)
  slow a ha := by
    rintro b ⟨_,_,e⟩
    have hb : b ∈ tokens := e.mpr ha
    change High 0 (v b.val - v a.val)
    simpa [Token.val] using (h.slow _ hb).sub (h.slow _ ha)

theorem united_arc (g : Gust U p u x) :
    Arc (united q u x ∘ v) := by
  have a : Arc (red q u x ∘ v) :=
    (h.color_arc g h.bearing_arc h.bearing_slow).congr fun t _ => by dsimp only; rw [polar_eye]; rfl
  have n := (tightZ_ksph_neg _).hol_univ h.bearing_arc (fun _ _ => trivial)
  have b : Arc (fun t => red q u x (rev (v t))) :=
    (h.color_arc g n (fun t ht => by
      change High _ (-_ - -_)
      rw [neg_sub_neg, ← neg_sub]
      exact (h.bearing_slow _ ht).neg)).congr fun t _ => by
        dsimp only
        rw [← KS3.polar_inv,polar_eye,← eye_rev]
        have e : (rev (v t)) 0 = v t 0 := by rw [rev_eq]; rfl
        rw [← e]
        rfl
  have f := tightZ_ks3_rotate.comp_univ (tightZ_ks3_inv.comp_univ lens_tight.snd)
  have rv : RegularZ 0 (fun a : Token => (eye (v a.val))⁻¹.rotate) tokens :=
    (f.regularZ le_rfl).comp h.road.reg (fun _ ha => h.range _ ha) h.road.slow
  have kl := r_zmat rv.neg
  have d : Arc (fun t => blue q u x (v t)) := by
    simp_rw [g.swap]
    have e := token_arc (r_mm (r_mm (r_trans kl) (token_regular b _)) kl)
    exact e
  exact a.pair d

theorem packet_arc (g : Gust U p u x) :
    Arc (wavePacket q u x ∘ v) := by
  obtain ⟨a,b,c,R⟩ := g.rigging
  have A {d} (gd : Gust U p u d) :
      RegularZ 0 (fun t : Token => vane q u d (v t.val)) tokens :=
    let r := token_regular (h.united_arc gd) 0
    r_twin r.fst r.snd
  have z := token_arc (h.road.bare_reg (A R.gb) (A R.gc) u)
  exact z.congr fun t ht =>
    ((R.lifted q le_rfl).bare_open g.scale (h.range t ht) (h.wall t ht)).symm

end Sheet

/-! ## Front geometry -/

variable {Y : KV 4} {σ : K}

theorem p_lam (hy : y ∈ deck) : ExactPrice 0 (lam y) :=
  factor_price (deck_price hy)

theorem Sign.price (hs : Sign σ) : Price 0 σ := by
  rcases hs with rfl|rfl <;> zprice []

theorem bearing_shift (e : Low E (radial y)) (d : Price p (Y-y)) :
    Price (p-E) ((bearing Y).val - (bearing y).val) := by
  have k : radial y • ((bearing Y).val - (bearing y).val) =
      (tail Y - tail y) - (radial Y - radial y) • (bearing Y).val := by
    rw [smul_sub,radius_vec, sub_smul,radius_vec]
    abel
  have h : Price p (radial y • ((bearing Y).val - (bearing y).val)) := by
    rw [k]
    have t : Price p (tail Y - tail y) := p_tail d
    zprice [t,p_rad_sub d,p_sph (bearing Y)]
  zprice [h,e]

theorem radial_linear (e : Low E (radial y)) (d : Price p (Y-y)) :
    Price (2*p-E) (radial Y - radial y - (bearing y).val ⬝ᵥ tail (Y-y)) := by
  have h : Price (2*p) ((2*radial y) * (radial Y - radial y - (bearing y).val ⬝ᵥ tail (Y-y))) := by
    convert (show Price (2*p) ((tail (Y-y) ⬝ᵥ tail (Y-y)) - (radial Y - radial y)^2)
      by zprice [p_tail d,p_rad_sub d]) using 1
    rw [mul_sub,mul_assoc 2 _ (_ ⬝ᵥ _), ← smul_eq_mul (radial y) (_ ⬝ᵥ _),
        ← smul_dotProduct,radius_vec,show tail (Y-y) = tail Y - tail y by rfl]
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (tail Y) (tail y)]
    simp only [radial,← krad_sq]
    ring
  zprice [h,e]

theorem lam_formula (y) : lam y = 2 / (1 + radial y ^ 2) := by
  rw [radial,krad_sq]
  rfl

theorem angular_sine (y Y) :
    K.sin (angle Y-angle y) - lam y * (radial Y - radial y) =
      -(lam y * lam Y * radial Y) / 2 * (radial Y - radial y)^2 := by
  rw [K.sin_sub,sin_angle,sin_angle,cos_angle,cos_angle]
  simp only [show ∀ x, z x = lam x - 1 from fun _ => rfl, lam_formula]
  field_simp
  ring

def normal (σ : K) (y : KV 4) := put 1 ((σ * lam y) • (bearing y).val)

theorem dot_put (a : K) (b : KV 3) (v : KV 4) :
    put a b ⬝ᵥ v = a * v 0 + b ⬝ᵥ tail v := by
  rw [dotProduct,Fin.sum_univ_succ]
  simp [put,dotProduct,tail]

theorem front_linear (hy : y ∈ deck) (e : Low E (radial y))
    (d : Price p (Y-y)) (hp : 0 < p) (hs : Sign σ) (q) :
    Price (2*p-E) (front q σ Y - front q σ y - normal σ y ⬝ᵥ (Y-y)) := by
  have hY := deck_close hy ⟨_,hp,d⟩
  have e0 : 0 ≤ E := by zprice [e,(deck_price hy).krad]
  have a : Price (3*p) (angle Y-angle y-K.sin (angle Y-angle y)) := by
    rw [← price_abs_iff]
    exact (show Price (3*p) (|angle Y-angle y|^3 / 6) by zprice [p_angle_sub hy d]).of_le
      (abs_nonneg _) (K.abs_sub_sin_le _)
  have b : Price (2*p) (K.sin (angle Y-angle y)-lam y*(radial Y-radial y)) := by
    rw [angular_sine]
    have t : Price 0 (radial Y) := (deck_price hY).krad
    zprice [p_lam hy,p_lam hY,t,p_rad_sub d]
  rw [normal,dot_put,smul_dotProduct,smul_eq_mul,front,front,Pi.sub_apply]
  convert (show Price (2*p-E) (σ * ((angle Y-angle y-K.sin (angle Y-angle y)) +
      (K.sin (angle Y-angle y)-lam y*(radial Y-radial y)) +
      lam y * (radial Y-radial y-(bearing y).val ⬝ᵥ tail (Y-y))))
      by zprice [a,b,e0,hp,radial_linear e d,p_lam hy,hs.price]) using 1
  ring

theorem normal_iso (y) (hs : Sign σ) :
    normal σ y ⬝ᵥ raised y (normal σ y) = 0 := by
  rw [raised_eq,normal,dot_put,Collar.put_zero,Collar.put_zero,Collar.tail_put,
      Collar.tail_put,smul_dotProduct,dotProduct_smul,dotProduct_smul,(bearing y).property]
  simp only [smul_eq_mul]
  have h := (lam_pos y).ne'
  rcases hs with rfl|rfl <;> field_simp <;> ring

theorem normal_price (hy : y ∈ deck) (hs : Sign σ) : Price 0 (normal σ y) :=
  p_cons Price.one (by zprice [p_lam hy,p_sph (bearing y),hs.price])

namespace Outer

abbrev crossing (U : ℝ) := 0.99996*U

theorem select (o : Outer U E Z p y) (q) :
    ∃ σ, Sign σ ∧ Low (crossing U) (K.sin (front q (-σ) y)) := by
  have b : Low (crossing U) (K.sin (angle y)) := by
    rw [sin_angle]
    change Low (0.99996*U) _
    zprice [o.rad,p_lam o.hy,o.hE]
  have c : Low (crossing U) (K.cos (angle y)) := by
    rw [cos_angle]
    unfold crossing
    zprice [o.wall,o.hZ,o.large]
  have t : Low 0 (K.sin (angle y)) ∨ Low 0 (K.cos (angle y)) := by
    by_contra! h
    have n : High 0 ((K.sin (angle y))^2 + (K.cos (angle y))^2) := by zprice [h.1,h.2]
    rw [K.sin_sq_add_cos_sq] at n
    zprice [n]
  have d : Low (crossing U) (K.sin (2*angle y)) := by
    rw [K.sin_two_mul]
    rcases t with h|h <;> zprice [h,b,c]
  by_contra! h
  have e : High (crossing U) (K.sin (front q (-1) y)) := not_not.mp (h _ (.inl rfl))
  have f : High (crossing U) (K.sin (front q (- -1) y)) := not_not.mp (h _ (.inr rfl))
  apply d
  rw [show 2*angle y = front q (- -1) y - front q (-1) y by unfold front; ring, K.sin_sub]
  zprice [e,f]

end Outer

/-! To check sliding conditions away from a crossing of fronts:
one of the two sine distances is large, so increments only have to
be pulse-small in the other direction. -/

structure Lee (U p T : ℝ) (y : KV 4) (q σ : K) : Prop where
  p₀ : 0 < p
  t₀ : 0 ≤ T
  tU : T < U
  here : y ∈ deck
  center : Low T (radial y)
  wall : Low T (z y)
  far : Low T (K.sin (front q (-σ) y))
  sign : Sign σ

def OnLee (U p T : ℝ) (y : KV 4) (q σ : K) (Y : KV 4) : Prop :=
  High (T+10*p) (Y-y) ∧ High (U+10*p) (front q σ Y-front q σ y)

theorem front_near (hy : y ∈ deck) (hs : Sign σ) (q) (d : Price r (Y-y)) :
    Price r (front q σ Y-front q σ y) := by
  rw [front,front,add_sub_add_comm,sub_sub_sub_cancel_right,← mul_sub]
  have h : Price r (Y 0 - y 0) := d 0
  zprice [h,p_angle_sub hy d,hs.price]

variable [KPolarAPI]

theorem arcs {v : K → KV 4} {E : ℝ} (h : Arc v)
    (hy : ∀ t ∈ delta, v t ∈ deck)
    (e : ∀ t ∈ delta, ExactPrice E (radial (v t))) :
    Arc (fun t => angle (v t)) ∧ Arc (fun t => bearing (v t)) := by
  have r i hi : ExactPrice E (tail (v i)) := exactPrice_krad_iff.mp (e i hi)
  have k : Arc (fun i => tail (v i)) := fun j => h.apply j.succ
  have a : Arc (fun i => eye (v i)) :=
    lens_tight.snd.hol h (fun _ hi => subset_kThick (hy _ hi))
  refine ⟨KPolarAPI.chi a (p := E) ?_, k.toSph r⟩
  intro i hi
  rw [xyz_eye]
  zprice [r i hi,p_lam (hy i hi)]

theorem Sign.neg (hs : Sign σ) : Sign (-σ) :=
  hs.elim (fun h => .inr (by rw [h])) (fun h => .inl (by rw [h,neg_neg]))

variable {T : ℝ}

theorem Lee.deck_mem (l : Lee U p T y q σ) (h : OnLee U p T y q σ Y) : Y ∈ deck :=
  deck_close l.here (by zprice [l.t₀,l.p₀,h.1])

theorem Lee.low_z (l : Lee U p T y q σ) (h : OnLee U p T y q σ Y) :
    Low T (z Y) := by
  zprice [l.wall,p_z_sub l.here h.1.price,l.p₀]

theorem Lee.jog (l : Lee U p T y q σ) (h : OnLee U p T y q σ Y)
    {V} (d : High (U+10*p) (V-Y)) : OnLee U p T y q σ V := by
  have hd : High (U+10*p) (front q σ V-front q σ Y) :=
    let ⟨_,k,g⟩ := d
    ⟨_,k,front_near (l.deck_mem h) l.sign q g⟩
  constructor
  · rw [← sub_add_sub_cancel V Y y]
    zprice [d,l.tU,h.1]
  · simpa using hd.add h.2

theorem Lee.toSheet (l : Lee U p T y q σ) (hv : Arc v)
    (h : ∀ a ∈ delta, OnLee U p T y q σ (v a)) : Sheet U p q v := by
  have e₀ := h _ zero_mem_delta
  have m := fun a ha => l.deck_mem (h a ha)
  obtain ⟨E,e⟩ := exists_exact l.center.ne_zero
  have lt : E ≤ T := by zprice [l.center,e]
  obtain ⟨a,b⟩ := arcs (E := E) hv m
    (fun i hi => by zprice [lt,e,p_rad_sub (h i hi).1.price,l.p₀])
  have drift (i) (hi : i ∈ delta) : High (T+10*p) (v i - v 0) := by
    simpa using (h i hi).1.sub e₀.1
  refine ⟨hv,m,fun i hi => by zprice [drift i hi,l.t₀,l.p₀],?_,a,b,?_,?_⟩
  · intro i hi k
    zprice [k,l.low_z (h i hi),l.tU]
  · have sn (i) (hi : i ∈ delta) :
        High (10*p) ((bearing (v i)).val - (bearing y).val) := by
      obtain ⟨_,k,d⟩ := (h i hi).1
      zprice [bearing_shift l.center d,k]
    exact fun i hi => by simpa using (sn i hi).sub (sn _ zero_mem_delta)
  · intro i hi s hs
    have k : s = σ ∨ s = -σ := by
      rcases l.sign with rfl|rfl
      · exact hs
      · rwa [neg_neg,or_comm]
    rcases k with rfl|rfl
    · exact .inl (by simpa using (h i hi).2.sub e₀.2)
    obtain ⟨_,k,d⟩ := drift i hi
    exact .inr ⟨T,by zprice [l.far,l.p₀,(front_near l.here hs q e₀.1.price).sin_sub],
      _,k,front_near (l.deck_mem e₀) hs q d⟩

namespace Outer

theorem glide_lee (o : Outer U E Z p y) (q) (hσ : Sign σ) (hs : Price 0 s)
    (hd : Price 0 d) (k : normal σ y ⬝ᵥ d = 0) (ht : t ∈ delta) :
    OnLee U p (crossing U) y q σ (glide U p y s d t) := by
  have a := o.glide_d hs hd ht
  have b : 0 < reach U := by unfold reach; linarith [o.large]
  have c := front_linear o.hy o.rad.low a b hσ q
  have e : normal σ y ⬝ᵥ (glide U p y s d t-y) = pulseScale U p * s := by
    rw [glide,pivot,add_assoc,add_sub_cancel_left,dotProduct_add,dotProduct_smul,
      k,smul_zero,add_zero,← up_slide,dotProduct_smul,up_dot,normal, Collar.put_zero]
    simp
  rw [e] at c
  unfold reach at a c
  exact ⟨⟨_,by unfold crossing; linarith [o.pos,o.gap], a⟩,
    by zprice [c,scale_price (U := U) (p := p),hs,o.pos,o.hE,o.gap]⟩

theorem jetway (o : Outer U E Z p y) (q) : ∃ k, Jetway U E Z p y k q := by
  obtain ⟨σ,hs,f⟩ := o.select q
  have l : Lee U p (crossing U) y q σ :=
    ⟨o.pos,by unfold crossing; linarith [o.large],by unfold crossing; linarith [o.large],
      o.hy,o.rad.low.mono o.hE,o.wall.low.mono (by unfold crossing; linarith [o.hZ,o.large]),f,hs⟩
  refine ⟨normal σ y,o,rfl,normal_price o.hy hs,normal_iso y hs,?_⟩
  intro u x g s d ps pd k
  have h : Arc (glide U p y s d) :=
    (Arc.const _).add (((Arc.const _).mul .id).smul (.const _))
  have w := l.toSheet h (fun _ => o.glide_lee q hs ps pd k)
  exact ⟨w.united_arc g,w.packet_arc g⟩

theorem null (o : Outer U E Z p y) (q) (g : PulseGood U p u x) :
    NullPlane (wavePacket q u x) y U p (charge U E Z) :=
  let ⟨_,j⟩ := o.jetway q
  j.plane g

end Outer

/-! ## Polar arcs and holomorphic neighborhoods of the packet -/

/-- Conormal domain for the packet. The point of `wide` is to allow
ordinary coordinate derivatives of the packet. -/
structure Passage (q u : K) (x : Rad) (v : K → KV 4) (S : Set (KV 4)) : Prop where
  wide : WideZ S
  path : Arc v
  tube : Set.MapsTo v delta kTube
  through : Set.MapsTo v delta S
  deck : S ⊆ Mist.deck
  span : ∃ y ∈ Mist.deck, S ⊆ kBall 0 y
  interior : ∃ r, ∀ y ∈ S, ExactPrice r (z y)
  hol : Hol (wavePacket q u x) S

theorem Lee.passage (l : Lee U p T y q σ) (g : Gust U p u x) (hv : Arc v)
    (ht : Set.MapsTo v delta kTube)
    (m : ∀ a ∈ delta, OnLee U p T y q σ (v a)) :
    Passage q u x v {Y | OnLee U p T y q σ Y} where
  wide := ⟨_,fun _ h _ => l.jog h⟩
  path := hv
  tube := ht
  through _ ha := m _ ha
  deck _ h := l.deck_mem h
  span := ⟨_,l.here,fun _ h => h.1.mono (by linarith [l.t₀,l.p₀])⟩
  interior := by
    obtain ⟨r,e⟩ := exists_exact l.wall.ne_zero
    refine ⟨r, fun v h => ?_⟩
    have d := p_z_sub l.here h.1.price
    zprice [d,l.wall,l.p₀,e]
  hol _ h m' := (l.toSheet h (fun _ ha => m' ha)).packet_arc g

theorem p_lat {r} (h : r ∈ latitudes) : Price 0 r :=
  Price.pi_const.of_le h.1 (h.2.trans K.pi_div_two_mem_Icc.2)

theorem near_polarTip (hp : 0 ≤ p)
    {t t' r r'} {n n' : KS2}
    (h : r ∈ latitudes)
    (dt : High p (t'-t)) (dr : High p (r'-r)) (dn : High p (n'.val-n.val)) :
    High p (polarTip t' r' n' - polarTip t r n) := by
  have v : (r' • n'.val) ∈ kBall p (r • n.val) := by
    change High p (_-_)
    rw [← sub_add_sub_cancel _ (r • n'.val), ← sub_smul, ← smul_sub]
    zprice [dr,dn,p_lat h,p_sph n']
  have k : KS3.polar r' n' ∈ kBall p (KS3.polar r n) := by
    rw [KS3.polar_exp,KS3.polar_exp]
    exact (KPolarAPI.tightZ_exp (r • n.val)).mapsTo hp _ (by simp) v
  have z : (t',KS3.polar r' n') ∈ kBall p (t,KS3.polar r n) := mem_kBall_prod.mpr ⟨dt,k⟩
  exact tightZ_kesu_stereo.mapsTo hp _ (polar_half h t n) z

theorem polar_passage (g : PulseGood U p u x)
    {t r : K → K} {n : K → KS2} (hs : Sign σ)
    (ht : Arc t) (hr : Arc r) (hn : Arc (fun a => (n a).val))
    (range : ∀ a ∈ delta, r a ∈ latitudes)
    (near : ∀ a ∈ delta, High (10^6*p) ((n a).val - (n 0).val))
    (slow : ∀ a ∈ delta, High (10^6*p) (r a - r 0))
    (normal : ∀ a ∈ delta, High (pulseCost U p) ((t a+σ*r a) - (t 0+σ*r 0)))
    (radius : Low (100*p) (K.sin (r 0)))
    (wall : Low (100*p) (K.cos (r 0)))
    (other : Low (100*p) (K.sin (t 0-q-σ*r 0))) :
    ∃ S, Passage q u x (fun a => polarTip (t a) (r a) (n a)) S := by
  let v a := polarTip (t a) (r a) (n a)
  have a i hi : angle (v i) = r i := tip_angle (range i hi) ..
  have m i hi : v i ∈ kTube := tip_tube (range i hi) ..
  have hv : Arc v :=
    tightZ_kesu_stereo.hol (ht.pair (KPolarAPI.polar hr hn
      (fun i hi => (p_lat (range i hi)).sub (p_lat (range _ zero_mem_delta)))))
      (fun _ h => subset_kThick (polar_half (range _ h) ..))
  have d := zero_mem_delta
  have y := subset_kThick (r := 0) (m _ d)
  have b i : v i 0 = t i := rfl
  have l : Lee U p (100*p) (v 0) q σ := by
    refine ⟨g.pos,by linarith [g.pos],by linarith [g.gap,g.pos], y, ?_, ?_, ?_, hs⟩
    · rw [← a 0 d,sin_angle] at radius
      zprice [radius,p_lam y]
    · rwa [← cos_angle,a _ d]
    · rwa [front,b,a _ d,neg_mul,← sub_eq_add_neg]
  refine ⟨_, l.passage (v := v) (gust g) hv (fun _ hi => m _ hi) ?_⟩
  intro i hi
  have k := normal i hi
  rw [add_sub_add_comm, ← mul_sub] at k
  unfold pulseCost at k
  have dt : High (10^6*p) (t i - t 0) := by
    zprice [k,slow i hi,g.gap,g.pos,hs.price]
  constructor
  · exact (near_polarTip (by linarith [g.pos]) (range _ d) dt
      (slow i hi) (near i hi)).mono (by linarith [g.pos])
  · rw [front,front,b,b,a _ d,a _ hi,add_sub_add_comm,sub_sub_sub_cancel_right,← mul_sub]
    exact k.mono (by linarith [g.pos])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist
