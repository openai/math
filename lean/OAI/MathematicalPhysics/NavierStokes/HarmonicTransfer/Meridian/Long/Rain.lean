module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Gauge

/-!
# Hamiltonian perturbation

Lift both stream errors to the cover, cutting off in the fuse region.
Freeze the secondary term toward corner reference values.
The return, with the stream dynamics before the model step,
retains the positive cone property and the escape estimates.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long

open Analysis.AsymptoticField Disk Set Filter
open scoped FastCol Topology

variable [Scale]

/-! ## Perturbed dynamics on the cover -/

def day := Icc (0 : 𝓡) 1
lemma day_l : 0 ∈ day := left_mem_Icc.mpr zero_le_one
lemma day_r : 1 ∈ day := right_mem_Icc.mpr zero_le_one

lemma day_limited {t} (ht : t ∈ day) : Limited t := by ptrop [ht.1, ht.2]

structure Rain (p : Pillow) (τ ε : 𝓡) (f : Frame) (N : 𝓡) : Prop where
  good : p.Good
  gauge : Gauge p τ ε
  eps : Fat ε
  principal : AvReg (Function.uncurry f.E)
  secondary : AvReg (Function.uncurry f.J)
  taper {t} : t ∈ day → ∀ y ∈ disk, Taper (f.E t) y ε (p.nick y)
  fast : clogN ^ 5 ≼ₐ N ^ 6

section
variable (p : Pillow) (f : Frame) (N : 𝓡)

def pad (i : Corner) (t) := f.J t (p.seed i) * (p.J⁻¹ / N ^ 2)

/-- Perturbing stream on the cover: interpolate to the frozen secondary value. -/
def dropH (t : 𝓡) (x) :=
  pad p f N (reach x) t + shade x * (f.stream N t (p.proj x) * p.J⁻¹ - pad p f N (reach x) t)

def drops (t) := ham (dropH p f N t)
end

private abbrev strip := {t : 𝓡 | Limited t} ×ˢ (univ : Set Plane)

namespace Rain

variable {p : Pillow} {τ ε N : 𝓡} {f : Frame} {t : 𝓡} {x : Plane}
variable (h : Rain p τ ε f N)

private lemma choose {i} (e : ¬Clear x → reach x = i) :
    dropH p f N t x = pad p f N i t +
      shade x * (f.stream N t (p.proj x) * p.J⁻¹ - pad p f N i t) := by
  unfold dropH
  by_cases a : Clear x
  · rw [shade_one (by ptrop [(clear_safe a).low, fuse_pos]), one_mul, one_mul,
      add_sub_cancel, add_sub_cancel]
  · rw [e a]

private lemma reached {i} (k : gap i x < 3 / 8) : ¬ Clear x → reach x = i :=
  (off_site i x).reach (by rw [sub_sub_cancel]; exact k)

include h

private lemma stream_av : AvReg (Function.uncurry (f.stream N)) := by
  unfold Function.uncurry Frame.stream; simp only [div_eq_mul_inv]
  have s := ((av_q.comp AvReg.id.snd).pow 3).mul h.principal
  exact s.add (h.secondary.mul (.const (by ptrop [h.fast])))

private lemma regH : RegularOn (Function.uncurry (dropH p f N)) strip := by
  have o : OpenRep {t : 𝓡 | Limited t} := aopen_limited.openRep (fun _ => id)
  refine slot_reg (o.prod .univ) RegularOn.id.snd.ni fun i => ?_
  let j (z : 𝓡 × Plane) := pad p f N i z.1
  have a : RegularOn j strip :=
    (h.secondary.regOn.comp (RegularOn.id.fst.prod (.const _))
      (fun _ e => Limited.prod e.1 (h.good.seed_limited i))).mul (.const _)

  let X := {t : 𝓡 | Limited t} ×ˢ {x | ¬ Center x}
  let Y := {t : 𝓡 | Limited t} ×ˢ {x | 2 * fuse < weight x}
  let u z := j z + shade z.2 * (f.stream N z.1 (p.proj z.2) * p.J⁻¹ - j z)
  have b : RegularOn u X := by
    have a' : RegularOn j X := a.mono (prod_mono_right (subset_univ _))
    refine a'.add ((shade_regular.comp RegularOn.id.snd (mapsTo_univ ..)).mul
      (((h.stream_av.regOn.comp (RegularOn.id.fst.prod
        (h.good.reg.comp RegularOn.id.snd fun _ e => e.2)) ?_).mul (.const _)).sub a'))
    rintro z ⟨l, c⟩
    have := h.good.inside (fun d => c d.center)
    exact Limited.prod l (by ptrop [this])
  have c : RegularOn u Y := (a.mono (prod_mono_right (subset_univ _))).congr fun _ e => by
    unfold u; rw [shade_zero (le_of_lt e.2), zero_mul, add_zero]

  refine ((b.union c (o.prod noncenter_open) (o.prod
    ((OpenRep.Ioi _).preimage weight_regular.ni))).mono ?_).congr fun _ e => choose (reached e.2)
  intro z e
  rcases le_or_gt (weight z.2) (2 * fuse) with k | k
  · exact .inl ⟨e.1.1, (low_hot k).pclear.not_center⟩
  · exact .inr ⟨e.1.1, k⟩

lemma reg : RegularOn (Function.uncurry (drops p f N)) (day ×ˢ univ) :=
  (regularOn_ham_right h.regH (aopen_limited.isOpen.prod isOpen_univ)).mono
    fun _ hz => ⟨day_limited hz.1, hz.2⟩

omit h in
private lemma slice {F : 𝓡 → Plane → 𝓡} (hF : RegularOn (Function.uncurry F) strip)
    (ht : t ∈ day) : RegularAt (F t) x :=
  (hF.comp (S := univ) ((RegularOn.const t).prod .id) (fun _ _ => ⟨day_limited ht, trivial⟩)
    ).regAt univ_mem

omit h in
private lemma slice_av {F : 𝓡 → Plane → 𝓡} (hF : AvReg (Function.uncurry F))
    (ht : t ∈ day) : AvReg (F t) :=
  fun _ hx => ((AvRegAt.const (day_limited ht)).prod (.id hx)).after (g := Function.uncurry F) hF

lemma div (ht : t ∈ day) (x) : div2 (drops p f N t) x = 0 :=
  div2_ham (slice h.regH ht)

lemma orbital {y} (o : Orb x y) : dropH p f N t x = dropH p f N t y := by
  have e : shade y = shade x := by unfold shade wick; rw [o.weight_eq]
  rw [choose o.reach, dropH, e, o.map h.good.toLocal]

lemma odd (t) (x) : drops p f N t (-x) = -drops p f N t x :=
  ham_neg (fun _ => h.orbital (.inr (by simpa using deck_zero))) _

lemma periodic (t) : LatticePeriodic (drops p f N t) := by
  intro d hd x
  have e (x) : dropH p f N t (x + d) = dropH p f N t x :=
    h.orbital (.inl (by simpa))
  unfold drops ham
  rw [← fderiv_comp_add_right, funext e]

lemma intertwine (hx : Safe x) (ht : t ∈ day) :
    fderiv 𝓡 p.proj x (drops p f N t x) = ham (f.stream N t) (p.proj x) := by
  have lo : weight x < fuse := by ptrop [hx.low, fuse_pos]
  have e : dropH p f N t =ᶠ[𝓝 x] fun y => f.stream N t (p.proj y) / p.J := by
    filter_upwards [weight_continuous.continuousAt.eventually (gt_mem_nhds lo)] with y b
    rw [div_eq_mul_inv, dropH, shade_one b.le, one_mul, add_sub_cancel]
  have hl : Limited (p.proj x) := by ptrop [h.good.inside hx.hot.not_deck]
  unfold drops ham
  rw [e.fderiv_eq]
  exact ham_pull_div (slice_av h.stream_av ht hl).vjet.reg.diff
    (h.good.jet hx.pclear).reg.diff (h.good.area hx.pclear.not_center) h.good.J_pos.ne'

/-! ## The local price estimates -/

omit h in
private lemma freeze (p f N t) (hi : 2 * fuse < weight x) :
    ∃ c, dropH p f N t =ᶠ[𝓝 x] fun _ => c := by
  obtain ⟨i, c, s, r⟩ := slot x
  refine ⟨pad p f N i t, ?_⟩
  filter_upwards [site_nhds r, weight_continuous.continuousAt.eventually (lt_mem_nhds hi)]
    with y a b
  rw [choose (s.reach a), shade_zero b.le, zero_mul, add_zero]

variable {i : Corner} {s d g : 𝓡}

/-- Stream minus principal germ consists of the (cut, frozen) secondary
term; it fits the slot scale at secondary cost. -/
private lemma remainder (ht : t ∈ day) (r : Readout p x i s d g) :
    AO s (fun y => dropH p f N t y - p.tab fuse⁻¹ y * f.E t (p.proj y)) x (d / N ^ 2) := by
  have a := slice_av h.secondary ht
  obtain ⟨f', v⟩ := slot_av (a r.p_lim) (a (h.good.seed_limited i)).limited r.d_lim r.touch
  have j := ((f'.comp r.proj_jet.map).sub (.const _)).vjet v
  have k : cmag (p.J⁻¹ / N ^ 2) ≼ₐ (N ^ 2)⁻¹ := by ptrop [h.good.J_fat]
  have u := (((wick_jet r.weight_jet fuse⁻¹).mul j).mul (.const k)).offset
  refine (((VJetOffset.const (pad p f N i t)).add u).mono (by ptrop)).congr ?_

  obtain ⟨c, w, t, _⟩ := r.slot
  filter_upwards [site_nhds t] with y z
  rw [choose (w.reach z)]
  unfold Frame.stream pad Pillow.tab shade
  ring

lemma estimates (ht : t ∈ day) (x) :
    PolyJet (drops p f N t) x ∧ (cmag x < 1 → Paid (dropH p f N t) x τ) := by
  have tp := h.gauge.fat.pos
  rcases le_or_gt (weight x) (2 * fuse) with a | k
  swap
  · obtain ⟨c, e⟩ := freeze p f N t k
    constructor
    · refine (VJetOffset.const (0 : Plane)).congr ?_
      filter_upwards [e.eventuallyEq_nhds] with y v
      rw [drops, ham, v.fderiv_eq]
      simp
    · exact fun _ _ _ _ _ => (Bill.const _ (by positivity)).congr e
  have hot := low_hot a
  obtain ⟨i, s, d, g, r⟩ := h.good.readout hot.below.le
  have R := h.remainder ht r
  have j := r.tab h.good fuse⁻¹
  have e := (slice_av h.principal ht r.p_lim).vjet
  have base := j.mul (e.comp r.projection.map)

  constructor
  · have j : AO s (dropH p f N t) x 1 := by
      simpa only [sub_add_cancel] using
        (R.mono (B := 1) (by ptrop [r.d_lim, h.fast])).add
          (base.offset.mono (by ptrop [r.g_lim]))
    have k := (jet_ham j r.radius.ne').ball_promote .poly
    refine ((k.mono (B := 1) (by ptrop [r.poly])).mono_set ?_).offset
    exact fun _ hv => VScale.le.trans (v := .poly) hv r.poly
  · intro hx u v hu hv
    have tp' := h.taper ht _ (h.good.inside hot.not_deck).le
    have b := (tp'.bill r.proj_jet.reg e.reg j.reg h.eps.pos.le u v).mono
      (h.gauge.charge _ _ hu hv _ (by ptrop [one_fuse]) x hx hot)
    rw [show τ / 2 = τ / 4 + τ / 4 by ring]
    refine (Bill.add ?_ b R.reg base.reg).congr
      (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
    have q := hu.der r.radius R
    have q' := hv.der r.radius q.offset
    have w := hv.der r.radius r.weight_jet.offset
    have ta := h.gauge.fat.unit
    exact ⟨by ptrop [q.eval, w.eval, tp, ta, h.fast, r.radius, r.tiny],
      by ptrop [q'.eval, tp, ta, h.fast, r.radius, r.tiny]⟩

/-- Bounds propagated around the torus. -/
lemma rates (ht : t ∈ day) (x) :
    |fderiv 𝓡 weight x (drops p f N t x)| ≤ τ ∧
      ∀ v, cmag (fderiv 𝓡 (drops p f N t) x v) ≤ τ / weight x * cmag v := by
  obtain ⟨k, hk, hx⟩ := deck_reduce x
  have e := (h.estimates ht _).2 (hx.trans_lt (by norm_num))
  rw [← sub_add_cancel x k, h.periodic _ _ hk, weight_periodic _ hk,
    ← fderiv_comp_add_right, funext (weight_periodic _ hk),
    ← fderiv_comp_add_right (f := drops p f N t), funext (h.periodic _ _ hk)]
  exact ⟨e.weight_rate, e.rate (slice h.regH ht)⟩

lemma wind :
    Wind (drops p f N) 1 τ := by
  have ht := h.gauge.fat
  refine Wind.make h.reg Disk.fat_one ht ?_ (fun _ _ => h.odd _) (fun _ h' => h.div h')
  exact fun _ h' x v => ((h.rates h' x).2 v).trans
    (mul_le_mul_of_nonneg_right (div_le_self ht.pos.le (one_weight x)) (cmag_nonneg _))

end Rain

/-! ## Return estimates -/

/-- Precede coast by a short perturbing flow. -/
def sprinkle (p : Pillow) (f : Frame) (N t : 𝓡) :=
  cflow (drops p f N) 0 t

def land (p : Pillow) (f : Frame) (N) :=
  coast ∘ sprinkle p f N 1

namespace Rain

variable {p : Pillow} {τ ε N : 𝓡} {f : Frame} {x : Plane} {t : 𝓡}
variable (h : Rain p τ ε f N)

include h

lemma regular_sprinkle (ht : t ∈ day) : Regular (sprinkle p f N t) :=
  h.wind.end_regular day_l ht

lemma change_le (ht : t ∈ day) (x) : |weight (sprinkle p f N t x) - weight x| ≤ τ := by
  obtain ⟨s, hs, e⟩ := h.wind.scalar_shift day_l ht weight_regular x
  exact e.trans ((mul_le_mul (Wind.length day_l ht) (h.rates hs _).1
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

lemma change (ht : t ∈ day) (x) : Limited (weight (sprinkle p f N t x) - weight x) := by
  ptrop [h.change_le ht x, h.gauge.fat.2.1]

private lemma cost_compare (ht : t ∈ day) (x) :
    τ / weight (sprinkle p f N t x) ≤ 2 * τ / weight (sprinkle p f N 1 x) := by
  rw [div_le_div_iff₀ (weight_pos _) (weight_pos _), mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.gauge.fat.pos.le
  have h₁ := (abs_le.mp (h.change_le day_r x)).2
  have h₂ := (abs_le.mp (h.change_le ht x)).1
  linarith only [h₁, h₂, h.gauge.small, one_weight x]

private lemma tangent (ht : t ∈ day) (x d) :
    cmag (fderiv 𝓡 (sprinkle p f N t) x d) ≤ 2 * cmag d := by
  refine (h.wind.tangent_bound day_l ht x d).trans
    (mul_le_mul_of_nonneg_right ?_ (cmag_nonneg _))
  rw [one_mul]
  have h₁ := cexp_tangent h.gauge.fat.limited.exp_ok ExpOK.zero
  rw [cexp_zero] at h₁
  have h₂ : 0 ≤ 1 / 2 - τ := sub_nonneg.mpr (h.gauge.small.trans (by norm_num))
  linear_combination 2 * h₁ + 2 * mul_nonneg (cexp_nonneg τ) h₂

private lemma tangent_shift (x d) :
    cmag (fderiv 𝓡 (sprinkle p f N 1) x d - d) ≤ 4 * τ / weight (sprinkle p f N 1 x) * cmag d := by
  obtain ⟨t, ht, e⟩ := h.wind.tangent_shift day_l day_r x d
  rw [sub_zero, abs_one, one_mul] at e
  refine (e.trans ((h.rates ht _).2 _)).trans ?_
  exact (mul_le_mul (h.cost_compare ht x) (h.tangent ht _ _) (cmag_nonneg _)
    (div_nonneg (mul_nonneg zero_le_two h.gauge.fat.pos.le)
      (weight_pos _).le)).trans_eq (by ring)

private lemma diag_shift (x d) :
    cmag (jacD (sprinkle p f N 1) x d - d) ≤ 16 * τ / weight (sprinkle p f N 1 x) * cmag d := by
  have he := diag_cmag (fderiv 𝓡 (sprinkle p f N 1) x (world d) - world d)
  rw [map_sub, diag_world] at he
  exact he.trans ((mul_le_mul_of_nonneg_left
    ((h.tangent_shift x _).trans (mul_le_mul_of_nonneg_left (world_cmag d)
      (div_nonneg (mul_nonneg (by norm_num) h.gauge.fat.pos.le) (weight_pos _).le)))
    zero_le_two).trans_eq (by ring))

/-- One-step derivative comparison in the positive frame. -/
private lemma perturb (x d) :
    cmag (jacD (land p f N) x d - jacD coast (sprinkle p f N 1 x) d) ≤
      (toll τ / 2) / weight (sprinkle p f N 1 x) * cmag d := by
  rw [land, jacD_comp (coast_return.reg.regAt univ_mem).diff
    ((h.regular_sprinkle day_r).regAt univ_mem).diff, ← map_sub]

  exact ((coast_return.sun _).upper _).trans ((mul_le_mul_of_nonneg_left (h.diag_shift x d)
    rate_factor.pos.le).trans_eq (by unfold toll; ring))

private lemma weigh (x) : (weight x)⁻¹ ≼ₐ (weight (sprinkle p f N 1 x))⁻¹ ∧
    (weight (sprinkle p f N 1 x))⁻¹ ≼ₐ (weight x)⁻¹ := by
  have y := one_weight (sprinkle p f N 1 x)
  constructor <;> ptrop [one_weight x, y, h.change day_r x]

private lemma cost_fat : Fat (toll τ / 2) :=
  (((fat_num 32).mul rate_factor).mul h.gauge.fat).div fat_two

omit h in
private lemma glow {a b : Plane} {w σ g : 𝓡} (hw : 0 < w) (hs : Fat (σ / 2))
    (ha : σ ≤ w * min a.1 a.2) (he : cmag (b - a) ≤ (σ / 2) / w) (hg : g ≼ₐ w⁻¹) :
    Bright b g := by
  have ha' := le_min_iff.mp ((div_le_iff₀' hw).mpr ha)
  rw [cmag_plane, max_le_iff, abs_le, abs_le, Prod.fst_sub, Prod.snd_sub] at he
  have hx : (σ / 2) / w ≤ b.1 := by linear_combination ha'.1 + he.1.1
  have hy : (σ / 2) / w ≤ b.2 := by linear_combination ha'.2 + he.2.1

  have hp := div_pos hs.pos hw
  exact ⟨hp.trans_le hx, hp.trans_le hy,
    by ptrop [hp, hx, hg, hs.unit], by ptrop [hp, hy, hg, hs.unit]⟩

private lemma bright (x d) (hd : Axis d) :
    Bright (jacD (land p f N) x d) (weight x)⁻¹ := by
  by_cases hot : Hot x
  · have hl := h.gauge.light _ (hot.transfer (h.change day_r x)) d hd
    have k := h.perturb x d
    rw [hd.unit, mul_one] at k
    exact glow (weight_pos _) h.cost_fat hl k (h.weigh x).1
  · have hi : 2 * fuse < weight x := lt_of_not_ge fun he => hot (low_hot he)
    have e : land p f N =ᶠ[𝓝 x] coast := by
      filter_upwards [weight_continuous.continuousAt.eventually (lt_mem_nhds hi)] with y hy
      refine congrArg coast (h.wind.fixed day_l day_r (fun t _ => ?_))
      obtain ⟨c, e⟩ := freeze p f N t hy
      simp [drops, ham, e.fderiv_eq]
    rw [jacD_apply, e.fderiv_eq]
    exact (coast_return.sun x).bright _ hd

lemma sun (x) : Sunlit (jacD (land p f N) x) (weight x) 1.000001 := by
  let y := sprinkle p f N 1 x
  refine ⟨h.bright x, fun d => ?_, fun d => ?_⟩
  · rw [← sub_add_sub_cancel _ (jacD coast (sprinkle p f N 1 x) d) d]
    ptrop [h.perturb x d, h.cost_fat.2.1, (coast_return.sun (sprinkle p f N 1 x)).shift d,
      (h.weigh x).2]

  · have h1 := (div_le_self h.cost_fat.pos.le (one_weight y)).trans
      (show toll τ / 2 ≤ toll τ by linear_combination h.cost_fat.pos.le)
    rw [← sub_add_cancel (jacD (land p f N) x d) (jacD coast y d)]
    refine (cmag_add_le ..).trans ((add_le_add (h.perturb x d)
      ((coast_return.sun y).upper d)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp (h1.trans h.gauge.slack)) (cmag_nonneg _)

lemma ride : Ride (land p f N) weight 1.000001 where
  reg := coast_return.reg.comp (h.regular_sprinkle day_r) (mapsTo_univ ..)
  inverse := by
    obtain ⟨G, hG, l, r⟩ := coast_return.inverse
    exact ⟨cflow (drops p f N) 1 0 ∘ G,
      (h.wind.end_regular day_r day_l).comp hG (mapsTo_univ ..),
      l.comp (h.wind.inverse day_l day_r),
      r.comp (h.wind.inverse day_r day_l)⟩
  odd x := by
    unfold land sprinkle
    rw [Function.comp_apply, h.wind.odd day_l day_r, coast_return.odd]
    rfl
  deck x d hd := by
    unfold land sprinkle
    rw [Function.comp_apply, h.wind.translate day_l day_r (fun _ _ => h.periodic _ _ hd),
      coast_return.deck _ hd]
    rfl
  area x := (jac_comp (coast_return.reg.regAt univ_mem).diff
    ((h.regular_sprinkle day_r).regAt univ_mem).diff).trans (by
      rw [coast_return.area, one_mul]
      exact h.wind.area day_l day_r x)
  poly x := by
    have sp : PolyJet (sprinkle p f N 1) x := h.wind.spatial day_l day_r
      .poly (fun _ ht => (h.estimates ht _).1)
    exact (coast_return.poly _).comp sp.map
  sun := h.sun
  change x := by
    rw [← sub_add_sub_cancel _ (weight (sprinkle p f N 1 x))]
    exact (coast_ride.change _).add (h.change day_r x)

end Rain
end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
