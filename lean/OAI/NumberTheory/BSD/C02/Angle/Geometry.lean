module
public import OAI.NumberTheory.BSD.C02.Angle.Middle
public import OAI.NumberTheory.BSD.C02.Angle.Moment
public import OAI.NumberTheory.BSD.C02.Angle.Panel

import OAI.NumberTheory.RankCircuits.Cash

/-!
# Fitting a box into a track wedge

A middle box can be served by a packet if its test profile
effectively lives on a sector and band and is nearly linear
there along the packet axis. See `Midbox.Served`.
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Angle

open RankCircuits Momentum MeasureTheory Real Packet
open scoped RealInnerProductSpace

/-- Sector data for expense comparisons with outer packet band `O`. -/
structure Slice (O : RankCircuits.Band) where
  B : Sector
  /-- Inner band and saving proportion there. -/
  I : RankCircuits.Band
  subset : I ⊆ O
  s : ℝ
  bounds : s ∈ Set.Icc (0 : ℝ) 1

/-- Geometric hypotheses for serving the box from packet tags,
via a copy at length t. -/
structure Midbox.Served (m : Midbox) {O : RankCircuits.Band} (S : Slice O) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  ok : Integrable m.u (Λ Plane)
  outside (q) (h : q ∉ S.B.region) : max (m.u q) (t * q.fst) ≤ m.low q
  inside (q) (h : q ∈ S.B.region) : m.u q ≤ t * q.fst
  support (q) (h : q ∈ S.B.region) (h' : 0 < m.u q) : q.fst ∈ O
  saved (q) (h : q ∈ S.B.region) (h' : q.fst ∈ S.I) : S.s * (t * q.fst) ≤ m.u q

lemma Midbox.Served.dil {m : Midbox} {O} {S : Slice O} {t}
    (h : m.Served S t) {ρ} (hρ : 0 < ρ) :
    (m.dil ρ).Served S (ρ*t) where
  nonneg := mul_nonneg hρ.le h.nonneg
  ok := h.ok.const_mul ρ
  outside q hq := by
    rw [dil_u, low_dil _ hρ.le, mul_assoc, ← mul_max_of_nonneg _ _ hρ.le]
    exact mul_le_mul_of_nonneg_left (h.outside q hq) hρ.le
  inside q hq := by
    rw [dil_u, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.inside q hq) hρ.le
  support q hq hu := h.support q hq ((mul_pos_iff_of_pos_left hρ).mp hu)
  saved q hq h' := by
    rw [dil_u, mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.saved q hq h') hρ.le

/-! ### Rotations -/

private lemma trig (x : ℝ) : sech x ^ 2 + tanh x ^ 2 = 1 := by
  have := cosh_pos x
  rw [sech, tanh_eq_sinh_div_cosh]
  field_simp
  rw [cosh_sq, add_comm]

private def rot (c s : ℝ) (q : Plane) : Plane :=
  WithLp.toLp 2 (c*q.fst - s*q.snd, s*q.fst + c*q.snd)

private lemma rot_comp {c s} (h : c^2 + s^2 = 1) (q) :
    rot c (-s) (rot c s q) = q := by
  apply WithLp.ofLp_injective
  ext
  · simp [rot]; linear_combination q.fst * h
  · simp [rot]; linear_combination q.snd * h

@[no_expose] def turn (x : ℝ) : Turn where
  toFun := rot (sech x) (tanh x)
  invFun := rot (sech x) (-tanh x)
  left_inv := rot_comp (trig x)
  right_inv q := by
    simpa using rot_comp (s := -tanh x) (c := sech x) (by rw [neg_sq, trig]) q
  map_add' v w := by
    apply WithLp.ofLp_injective; ext <;> simp [rot] <;> ring
  map_smul' a v := by
    apply WithLp.ofLp_injective; ext <;> simp [rot] <;> ring
  norm_map' q := by
    change ‖rot ..‖ = _
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    congr 1
    simp [rot]
    linear_combination (q.fst ^ 2 + q.snd ^ 2) * trig x

private lemma vert_eq (x : ℝ) (q) :
    sech x * ((turn x).symm q).fst = q.fst + tanh x * ((turn x).symm q).snd := by
  have e : sech x * ((turn x).symm q).fst - tanh x * ((turn x).symm q).snd = q.fst :=
    congrArg (fun q : Plane => q.fst) ((turn x).apply_symm_apply q)
  exact sub_eq_iff_eq_add.mp e

private def slope (x h : ℝ) := sech x * sinh (x+h) - tanh x

private lemma slope_approx (x : ℝ) {h} (hh : |h| ≤ 1) :
    |slope x h - h| ≤ 2 * h^2 := by
  have e : slope x h = tanh x * (cosh h - 1) + sinh h := by
    rw [slope, sinh_add, sech, tanh_eq_sinh_div_cosh]
    have := cosh_pos x
    field_simp
    ring
  have a := abs_exp_sub_one_sub_id_le hh
  have b := abs_exp_sub_one_sub_id_le (x := -h) (by rwa [abs_neg])
  have A : |cosh h - 1| ≤ h^2 := by rw [cosh_eq]; cash only [a,b]
  have B : |sinh h - h| ≤ h^2 := by rw [sinh_eq]; cash only [a,b]
  rw [e, add_sub_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  cash only [A,B,abs_tanh_lt_one x]

/-- Sector of one track point. Here `θ` is `(T/D)/l` with l the
source index, and `e` is `eps J`. -/
def wedgeAt (x e θ Δ : ℝ) : Sector :=
  wedge (sinh (x + -(2*e*θ))) (sinh (x + (Δ-2*e*θ)))

private lemma wedgeAt_mem {x e θ Δ : ℝ} (q) :
    q ∈ (wedgeAt x e θ Δ).region ↔
    0 < q.fst ∧
    ((turn x).symm q).snd ∈ Set.Ioo
      (slope x (-(2*e*θ)) * q.fst)
      (slope x (Δ-2*e*θ) * q.fst) := by
  rw [wedgeAt, mem_wedge, Set.mem_Ioo]
  rw [show ((turn x).symm q).snd = sech x * q.snd - tanh x * q.fst from
    (show -(tanh x) * q.fst + sech x * q.snd = _ by ring)]
  simp only [slope, sub_mul, sub_lt_sub_iff_right, mul_assoc,
    mul_lt_mul_iff_right₀ (sech_pos x)]

/-- Track wedges complete to a partition with two extra wedges. -/
lemma track_partition (p : ℕ) (x e θ : ℝ) {Δ} (h : 0 ≤ Δ) :
    ∃ s : (Fin p ⊕ Bool) → Sector,
      (∀ i, s (.inl i) = wedgeAt (x + Δ * i.val) e θ Δ) ∧ Partition s := by
  have mono : Monotone sinh := by
    intro a b h
    rw [sinh_eq, sinh_eq]; gcongr
  let b (i : ℕ) := sinh (x + Δ * i + -(2*e*θ))
  have hb : Monotone b := by
    intro i j hij
    apply mono; gcongr
  obtain ⟨s,hs,part⟩ := wedge_partition p hb
  refine ⟨s, fun i => ?_, part⟩
  rw [hs, wedgeAt]
  congr 1
  unfold b; push_cast
  ring_nf

/-- Margins and spacing conditions. -/
structure Narrow (e η θ Δ : ℝ) : Prop where
  epos : 0 < e
  ele : e ≤ 1/16
  tiny : η ≤ e/1000
  tight : θ ≤ η/100
  pos : 0 < θ
  spacing : Δ ∈ Set.Icc ((1+5*e)*θ) ((1+6*e)*θ)

private lemma slope_margin {e η θ Δ} (h : Narrow e η θ Δ) (x : ℝ) {k}
    (hk : |k| ≤ 2*θ) :
    |slope x k - k| ≤ e * θ / 4 := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  refine (slope_approx _ (by cash)).trans ?_
  cash

variable {x e η θ Δ : ℝ}

private lemma window (h : Narrow e η θ Δ) (x : ℝ) :
    slope x (-(2*e*θ)) ∈ Set.Icc (-(2*θ)) (-(1.5*e*θ)) ∧
    slope x (Δ-2*e*θ) ∈ Set.Icc ((1+2*e)*θ) (2*θ) := by
  have epos := h.epos
  have ele := h.ele
  have pos := h.pos
  constructor
  · have := slope_margin h x (k := -(2*e*θ)) (by cash)
    exact ⟨by cash, by cash⟩
  · obtain ⟨_,_⟩ := h.spacing
    have := slope_margin h x (k := Δ-2*e*θ) (by cash)
    exact ⟨by cash, by cash⟩

private lemma in_bounds (h : Narrow e η θ Δ) {q}
    (hq : q ∈ (wedgeAt x e θ Δ).region) :
    0 < q.fst ∧ |((turn x).symm q).snd| ≤ 2*θ * q.fst := by
  obtain ⟨hp, hl, hu⟩ := (wedgeAt_mem q).mp hq
  obtain ⟨⟨a,-⟩,⟨-,b⟩⟩ := window h x
  exact ⟨hp, abs_le.mpr ⟨by cash, by cash⟩⟩

private lemma out_bounds (h : Narrow e η θ Δ) {q}
    (hq : q ∉ (wedgeAt x e θ Δ).region) (hp : 0 < q.fst) :
    ((turn x).symm q).snd ≤ -(1.5*e*θ)*q.fst ∨
    (1+2*e)*θ*q.fst ≤ ((turn x).symm q).snd := by
  obtain ⟨a,b⟩ := window h x
  by_contra! bad
  exact hq ((wedgeAt_mem q).mpr ⟨hp,
    (mul_le_mul_of_nonneg_right a.2 hp.le).trans_lt bad.1,
    bad.2.trans_le (mul_le_mul_of_nonneg_right b.1 hp.le)⟩)

private lemma out_low (h : Narrow e η θ Δ) {s z}
    (hq : 0 < s → z ≤ -(1.5*e*θ)*s ∨ (1+2*e)*θ*s ≤ z) :
    max ((1+4*η)*e*θ * (max s 0)) ((1+η)*e*θ * (s + |z|)) ≤
      max ((e-1)*z) ((e-e^2/2)*z) := by
  obtain ⟨ep,el,et,t,p,-⟩ := h
  let b := max ((e-1)*z) ((e-e^2/2)*z)
  have blo : e/2 * |z| ≤ b := by cash only [ep,el]
  have hs : (1+4*η)*e*θ * (max s 0) ≤ b := by
    rcases le_or_gt s 0 with s0|s0
    · cash -zeta only [ep,s0,blo]
    rw [max_eq_left s0.le]
    rcases hq s0 with hz|hz
    · apply le_trans _ (le_max_left _ _)
      cash
    · apply le_trans _ (le_max_right _ _)
      cash
  apply max_le hs
  calc
    _ ≤ (1-η) * ((1+4*η)*e*θ * max s 0) + η * (e/2 * |z|) := by
      rw [mul_add]
      refine add_le_add ?_ (by cash only [ep,el,et,t,p])
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_max_left _ _) (by cash only [ep,t,p]) |>.trans
        (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))
      rw [← mul_assoc, ← mul_assoc]
      gcongr
      cash only [t,p,el,et]
    _ ≤ b := by cash -zeta only [hs,blo,t,p,el,et]

/-- Radial snapping of source layer l to target d. -/
structure Snap (x η l d : ℝ) : Prop where
  pos : 0 < d
  lower : sech x * d ≤ l
  upper : l ≤ (1+η)*(sech x * d)

variable {l d : ℝ}

lemma Snap.lpos (h : Snap x η l d) : 0 < l :=
  (mul_pos (sech_pos _) h.pos).trans_le h.lower

private lemma radii (hs : Snap x η l d) (q) (hp : 0 ≤ ((turn x).symm q).fst) :
    let r := ((turn x).symm q).fst / d
    let z := ((turn x).symm q).snd
    q.fst - |z| ≤ l*r ∧ l*r ≤ (1+η) * (q.fst + |z|) := by
  intro r z
  have rp : 0 ≤ r := div_nonneg hp hs.pos.le
  have eqn : sech x * d * r = q.fst + tanh x * z := by
    rw [mul_assoc, show d*r = _ from mul_div_cancel₀ _ hs.pos.ne']
    exact vert_eq x q
  constructor
  · calc
      _ ≤ sech x * d * r := by rw [eqn]; cash -zeta only [abs_tanh_lt_one x]
      _ ≤ _ := mul_le_mul_of_nonneg_right hs.lower rp
  · apply (mul_le_mul_of_nonneg_right hs.upper rp).trans
    rw [mul_assoc, eqn]
    have : 0 ≤ 1 + η := nonneg_of_mul_nonneg_left (hs.lpos.le.trans hs.upper)
      (mul_pos (sech_pos x) hs.pos)
    exact mul_le_mul_of_nonneg_left (by cash -zeta only [abs_tanh_lt_one x]) this

private lemma in_radii (h : Narrow e η θ Δ) (hs : Snap x η l d) {q}
    (hq : q ∈ (wedgeAt x e θ Δ).region) :
    0 < q.fst/l ∧
    ((turn x).symm q).fst / d ∈ Set.Icc ((1-η)*(q.fst/l)) ((1+2*η)*(q.fst/l)) := by
  obtain ⟨qp,qz⟩ := in_bounds h hq
  obtain ⟨-,el,et,t,p,-⟩ := h
  have k := abs_tanh_lt_one x
  have ηp : 0 < η := by cash only [t,p]
  have ηl : η ≤ 1/100 := by cash only [el,et]
  have zs : |((turn x).symm q).snd| ≤ (η/2)*q.fst := by cash only [qz,t,p,qp]
  have qp' : 0 ≤ ((turn x).symm q).fst := by
    cash only [k,zs,ηl,ηp,qp,vert_eq x q,sech_pos x]
  obtain ⟨lo,hi⟩ := radii hs q qp'
  refine ⟨div_pos qp hs.lpos, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hs.lpos, mul_comm _ l]
    exact le_trans (by cash only [zs,ηp,qp]) lo
  · rw [← mul_div_assoc, le_div_iff₀ hs.lpos, mul_comm _ l]
    exact hi.trans (by cash only [zs,ηl,ηp,qp])

/-- Endpoint margins keeping radial comparisons interior. -/
structure Collar (a b η : ℝ) (n : ℕ+) (I O : RankCircuits.Band) : Prop where
  small : 0 < η ∧ η ≤ 1/100
  apos : 0 < a
  thick : 1/(n : ℝ) ≤ η * a
  plenty : 1/(n : ℝ) ≤ η
  inner : (1+4*η)*a ≤ I.a ∧ I.b ≤ (1-4*η)*b
  outer : O.a ≤ (1-4*η)*a ∧ (1+4*η)*b ≤ O.b

variable {a b : ℝ} {n : ℕ+} {I O : RankCircuits.Band}

lemma Collar.incl (h : Collar a b η n I O) : I ⊆ O := by
  obtain ⟨⟨_,_⟩,_,_,_,⟨_,_⟩,⟨_,_⟩⟩ := h
  exact RankCircuits.Band.subset_iff.mpr ⟨by cash, by cash [I.pos']⟩

private lemma in_flare (h : Collar a b η n I O) {s r : ℝ}
    (hs : 0 < s) (hr : r ∈ Set.Icc ((1-η)*s) ((1+2*η)*s)) :
    flare a b n r ≤ (1+4*η)*s ∧
    (0 < flare a b n r → s ∈ O) ∧
    (s ∈ I → (1-8*η)*((1+4*η)*s) ≤ flare a b n r) := by
  obtain ⟨ηp,ηl⟩ := h.small
  obtain ⟨rl,ru⟩ := hr
  refine ⟨(flare_le (by cash)).trans (by cash), ?_, ?_⟩
  · intro p
    obtain ⟨_,_⟩ := flare_pos_mem p
    exact ⟨h.outer.1.trans_lt (by cash), lt_of_lt_of_le (by cash) h.outer.2⟩
  · intro sh
    have al := h.inner.1.trans sh.1.le
    have bu := sh.2.le.trans h.inner.2
    have nl := h.plenty
    have nt := h.thick
    have np : (0:ℝ) < n := by positivity
    have aa : a ≤ (1-2*η)*s := by
      apply le_of_mul_le_mul_left _ (show 0 < 1+4*η by cash only [ηp])
      refine al.trans ?_
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hs.le (by cash only [ηp,ηl])
    have bb : (1+4*η)*s ≤ b := by
      apply le_of_mul_le_mul_left _ (show 0 < 1-4*η by cash only [ηl])
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left hs.le (by cash only [ηp])).trans bu
    have lo : a ≤ (1-η)*r := by
      apply aa.trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_left rl (by cash only [ηl]))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by cash only [ηp]) hs.le
    have hi : (1+η)*r ≤ b := by
      apply (mul_le_mul_of_nonneg_left ru (by cash only [ηp])).trans
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by cash only [ηp,ηl]) hs.le).trans bb
    have rp : 0 < r := by cash only [rl,ηl,hs]
    have z := le_flare_add (r := r) (n := n) (b := b) h.apos
      (by cash only [lo,rp,nl,np]) (by cash only [hi,rp,nl,np])
    have nr : 1/(n : ℝ) ≤ η*s := nt.trans (by cash only [aa,ηp,hs])
    have hs2 : (1-2*η)*s ≤ flare a b n r := by cash only [nr,z,rl]
    exact le_trans (by cash only [hs,ηp]) hs2

private lemma out_flare (h : Narrow e η θ Δ) (hs : Snap x η l d)
    (ha : 0 < a) {q} (hq : q ∉ (wedgeAt x e θ Δ).region) :
    let r := ((turn x).symm q).fst / d
    let z := ((turn x).symm q).snd
    max (e*θ * (l * flare a b n r)) ((1+4*η)*e*θ * q.fst) ≤
      max ((e-1)*z) ((e-e^2/2)*z) := by
  intro r z
  have hl := out_low h (out_bounds h hq)
  have ep := h.epos
  have θp := h.pos
  have ηp : 0 < η := by cash only [h.tight,θp]
  have pp : 0 ≤ (1+4*η)*e*θ := by positivity
  apply le_trans _ hl
  apply max_le _ ((mul_le_mul_of_nonneg_left (le_max_left ..) pp).trans (le_max_left ..))
  rcases (flare_nonneg a b n r).eq_or_lt with zero|hp
  · rw [← zero, mul_zero, mul_zero]
    exact (mul_nonneg pp (le_max_right ..)).trans (le_max_left ..)
  have rp : 0 < r := ha.trans (flare_pos_mem hp).1
  refine le_trans ?_ (le_max_right ..)
  have hf := mul_le_mul_of_nonneg_left (flare_le (a := a) (b := b) (n := n) rp.le) hs.lpos.le
  have k := radii hs q (by unfold r at rp; cash only [hs.pos,rp])
  exact (mul_le_mul_of_nonneg_left (hf.trans k.2) (by positivity)).trans_eq (by ring)

@[simps] def Collar.slice (h : Collar a b η n I O) (B : Sector)
    (hl : 0 < l) : Slice (O.scale l) where
  B := B
  I := I.scale l
  subset := by
    rw [RankCircuits.Band.subset_iff, I.a_scale hl, I.b_scale hl, O.a_scale hl, O.b_scale hl,
      mul_le_mul_iff_right₀ hl, mul_le_mul_iff_right₀ hl]
    exact RankCircuits.Band.subset_iff.mp h.incl
  s := 1 - 8*η
  bounds := by have ⟨_,_⟩ := h.small; exact ⟨by cash, by cash⟩

def length (e η T l : ℝ) : ℝ := (1+4*η) * (e*T) / l

lemma length_pos {T} (ep : 0 < e) (ηp : 0 < η) (tp : 0 < T) (lp : 0 < l) :
    0 < length e η T l := by unfold length; positivity

variable {K : NF} {s : Scale} {g : Grid}
variable {P : Stamp K s} {i : P.Occ g n}
variable {J L lam : ℝ}

/-- Fitting the middle test into a wedge. -/
theorem wedge_served
    (c : Collar P.lo P.hi η n I O)
    (h : Narrow (eps J) η θ Δ)
    (wide : 0 < D g s n J L lam)
    (ratio : θ = (P.T n L lam / D g s n J L lam) / l)
    (hs : Snap x η l (P.d i)) :
    (P.midbox i (turn x) J L lam).Served
      (c.slice (wedgeAt x (eps J) θ Δ) hs.lpos)
      (length (eps J) η (P.T n L lam) l) := by
  have t : 0 < P.T n L lam := by cash only [wide, ratio, h.pos, hs.lpos]
  have e := mul_pos h.epos t
  have ln (z) : length (eps J) η (P.T n L lam) l * z =
      eps J * P.T n L lam * ((1+4*η)*(z/l)) := by unfold length; ring
  have inner (q) (hq : q ∈ (wedgeAt x (eps J) θ Δ).region) :=
    in_flare c (in_radii h hs hq).1 (in_radii h hs hq).2
  refine ⟨(length_pos h.epos c.small.1 t hs.lpos).le, P.profile_integrable ..,
    fun q hq => ?_, fun q hq => ?_, fun q hq hu => ?_, fun q hq hq' => ?_⟩
  · have r := mul_le_mul_of_nonneg_left (out_flare (b := P.hi) (n := n) h hs P.lo_pos hq)
      wide.le
    rw [mul_max_of_nonneg _ _ wide.le, mul_max_of_nonneg _ _ wide.le, ratio] at r
    simp only [Midbox.low, Stamp.midbox_far, Stamp.midbox_near, Stamp.midbox_u, site_inner,
      Stamp.profile, length, kappa]
    convert r using 1 <;> congr 1 <;> field_simp [hs.lpos.ne', wide.ne']
  · rw [ln]; exact mul_le_mul_of_nonneg_left (inner q hq).1 e.le
  · rw [← mul_div_cancel₀ q.fst hs.lpos.ne', O.mul_mem_scale hs.lpos]
    exact (inner q hq).2.1 ((mul_pos_iff_of_pos_left e).mp hu)
  · rw [Collar.slice_I, ← mul_div_cancel₀ q.fst hs.lpos.ne', I.mul_mem_scale hs.lpos] at hq'
    rw [ln, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((inner q hq).2.2 hq') e.le

/-- Track counts in the desired spacing range. -/
lemma Rail.spacing (G : Rail)
    (ep : 0 < e) (el : e ≤ 1/16) (tiny : G.R⁻¹ ≤ e/1000)
    (θp : 0 < θ) (tight : θ ≤ G.R⁻¹/100) :
    ∃ p : ℕ+, Narrow e G.R⁻¹ θ (G.step p) ∧ (p : ℝ) ≤ 2 * G.R / θ := by
  let a := (1+5*e)*θ
  let b := (1+6*e)*θ
  have r := G.wide
  have ap : 0 < a := by unfold a; positivity
  have bp : 0 < b := by unfold b; positivity
  have inc : 2*G.R / b + 1 ≤ 2*G.R / a := by
    rw [le_div_iff₀ ap, add_mul, div_mul_eq_mul_div, one_mul,
      ← le_sub_iff_add_le, div_le_iff₀ bp, sub_mul, le_sub_comm,
      ← mul_sub, show b-a = e*θ by unfold a b; ring]
    have aa : a ≤ e := by cash
    have bb : b ≤ 2*G.R*θ := by cash
    rw [mul_left_comm _ e]
    exact mul_le_mul aa bb bp.le ep.le
  let p := ⌈2*G.R / b⌉₊
  have lo : 2*G.R / b ≤ p := Nat.le_ceil _
  have hi : (p : ℝ) ≤ 2*G.R / a :=
    (Nat.ceil_lt_add_one (by cash -zeta only [r,bp])).le.trans inc
  have pos : 0 < (p : ℝ) := by cash -zeta only [lo,r,bp]
  refine ⟨⟨p,Nat.cast_pos.mp pos⟩, ⟨ep,el,tiny,tight,θp,?_,?_⟩, ?_⟩
  · change a ≤ 2*G.R / p
    cash -zeta only [hi,pos,ap]
  · change 2*G.R / p ≤ b
    cash -zeta only [lo,pos,bp]
  · exact hi.trans (div_le_div_of_nonneg_left (by cash only [r]) θp
      (by cash only [ep,θp]))

end OAI.NumberTheory.BSD.C02.Angle
