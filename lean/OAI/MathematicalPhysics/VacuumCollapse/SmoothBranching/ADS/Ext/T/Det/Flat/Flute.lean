module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Dip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat.Pearl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Changing frequency while matching Weyl metric jets

Input: variations by the equator combs. Their leading responses are
the simple poles. In fact the location adjustment, following constant
area on the equator, is itself lower order. This lets us invert for
shape data in the Weyl coordinates.

ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Cal Ell Ell.Orbit Matrix
open Round.Frame (slope transfer shell swap tickMetric transfer_price)
open Soft (duo)

variable [Request] [Design] [Block]

/-! ## Response algebra -/

def play (u : KV 2) := transferᵀ * duo u * transfer
private def back := Atlas.frame⁻¹ * shell
private def head := backᵀ * swap * back
private def key := backᵀ * diagonal (back.col 1)

private lemma head_eq : gram tickMetric = head := by
  rw [Round.Frame.tickMetric, Round.Frame.transfer, Round.Frame.iso,
    diag2_transpose, diag2_mul, diag2_mul, gram_diag]
  rfl

private lemma back_price : Price 0 back := by
  rw [← gram_diag back 1]
  exact price_matrix_iff.mpr fun i j => price_matrix_iff.mp transfer_price _ _

lemma price_play {u} {p} (h : Price p u) : Price p (play u) := by
  unfold play
  zprice [Soft.duo_price h, transfer_price]

private lemma play_eq (u) : gram (play u) = backᵀ * diagonal u * back := by
  rw [play, Soft.duo, Round.Frame.transfer, diag2_transpose, diag2_mul, diag2_mul, gram_diag]
  rfl

private lemma key_play (u) : (gram (play u)).col 1 = key *ᵥ u := by
  ext i
  rw [play_eq, key, ← mulVec_mulVec, col_apply, mul_assoc]
  simp [mul_apply, mulVec, dotProduct, mul_comm]

private lemma head_close (i j) : Price sVal (head i j - gram η i j) := by
  rw [← head_eq]
  exact price_matrix_iff.mp Round.Frame.close _ _

private lemma mixed_det (u) :
    let g := gram (play u)
    head 0 0 * g 1 1 + head 1 1 * g 0 0 =
      head 0 1 * g 1 0 + head 1 0 * g 0 1 := by
  simp [play_eq, head, mul_apply, Round.Frame.swap, Fin.sum_univ_two]
  ring

private lemma trace_price {u} (h : Price 0 u) :
    Price sVal (play u 1 1 - play u 0 0) := by
  let g := gram (play u)
  have p (i j) : Price 0 (g i j) := price_matrix_iff.mp (price_play h) _ _
  have q (i j k l) : Price sVal ((head i j - gram η i j) * g k l) :=
    ((head_close i j).mul (p k l)).mono (by simp)
  have d : play u 1 1 - play u 0 0 =
      ((head 0 0 - -1) * g 1 1 + (head 1 1 - 1) * g 0 0) -
      ((head 0 1 - 0) * g 1 0 + (head 1 0 - 0) * g 0 1) := by
    change g 1 1 - g 0 0 = _
    linear_combination -(mixed_det u)
  rw [d]
  exact ((q 0 0 _ _).add (q 1 1 _ _)).sub ((q 0 1 _ _).add (q 1 0 _ _))

private lemma key_price : Price 0 key := by
  have a : Price 0 (diagonal (back.col 1)) := price_matrix_iff.mpr fun i j => by
    rw [diagonal_apply]
    split
    · exact price_matrix_iff.mp back_price _ _
    · exact .zero
  unfold key; zprice [back_price, a]

private lemma key_det [ArcTheory] : Low 0 key.det := by
  have a := gram_fair.det.price_sub
    (mem_disc.mpr (Round.Frame.close.high (by price []))) Round.Frame.close
  rw [gram_det, head_eq, head, det_mul, det_mul, det_transpose,
    show swap.det = -1 by simp [det_fin_two, Round.Frame.swap]] at a
  have b : Low 0 back.det := by zprice [a]
  have c : head 1 1 = 2 * (back 0 1 * back 1 1) := by
    simp [head, mul_apply, Round.Frame.swap, Fin.sum_univ_two]; ring
  have d : Price sVal (head 1 1 - 1) := head_close 1 1
  rw [c] at d
  rw [key, det_mul, det_transpose, det_diagonal, Fin.prod_univ_two, col_apply, col_apply]
  zprice [b, d]

/-! ## Following area -/

abbrev tone : ℝ := Dip.bill
abbrev roundness : ℝ := 0.99 * hVal

private lemma area_response [ArcTheory] [ElemTheory]
    {σ : ℝ} (hi : 2 * hVal < σ) {u} (hu : Price 0 u)
    {G G' : Ten K} (g : Price roundness (G - η))
    (d : Price (σ + tone) (G' - G - mon σ • play u)) :
    Price (σ + tone) (area G' - area G) := by
  have p : Price σ (G' - G) := by zprice [d, price_play hu]
  have q := area_fair.hol.price_secant_disc area_fair.bound
    (mem_disc.mpr (g.high (by price []))) (disc_subset (g.high (by price [])) (p.high (by price [hi])))
    (by price [hi]) g p
  rw [area_dif] at q
  have t : Price (σ + tone) (((G' - G) 1 1 - (G' - G) 0 0) -
      mon σ * (play u 1 1 - play u 0 0)) := by
    rw [mul_sub, sub_sub_sub_comm]
    exact (price_matrix_iff.mp d 1 1).sub (price_matrix_iff.mp d 0 0)
  zprice [q, t, trace_price hu]

def target (E : Profile) (p t : K) := weight E (eqt p) + t * (slope * DZ)

def table (E : Profile) (p s : K) :=
  reverse (fun r => weight E (eqt r)) p DVal s

variable {n : ℕ}

abbrev keys (n) := disc 0 (0 : Keys n)

structure Flute (a : Grid n) (E : Keys n → Profile) (σ : ℝ) : Prop where
  cost : 2 * hVal < σ
  booth {z} : z ∈ keys n → Booth (E z) (eqt a.p) DVal roundness
  hol : Hol (fun w => E w.1 w.2) (keys n ×ˢ disc DVal (eqt a.p))
  response {z t} : z ∈ keys n → t ∈ delta →
    Price (σ + tone) (E z (a.focus t) - E 0 (a.focus t) - mon σ • play (a.wave z t))
  quiet {z} : z ∈ keys n →
    Price (σ + 0.01 * hVal) (scale (E z) (eqt a.p) - scale (E 0) (eqt a.p))

variable {σ : ℝ} {a : Grid n} {E : Keys n → Profile} {z : Keys n} {t : K}

variable (a E) in
def stop (z t) := table (E z) a.p (target (E 0) a.p t)

private lemma cheap (hz : z ∈ keys n) : Price 0 z := by zprice [hz]

private lemma focus (ht : t ∈ delta) : abscissa a.p t ∈ disc DVal a.p :=
  add_mem_disc (by zprice [ht])

variable [ArcTheory] [ElemTheory]

namespace Flute

variable (h : Flute a E σ)
include h

private lemma area_play (hz : z ∈ keys n) (ht : t ∈ delta) :
    Price (σ + tone) (weight (E z) (a.focus t) - weight (E 0) (a.focus t)) :=
  area_response h.cost (a.wave_price ht (cheap hz))
    ((h.booth mem_disc_self).near _ (Box.equator_mem (focus ht))).fst (h.response hz ht)

private lemma on (hz : z ∈ keys n) (ht : t ∈ delta) :
    target (E 0) a.p t ∈ disc DVal (weight (E z) (eqt a.p)) := by
  have d := h.area_play hz zero_mem_delta
  rw [Grid.focus, abscissa, mul_zero, add_zero] at d
  exact disc_subset (d.sub_symm.high (by price [h.cost]))
    (add_mem_disc (by zprice [ht, slope_exact]))

variable [ZoomTheory]

lemma near (hz : z ∈ keys n) (ht : t ∈ delta) :
    stop a E z t ∈ disc DVal a.p :=
  (h.booth hz).line.mem (h.on hz ht)

lemma hits (hz : z ∈ keys n) (ht : t ∈ delta) :
    weight (E z) (eqt (stop a E z t)) = target (E 0) a.p t :=
  (h.booth hz).line.right (h.on hz ht)

lemma start : stop a E 0 0 = a.p := by
  rw [stop, target, zero_mul, add_zero]
  exact (h.booth mem_disc_self).line.left mem_disc_self

private lemma reparam (ht : t ∈ delta) : ∃ u ∈ delta,
    abscissa a.p u = stop a E 0 t ∧ Price roundness (u - t) := by
  have r := h.near mem_disc_self ht
  let u := (stop a E 0 t - a.p) / DZ
  have f : abscissa a.p u = stop a E 0 t := by
    rw [abscissa, mul_div_cancel₀ _ (mon_pos _).ne', add_sub_cancel]
  refine ⟨u, by unfold u; zprice [r], f, ?_⟩
  have d := (h.booth mem_disc_self).line.price r mem_disc_self (mem_disc.mp r).price
  rw [smul_eq_mul, show equator=eqt from rfl, h.hits mem_disc_self ht, target, add_sub_cancel_left,
    ← f, abscissa, add_sub_cancel_left, ← mul_assoc slope DZ,
    mul_comm t, ← mul_sub] at d
  zprice [d, slope_exact]

lemma fee (hz : z ∈ keys n) (ht : t ∈ delta) :
    Price (σ + tone) (stop a E z t - stop a E 0 t) := by
  obtain ⟨u, hu, b, _⟩ := h.reparam ht
  apply (h.booth hz).line.price_inverse (h.on hz ht) (h.near mem_disc_self ht)
  rw [← h.hits mem_disc_self ht, ← b]
  exact (h.area_play hz hu).sub_symm

end Flute

omit [ElemTheory] in
lemma Box.fee [ZoomTheory] {G : Profile} {x y y' : KV 2} {w e p}
    (h : Box G x w e) (hy : y ∈ disc w x) (hy' : y' ∈ disc w x)
    (d : Price p (y - y')) : Price p (G y - G y') := by
  apply (h.hol.price_sub_of_difZ (p := 0) _ hy hy' d).mono (by simp)
  intro z hz v hv
  have g : Price 0 origin.2 := price_pi_iff.mpr
    (Fin.forall_fin_two.mpr ⟨(slope_exact.price.smul priceη).mono (by simp), .zero⟩)
  have d : Price 0 (dataAt G z).2 := by
    zprice [show Price e ((dataAt G z).2 - origin.2) from (h.near _ hz).snd, g, h.pos]
  rw [difZ_eq_sum_D (nice_zoom.mpr (h.hol.at_disc hz))]
  exact Price.sum fun i _ => ((hv.apply i).smul (d.apply i)).mono (by simp)

variable (a E) in
def value (z t) := E z (eqt (stop a E z t))

variable [ZoomTheory]

lemma Flute.sound (h : Flute a E σ) (hz : z ∈ keys n) (ht : t ∈ delta) :
    Price (σ + tone)
      (value a E z t - value a E 0 t - mon σ • play (a.wave z t)) := by
  have d : Price (σ + tone) (eqt (stop a E z t) - eqt (stop a E 0 t)) := by
    rw [← eqt_sub]; exact eqt_price (h.fee hz ht)
  have e := (h.booth hz).toBox.fee (Box.equator_mem (h.near hz ht))
    (Box.equator_mem (h.near mem_disc_self ht)) d
  obtain ⟨u, hu, b, k⟩ := h.reparam ht
  rw [value, value, ← sub_add_sub_cancel (E z _) (E z (eqt (stop a E 0 t))), add_sub_assoc]
  refine e.add ?_
  rw [← b]
  apply Price.sub_trans (h.response hz hu)
  have p := price_play ((a.wave_arc z).price_sub (fun _ hf => a.wave_price hf (cheap hz)) hu ht k)
  have lin (u v) : play (u - v) = play u - play v := by
    simp only [play, ← Soft.duoMap_apply, map_sub, mul_sub, sub_mul]
  rw [lin] at p
  rw [← smul_sub]
  zprice [p]

lemma Flute.close (h : Flute a E σ) (hz : z ∈ keys n) (ht : t ∈ delta) :
    Price roundness (value a E z t - η) :=
  ((h.booth hz).near _ (Box.equator_mem (h.near hz ht))).fst

lemma Flute.area (h : Flute a E σ) (ht : t ∈ delta) :
    Price roundness (target (E 0) a.p t - 1) := by
  rw [← h.hits mem_disc_self ht, ← area_eq]
  exact (area_fair.price_sub ((h.close mem_disc_self ht).high (by price []))
    (h.close mem_disc_self ht)).mono (by simp)

omit [ArcTheory] [ElemTheory] [ZoomTheory] in
private lemma eqt_hol {A : Type} [Arcs A] {f : A → K} {U} (g : Hol f U) :
    Hol (fun x => eqt (f x)) U :=
  hol_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨g, Hol.const _⟩)

lemma Flute.instrument (h : Flute a E σ) :
    Hol (fun w => value a E w.1 w.2) (keys n ×ˢ delta) := by
  have l : Hol (fun w => stop a E w.1 w.2) (keys n ×ˢ delta) := by
    refine Rise.hol_family (fun _ hw => (h.booth hw.1).line)
      (fun _ hw => h.on hw.1 hw.2) ?_
      ((Hol.const _).add (Hol.id.snd.mul (.const _)))
    exact area_fair.hol.comp
      (h.hol.comp (Hol.id.fst.fst.pair (eqt_hol Hol.id.snd))
        (fun _ hw => ⟨hw.1.1, Box.equator_mem hw.2⟩)) fun _ hw =>
          ((h.booth hw.1.1).pure _ (Box.equator_mem hw.2)).fst
  exact h.hol.comp (Hol.id.fst.pair (eqt_hol l)) fun _ hw =>
    ⟨hw.1, Box.equator_mem (h.near hw.1 hw.2)⟩

end

section

open ZoomCalc Cal Ell Ell.Orbit Matrix

variable [Request] [Design] [Block]

/-! ## Tuning -/

variable {n : ℕ} {a : Grid n} {E : Keys n → Profile} {σ : ℝ}
  {z : Keys n} {t L : K}

section
variable (a E)

def note (L : K) (z : Keys n) (t : K) : KV 2 :=
  (dial L * shape (value a E z t) * dial L).col 1

variable (σ) in
private def residual (L : K) (z : Keys n) (t : K) :=
  key⁻¹ *ᵥ ((mon σ)⁻¹ • (note a E L z t - note a E 1 0 t))

end

private lemma dial_one : dial 1 = 1 := by
  rw [dial, inv_one, show (vec2 _ _ : KV 2) = (fun _ => 1) by exact ext2 rfl rfl, diagonal_one]

private lemma dial_price {p} (h : Price p (L - 1)) (pos : 0 < p) :
    Price p (dial L - 1) := by
  have l : Low 0 L := by zprice [h, pos]
  have j : Price p (L⁻¹ - 1) := by
    rw [← inv_one (G := K), inv_sub_inv l.ne_zero one_ne_zero]
    zprice [l, h]
  rw [dial, ← diagonal_one, diagonal_sub, price_matrix_iff]
  intro i k; rw [diagonal_apply]; split
  · fin_cases i
    · exact h
    · exact j
  · exact .zero

private lemma dial_action {p} (h : Price p (L - 1)) (pos : 0 < p)
    {M : KMat 2 2} (hm : Price 0 M) : Price p (dial L * M * dial L - M) := by
  rw [show dial L * M * dial L - M =
    dial L * M * (dial L - 1) + (dial L - 1) * M by simp [mul_sub, sub_mul]]
  zprice [hm, dial_price h pos, pos]

variable [ArcTheory]

private lemma hol_coeff {f : Keys n × K → KV 2} (g : Hol f (keys n ×ˢ delta)) (k : ℕ) :
    Hol (fun z => coeffZ (fun t => f (z, t)) k) (keys n) := by
  refine ((Hol.const ((k.factorial : K)⁻¹)).smul
    ((g.hol_iterZ_const (.prod (.disc ..) .delta) k (fun _ => (0, 1))).comp
      (Hol.id.pair (.const 0)) (fun _ hz => ⟨hz, zero_mem_delta⟩))).congr ?_
  intro z _
  dsimp only
  rw [← coeffZ_line]
  simp

omit [ArcTheory] in
private lemma high_pick (hz : z ∈ keys n) : a.pick z ∈ keys n := by
  obtain ⟨p, hp, d⟩ := mem_disc.mp hz
  rw [sub_zero] at d
  exact ⟨p, hp, by simpa using a.pick_price d⟩

variable [ElemTheory] [ZoomTheory]

namespace Flute

variable (h : Flute a E σ)
include h

private lemma hol_note (L : K) :
    Hol (fun w => note a E L w.1 w.2) (keys n ×ˢ delta) := by
  have g := shape_fair.hol.comp h.instrument (fun _ hw =>
    (h.close hw.1 hw.2).high (by price []))
  exact hol_pi_iff.mpr fun i =>
    (((Hol.const (dial L)).mul g).mul (.const _)).entryZ _ _

private lemma hol_res (L : K) :
    Hol (fun w => residual a E σ L w.1 w.2) (keys n ×ˢ delta) :=
  ((Hol.const _).smul ((h.hol_note L).sub
    ((h.hol_note 1).comp ((Hol.const 0).pair Hol.id.snd)
      (fun _ hw => ⟨mem_disc_self, hw.2⟩)))).linear key⁻¹.toLin'

private lemma shape_response (hz : z ∈ keys n) (ht : t ∈ delta) :
    Price (σ + tone) (shape (value a E z t) - shape (value a E 0 t) -
      mon σ • gram (play (a.wave z t))) := by
  let g := gram (play (a.wave z t))
  have pg : Price 0 g := price_matrix_iff.mpr fun _ _ =>
    price_matrix_iff.mp (price_play (a.wave_price ht (cheap hz))) _ _
  have pu := h.area ht
  let w := target (E 0) a.p t
  change Price _ (w - 1) at pu
  have lw : Low 0 w := by zprice [pu]
  have H {z} (hz : z ∈ keys n) : Orbit.area (value a E z t) = w := h.hits hz ht
  rw [shape, shape, H hz, H mem_disc_self, ← smul_sub,
    ← inv_smul_smul₀ lw.ne_zero (mon σ • _), ← smul_sub]
  have p : Price (σ + tone) (gram (value a E z t) - gram (value a E 0 t) -
      mon σ • g) := price_matrix_iff.mpr fun _ _ => price_matrix_iff.mp (h.sound hz ht) _ _
  rw [show w • mon σ • g = mon σ • g + (w - 1) • mon σ • g by
    rw [sub_smul, one_smul, add_sub_cancel], ← sub_sub]
  zprice [pg, pu, lw, p]

private lemma res_response (d : Price (σ + 1) (L - 1)) (hz : z ∈ keys n) (ht : t ∈ delta) :
    Price 1 (residual a E σ L z t - a.wave z t) := by
  have m := shape_fair.bound _ ((h.close hz ht).high (by price []))
  have v := dial_action d (by price [h.cost]) (m.mono (by simp))
  have c := h.shape_response hz ht
  have p : Price (σ + 1) (note a E L z t - note a E 1 0 t - mon σ • (key *ᵥ a.wave z t)) := by
    rw [← key_play, note, note, dial_one, one_mul, mul_one]
    have q := v.add (c.mono (by price []))
    rw [← add_sub_assoc, sub_add_sub_cancel] at q
    exact price_pi_iff.mpr fun i => price_matrix_iff.mp q _ _
  have f : IsUnit key.det := isUnit_iff_ne_zero.mpr key_det.ne_zero
  have g : Price 0 key⁻¹ := (key_price.matrix_invZ key_det).mono (by simp)
  have u := (g.mulVec (((show Price (-σ) (mon σ)⁻¹ by zprice [])).smul p)).mono
    (q := 1) (by price [])
  rwa [smul_sub, inv_smul_smul₀ (mon_pos _).ne', mulVec_sub, mulVec_mulVec,
    nonsing_inv_mul _ f, one_mulVec] at u

lemma arc_note (L) (hz : z ∈ keys n) : Arc (note a E L z) :=
  have p := (h.hol_note L).arc ((Arc.const z).pair Arc.id) (fun _ ht => ⟨hz, ht⟩)
  show Arc (fun t => note a E L z t) from p

/-- Prescribe the second shape column jet in the frame with stretch L. -/
lemma tune (d : Price (σ + 1) (L - 1)) :
    ∃ z ∈ keys n, ∀ k ≤ n, coeffZ (note a E L z) k = coeffZ (note a E 1 0) k := by
  let jet (v : Keys n) : Keys n :=
    fun k => coeffZ (residual a E σ L (a.pick v)) k
  let f (v : Keys n) := v - jet v
  have basin : BasinZ f (keys n) := by
    refine BasinZ.of_hol
      (Hol.id.sub (hol_pi_iff.mpr fun i =>
        (hol_coeff (h.hol_res L) i).comp
          (fun _ hb _ => a.pick_arc hb) (fun _ => high_pick))) ?_
      (show (0 : ℝ) < 1 by norm_num)
    intro v hv
    rw [sub_zero]
    refine Price.sub_symm (price_pi_iff.mpr fun k => ?_)
    have g := (h.hol_res L).arc ((Arc.const (a.pick v)).pair Arc.id)
      (fun _ ht => ⟨high_pick hv, ht⟩)
    have p := (g.sub (a.wave_arc (a.pick v))).price_coeffZ
      (fun _ ht => h.res_response d (high_pick hv) ht) k
    rw [g.coeffZ_sub (a.wave_arc _), a.pick_coeff] at p
    exact p
  let v := fixedZ f (keys n)
  have hz : a.pick v ∈ keys n := high_pick basin.mem
  have j : jet v = 0 := sub_eq_self.mp basin.fixed
  refine ⟨_, hz, fun k hk => ?_⟩
  have e := congrFun j ⟨k, by omega⟩
  change coeffZ (fun t => key⁻¹.toLin'
    ((mon σ)⁻¹ • (note a E L (a.pick v) t - note a E 1 0 t))) k = 0 at e
  have m := h.arc_note L hz
  have r := h.arc_note 1 mem_disc_self
  rw [((Arc.const (mon σ)⁻¹).smul (m.sub r)).coeffZ_linear,
    (m.sub r).coeffZ_const_smul, m.coeffZ_sub r, toLin'_apply] at e
  have q := congrArg (key *ᵥ ·) e
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr key_det.ne_zero),
    one_mulVec, mulVec_zero, smul_eq_zero] at q
  exact sub_eq_zero.mp (q.resolve_left (inv_ne_zero (mon_pos _).ne'))

end Flute
end

open ZoomCalc Cal Ell Ell.Orbit Matrix
open Round.Frame (slope)

variable [Request] [Design] [Block]

lemma Booth.move {G : Profile} {x y : KV 2} {w e : ℝ}
    (h : Booth G x w e) (hy : y ∈ disc w x) (j : y 1 = 0) :
    Booth G y w e where
  pos := h.pos
  hol := h.hol.mono (disc_subset hy)
  pure _ hz := h.pure _ (disc_subset hy hz)
  near _ hz := h.near _ (disc_subset hy hz)
  level := j
  reflection hz := h.reflection (disc_subset hy hz)

variable {n : ℕ} {a : Grid n} {E : Keys n → Profile} {σ : ℝ}
  {z : Keys n} {t L : K}

variable (a E) in
def perch (z : Keys n) := eqt (stop a E z 0)

namespace Flute

variable [ArcTheory] [ElemTheory] [ZoomTheory]
variable (h : Flute a E σ)
include h

lemma perch_zero : perch a E 0 = eqt a.p := by rw [perch, h.start]

lemma seat (hz : z ∈ keys n) : perch a E z ∈ disc DVal (eqt a.p) :=
  Box.equator_mem (h.near hz zero_mem_delta)

lemma stage (hz : z ∈ keys n) : Booth (E z) (perch a E z) DVal roundness :=
  (h.booth hz).move (h.seat hz) rfl

lemma same (hz : z ∈ keys n) :
    weight (E z) (perch a E z) = weight (E 0) (eqt a.p) := by
  rw [perch, h.hits hz zero_mem_delta, target, zero_mul, add_zero]

lemma price_perch (hz : z ∈ keys n) :
    Price (σ + tone) (perch a E z - eqt a.p) := by
  rw [← h.perch_zero, perch, perch, ← eqt_sub]
  exact eqt_price (h.fee hz zero_mem_delta)

lemma eye_eq (hz : z ∈ keys n) :
    eye (E z) (perch a E z) = eye (E 0) (eqt a.p) := by
  simp [eye, cross, h.same hz]

variable [OrbitTheory]

lemma stretch (hz : z ∈ keys n) : ∃ r : K,
    Price (σ + 0.01 * hVal) (r - 1) ∧
    depth (E z) r (perch a E z) = depth (E 0) 1 (eqt a.p) := by
  have d := (h.booth hz).price_scale (h.seat hz) mem_disc_self (h.price_perch hz)
  have s := Price.sub_trans (d.mono (by price [])) (h.quiet hz)
  let a' := dataAt (E z) (perch a E z)
  let b := dataAt (E 0) (eqt a.p)
  have c := ((h.stage hz).pure _ mem_disc_self).close
  have cb := ((h.booth mem_disc_self).pure _ mem_disc_self).close
  have pa : 0 < sq a' := sq_pos c
  have pb : 0 < sq b := sq_pos cb
  let w := weight (E 0) (eqt a.p)
  have pw : 0 < w := area_pos (mem_disc.mpr (mem_disc.mp cb).fst)
  have wp : Price 0 w :=
    (area_fair.bound _ (mem_disc.mpr (mem_disc.mp cb).fst)).mono (by simp)
  change Price _ (sq a' / K.sqrt (weight _ _) - sq b / K.sqrt w) at s
  rw [h.same hz, show weight (E 0) _ = w from rfl, ← sub_div] at s
  have sqcost : Price (σ + 0.01 * hVal) (sq a' - sq b) := by zprice [s, wp, pw]
  have low : Low 0 (sq a') := by
    have j := sq_fair.price_sub c ((h.stage hz).near _ mem_disc_self)
    rw [sq_eq] at j; change Price _ (sq a' - _) at j
    zprice [j, slope_exact]
  let r := K.sqrt (sq b / sq a')
  have eq : r ^ 2 = sq b / sq a' := K.sq_sqrt (div_nonneg pb.le pa.le)
  refine ⟨r, ?_, ?_⟩
  · have e : (r - 1) * (r + 1) = (sq b - sq a') / sq a' := by
      rw [sub_div, div_self pa.ne', ← eq]; ring
    have q : Price (σ + 0.01 * hVal) ((r - 1) * (r + 1)) := by rw [e]; zprice [sqcost, low]
    zprice +sign [q, show (1 : K) ≤ r + 1 from le_add_of_nonneg_left (K.sqrt_nonneg _)]
  · change (r ^ 2)⁻¹ * (sq a')⁻¹ = _ * (sq b)⁻¹
    rw [eq, div_eq_mul_inv, mul_inv, inv_inv, one_pow, inv_one, one_mul,
      mul_assoc, mul_inv_cancel₀ pa.ne', mul_one]

variable [IntegrationTheory] [EE.Theory]

private lemma shape_line (hz : z ∈ keys n) {r : K} (hr : r ≠ 0) (hL : L ≠ 0)
    (ht : t ∈ delta) :
    let q := eye (E 0) (eqt a.p) + t • (slope * DZ) • Pi.single 2 1
    (shapeQ (glass (E z) (perch a E z) DVal r L) q).col 1 = note a E L z t := by
  intro q
  have m : q ∈ disc DVal (eye (E z) (perch a E z)) := by
    rw [h.eye_eq hz]
    have d : Price 0 (Pi.single 2 1 : KV 4) := price_pi_iff.mpr fun i => by
      rw [Pi.single_apply]; split <;> zprice []
    exact add_mem_disc (by zprice [ht, slope_exact, d])
  have b := h.stage hz
  let y := eqt (stop a E z t)
  have hy : y ∈ disc DVal (perch a E z) := by
    rw [disc_eq (h.seat hz)]
    exact Box.equator_mem (h.near hz ht)
  have f : bot2 q = cross (E z) y := by
    unfold y cross; rw [h.hits hz ht]
    apply ext2
    · change _ + t * ((Round.Frame.slope * DZ) * 1) = _; rw [mul_one]; rfl
    · change 0 + t * ((Round.Frame.slope * DZ) * 0) = 0; simp
  have eq : q 2 = Orbit.area (value a E z t) := congrFun f 0
  rw [(b.window hr hL m).shape_eq, b.gram_glass hr m, f,
    show channel _ _ _ (cross _ y) = y from b.channel_equator hy,
    note, shape, eq, Matrix.mul_smul, Matrix.smul_mul]
  rfl

private lemma shape_jet (hz : z ∈ keys n) {r : K} (hr : r ≠ 0) (hL : L ≠ 0)
    (i k) :
    coeffZ (fun t => shapeQ (glass (E z) (perch a E z) DVal r L)
      (eye (E 0) (eqt a.p) + t • (slope * DZ) • Pi.single 2 1) i 1) k =
    coeffZ (note a E L z) k i :=
  Eq.trans (coeffZ_congr ⟨0, fun t ht =>
    congrFun (h.shape_line hz hr hL (by simpa [disc, delta] using ht)) i⟩ k)
    ((h.arc_note L hz).coeffZ_linear (LinearMap.proj i) k)

theorem match_jet (d : Price (σ + 1) (L - 1)) :
    ∃ z ∈ keys n, ∃ r, Price (σ + 0.01 * hVal) (r - 1) ∧
      JoinMat n (eye (E 0) (eqt a.p))
        (glass (E 0) (eqt a.p) DVal 1 1) (glass (E z) (perch a E z) DVal r L) := by
  obtain ⟨z, hz, j⟩ := h.tune d
  obtain ⟨r, p, b⟩ := h.stretch hz
  have l : L ≠ 0 := by zprice [d, h.cost]
  have hr : r ≠ 0 := by zprice [p, h.cost]
  have g := h.stage hz
  have g0 := h.booth mem_disc_self
  refine ⟨z, hz, r, p, (g0.screen one_ne_zero one_ne_zero).join
    (by rw [← h.eye_eq hz]; exact g.screen hr l) ?_
    (mul_ne_zero slope_pos.ne' (mon_pos DVal).ne') (fun i k hk => ?_)⟩
  · rw [g0.base_glass one_ne_zero mem_disc_self]
    simp only [eye, bot2_stack2, g0.channel_self, ← b]
    rw [← eye, ← h.eye_eq hz, g.base_glass hr mem_disc_self, eye, bot2_stack2, g.channel_self]
  · have m := h.shape_jet mem_disc_self one_ne_zero one_ne_zero i k
    rw [h.perch_zero] at m
    rw [m, h.shape_jet hz hr l, j k hk]

end Flute

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat
