module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Edges
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Budget
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set _root_.MeasureTheory MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}

/-! ## Isolation

On a linked pair the *closed* displacement box sees only the
link's atom. Indeed at any finite place that sees the box, an
integral prime power radius must fit, so that place must be over
the same prime by fineness. Archimedean places cannot see this
color by the cyclotomic reading (`noArch`).

Conversely a displacement from source to sink at a good place
forces a link, by alignment.
-/

private lemma unram_inertia (v : FPlace F) (h : F.Unram v.p) : v.inertiaOver ℚ = ⊥ := by
  rw [← Subgroup.card_eq_one, FPlace.card_inertiaOver]
  exact (Level.unram_iff_ramificationIdx v).mp h

private lemma ae_power (v : FPlace F) :
    ∀ᵐ d ∂gamma F (.finite v), 1 < exp d.t →
      ∃ k : ℕ, k ≠ 0 ∧ exp d.t = size v.p ^ k ∧
        (k = 1 → F.Unram v.p → d.g = v.frobOver ℚ) := by
  filter_upwards [ae_gamma_mem_deck v] with d hd
  intro h
  obtain ⟨j,hj,hg⟩ := hd
  rw [one_lt_exp_iff, hj, mul_pos_iff_of_pos_right (show 0 < Guard.period v from log_pos (one_lt_size v.p))] at h
  have hj' : 0 < j := by exact_mod_cast h
  lift j to ℕ using hj'.le
  refine ⟨j,by omega,?_,?_⟩
  · rw [hj, Int.cast_natCast, exp_nat_mul]
    exact congrArg (· ^ j) (exp_log (size_pos v.p))
  · rintro rfl hu
    rw [FPlace.mem_frobCoset, unram_inertia v hu, Subgroup.mem_bot, inv_mul_eq_one] at hg
    simpa using hg.symm

namespace Cell

def disp (y z : Cell F) := y.strip.set⁻¹ * z.strip.set

def jump (y z : Cell F) (q : Nat.Primes) : F.Time :=
  ⟨log (size q), y.ratio z⟩

variable {y z : Cell F} {q : Nat.Primes} {d x : F.Time}

lemma mem_disp (hx : x ∈ y.region) (hd : x*d ∈ z.region) : d ∈ y.disp z :=
  ⟨x⁻¹, by simpa using y.region_subset hx, x*d, z.region_subset hd, inv_mul_cancel_left ..⟩

lemma disp_spec (h : d ∈ y.disp z) : y.Touch z d.t ∧ d.g = y.ratio z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  change a⁻¹ ∈ y.strip.set at ha
  refine ⟨⟨_,ha.1, ?_⟩, ?_⟩
  · rw [TimeType.inv_t, TimeType.mul_t, neg_add_cancel_left]
    exact hb.1
  · have ha' : a.g = y.g⁻¹ := inv_eq_iff_eq_inv.mp ha.2
    rw [TimeType.mul_g, ha', hb.2]
    rfl

lemma measurable_disp (y z : Cell F) : MeasurableSet (y.disp z) :=
  (y.strip.compact.inv.mul z.strip.compact).measurableSet

lemma jump_mem (h : y.Hit z (log (size q))) (hx : x ∈ y.region) :
    x * y.jump z q ∈ z.region :=
  ⟨h _ (y.sub hx.1),by change x.g * (y.g⁻¹ * z.g) = _; rw [hx.2,mul_inv_cancel_left]⟩

lemma jump_disp (h : y.Hit z (log (size q))) : y.jump z q ∈ y.disp z :=
  have hm : (⟨y.mid,y.g⟩ : F.Time) ∈ y.region := ⟨y.mid_mem,rfl⟩
  mem_disp hm (jump_mem h hm)

end Cell

namespace Scene
variable (s : Scene S T bad R L X C W H δ)
include s

variable {y : I × Y} {z : J × Z} {q : Nat.Primes}

lemma radius {d} (hd : d ∈ (S.cell y).disp (T.cell z)) :
    exp d.t ∈ Icc (L/C) (C*L) :=
  s.g.touch_bounds (Cell.disp_spec hd).1

lemma radius_one {d} (hd : d ∈ (S.cell y).disp (T.cell z)) : 1 < exp d.t :=
  ((by norm_num : (1:ℝ) < 2).trans s.b.lower_div).trans_le (s.radius hd).1

private lemma ae_good (v : FPlace F) (hv : v.p ∉ bad) (h : √(C*L) < size v.p) :
    ∀ᵐ d ∂gamma F (.finite v), ∀ y z, d ∈ (S.cell y).disp (T.cell z) →
      d.t = log (size v.p) ∧ d.g = v.frobOver ℚ := by
  filter_upwards [ae_power v] with d hd'
  intro y z hd
  obtain ⟨k,hk,he,hg⟩ := hd' (s.radius_one hd)
  obtain ⟨hl,hr⟩ := s.radius hd
  have hk1 : k = 1 := by
    by_contra hn
    exact ((sqrt_lt' (size_pos _)).mp h).not_ge (calc
      _ ≤ size v.p ^ k := pow_le_pow_right₀ (one_lt_size _).le (by omega)
      _ ≤ _ := he.symm.trans_le hr)
  rw [hk1, pow_one] at he
  exact ⟨by rw [← he,log_exp], hg hk1 (s.unram _ hv)⟩

lemma ae_edge {w : Place F} (h : Good bad (C*L) w) :
    ∀ᵐ d ∂gamma F w, ∀ y z, d ∈ (S.cell y).disp (T.cell z) → 0 < s.g.flow bad y z := by
  obtain ⟨v,rfl,hv,hp⟩ := h
  filter_upwards [s.ae_good v hv hp] with d hd
  intro y z hm
  obtain ⟨ht,hg⟩ := hd y z hm
  obtain ⟨ht',hr⟩ := Cell.disp_spec hm
  rw [ht] at ht'
  refine Geom.Edge.pos (q:=v.p) ⟨hv,s.g.k_pos_of_mem (w:=.finite v) ?_⟩
  exact Cell.mem_links.mpr ⟨s.g.align _ _ _ ht', v,rfl,rfl,hg.symm.trans hr⟩

lemma ae_isolate (h : s.g.Edge bad y z q) (w : Place F) :
    ∀ᵐ d ∂gamma F w, d ∈ (S.cell y).disp (T.cell z) →
      w ∈ (S.cell y).links (T.cell z) q ∧ d = (S.cell y).jump (T.cell z) q := by
  have ht := h.hit
  have hb := s.g.hit_bounds ht
  cases w with
  | infinite w =>
    filter_upwards [ae_gamma_infinite_sq w] with d hd hm
    rw [(Cell.disp_spec hm).2] at hd
    exact (s.noArch q h.1 hb.2 _ (h.conj (s.unram q h.1)) hd).elim
  | finite v =>
    by_cases hq : v.p = q
    · subst q
      filter_upwards [s.ae_good v h.1 (s.b.sqrt_lt.trans_le hb.1)] with d hd hm
      obtain ⟨he,hg⟩ := hd y z hm
      have hr := (Cell.disp_spec hm).2
      exact ⟨Cell.mem_links.mpr ⟨ht,v,rfl,rfl,hg.symm.trans hr⟩,TimeType.ext he hr⟩
    filter_upwards [ae_power v] with d hd hm
    exfalso
    obtain ⟨k,hk,he,_⟩ := hd (s.radius_one hm)
    have he' : q.val = v.p.val ^ k :=
      s.g.touch_unique ht.touch (Cell.disp_spec hm).1 (exp_log (size_pos _))
        (by rw [Nat.cast_pow]; exact he)
    exact hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop q.prop).mp
      (he' ▸ dvd_pow_self _ hk)))

open scoped Classical

lemma gamma_disp (h : s.g.Edge bad y z q) (w : Place F) :
    (gamma F w).restrict ((S.cell y).disp (T.cell z)) =
      if w ∈ (S.cell y).links (T.cell z) q then
        ENNReal.ofReal (log (size q)) • Measure.dirac ((S.cell y).jump (T.cell z) q)
      else 0 := by
  split
  next hw =>
    obtain ⟨ht,v,rfl,rfl,hg⟩ := Cell.mem_links.mp hw
    let D := (S.cell y).disp (T.cell z)
    let E := {d : F.Time | d.t = log (size v.p)}
    have he : D =ᵐ[gamma F (.finite v)] (D ∩ E : Set F.Time) := by
      rw [_root_.Filter.eventuallyEqSet_iff]
      filter_upwards [s.ae_isolate h (.finite v)] with d hd
      exact ⟨fun hm => ⟨hm,by rw [(hd hm).2]; rfl⟩,And.left⟩
    have hm : MeasurableSet D := Cell.measurable_disp ..
    have hu : (gamma F (.finite v)).restrict E =
        ENNReal.ofReal (log (size v.p)) • Measure.dirac ((S.cell y).jump (T.cell z) v.p) := by
      rw [Cell.jump, ← hg]
      exact gamma_unram_log v (unram_inertia v (s.unram _ h.1))
    rw [Measure.restrict_congr_set he, ← Measure.restrict_restrict hm, hu,
      Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem (s:=D)
        ((ae_dirac_iff hm).mpr (Cell.jump_disp ht))]
  next hw =>
    rw [Measure.restrict_eq_zero, ← compl_compl ((S.cell y).disp (T.cell z))]
    change ∀ᵐ d ∂gamma F w, d ∉ (S.cell y).disp (T.cell z)
    exact (s.ae_isolate h w).mono fun _ hd hm => hw (hd hm).1

/-! ## Contact -/

omit s in
private lemma seam_eq {P Q : Profile} (h : P.Regular F) (w : Place F) (a : ℝ)
    (hp : ∀ x, P.down F x ≠ 0 → potential F w Q x = a) :
    seamContact F w P Q = F.mass w * (P.mu * a) := by
  rw [seamContact, h.atLevel.mu_eq, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : P.down F x = 0
  · simp [hx]
  · simp only [hp x hx]

private lemma edge_seam (h : s.g.Edge bad y z q) (w : Place F) :
    seamContact F w (S.P y) (T.Q z) =
      F.mass w * ((S.P y).mu *
        if w ∈ (S.cell y).links (T.cell z) q then weight q else 0) := by
  refine seam_eq (S.regP y) _ _ (fun x hx => ?_)
  have hm := S.downP_mem hx
  have hv : ∀ d ∉ (S.cell y).disp (T.cell z), (T.Q z).down F (x*d) = 0 := by
    intro d hd
    by_contra hn
    exact hd (Cell.mem_disp hm (T.downQ_mem hn))
  rw [potential, ← setIntegral_eq_integral_of_forall_compl_eq_zero hv, s.gamma_disp h]
  split
  · have he : ((S.cell y).jump (T.cell z) q).R = size q := exp_log (size_pos _)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
        (log_pos (one_lt_size q)).le, smul_eq_mul,
        T.downQ_eq (Cell.jump_mem h.hit hm), TimeType.mul_R, he, weight]
    have := x.R_pos
    have := size_pos q
    field_simp
  · simp

omit s in
private lemma contact_sum {P Q : Profile} (hp : P.Regular F) (hq : Q.Regular F)
    (ha : Apart P Q) (u : Finset (Place F))
    (hz : ∀ w ∉ u, seamContact F w P Q = 0) :
    P.contact Q = ∑ w ∈ u, seamContact F w P Q :=
  (hp.phase.hasSum_seamContact hq.phase ha.ae).tsum_eq.symm.trans (tsum_eq_sum hz)

lemma edge_contact (h : 0 < s.g.flow bad y z) :
    (S.P y).contact (T.Q z) = S.mass y * s.g.step bad y z := by
  obtain ⟨q,hq⟩ := s.g.edge_of_pos h
  rw [contact_sum (S.regP y) (T.regQ z) (s.apart y z) ((S.cell y).links (T.cell z) q)]
  · rw [hq.step_eq, Geom.k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [s.edge_seam hq, _root_.ite_eq_left hw, S.muP]
    ring
  · intro w hw
    rw [s.edge_seam hq, _root_.ite_eq_right hw, mul_zero, mul_zero]

private lemma nonedge_seam (h : ¬ 0 < s.g.flow bad y z) {w : Place F}
    (hw : Good bad (C*L) w) :
    seamContact F w (S.P y) (T.Q z) = 0 := by
  rw [seam_eq (S.regP y) w 0]
  · simp
  · intro x hx
    unfold potential
    rw [integral_eq_zero_of_ae, mul_zero]
    filter_upwards [s.ae_edge hw] with d hd
    by_contra hn
    exact h (hd _ _ (Cell.mem_disp (S.downP_mem hx) (T.downQ_mem hn)))

lemma cell_error (u : Finset (Place F))
    (hu : ∀ w ∉ u, Good bad (C*L) w) (y z) :
    |(S.P y).contact (T.Q z) - S.mass y * s.g.step bad y z| ≤
      ∑ w ∈ u, seamContact F w (S.P y) (T.Q z) := by
  rcases (s.g.flow_nonneg bad y z).eq_or_lt with h | h
  · have he : s.g.step bad y z = 0 := (mul_eq_zero.mp h.symm).resolve_left (T.pos z).ne'
    rw [he,mul_zero,sub_zero,abs_of_nonneg ((S.regP y).phase.contact_nonneg
      (T.regQ z).phase (s.apart y z).ae)]
    exact (contact_sum (S.regP y) (T.regQ z) (s.apart y z) u
      (fun w hw => s.nonedge_seam (not_lt.mpr h.ge) (hu w hw))).le
  · rw [s.edge_contact h, sub_self, abs_zero]
    exact Finset.sum_nonneg fun w _ => seamContact_nonneg
      (S.regP y).nonneg (T.regQ z).nonneg w

end Scene


open Guard Rank

section Pair

variable {v : FPlace F} {b : F.Time}

private lemma charge_single {P Q : Rx} {x x' : Point F}
    (hx : finPts v b P = {x}) (hx' : finPts v b Q = {x'}) :
    finCharge v b P Q =
      Guard.weight v (b.g • Place.finite v) P x * M v x x' := by
  have h : x ∈ finPts v b P := by rw [hx]; exact mem_singleton _
  rw [finCharge, tsum_eq_single ⟨x,h.1⟩]
  · simp [peak, hx']
  · rintro ⟨y,hy⟩ hn
    refine mul_eq_zero_of_left (by_contra ?_) _
    intro hw
    have : y ∈ finPts v b P := ⟨hy,(Guard.weight_pos ..).mp (pos_iff_ne_zero.mpr hw)⟩
    rw [hx] at this
    exact hn (Subtype.ext this)

private lemma of_active {p : Profile} {y} (h : y ∈ finPts v b (.ofSeam p)) :
    ∃ x, y = some x ∧ SameOrbit v b x ∧ 0 < p.down F x := by
  cases y with
  | none =>
    have : 0 < depth (b.g • Place.finite v) 0 none := h.2
    simp only [depth_zero,lt_self_iff_false] at this
  | some x => exact ⟨x,rfl,(mem_orbit v).mp (some_mem_points.mp h.1),h.2⟩

private lemma charges_pair {p q : Profile} {m n : ℝ≥0∞}
    (d : F.Time)
    (h : ∀ x x', SameOrbit v x x' → 0 < p.down F x → 0 < q.down F x' →
      x⁻¹ * x' = d ∧
      ENNReal.ofReal (p.down F x) * M v (some x) (some x') ≤ m ∧
      ENNReal.ofReal (q.down F x') * M v (some x) (some x') ≤ n) :
    Charges (.finite v) (.ofSeam p) (.ofSeam q) m n := by
  intro b
  by_cases hn : (finPts v b (.ofSeam p)).Nonempty ∧ (finPts v b (.ofSeam q)).Nonempty
  swap
  · exact ⟨(not_lt.mp (mt (finCharge_pos ..).mp hn)).trans bot_le,
      (not_lt.mp (mt (finCharge_pos ..).mp (mt And.symm hn))).trans bot_le⟩
  obtain ⟨⟨_,hx⟩,_,hx'⟩ := hn
  obtain ⟨x,rfl,ho,hp⟩ := of_active hx
  obtain ⟨x',rfl,ho',hp'⟩ := of_active hx'
  obtain ⟨he,h₁,h₂⟩ := h x x' (ho.symm.trans ho') hp hp'
  have eu : finPts v b (.ofSeam p) = {some x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => ?_⟩
    obtain ⟨z,rfl,hz,hz'⟩ := of_active hy
    have e := (h z x' (hz.symm.trans ho') hz' hp').1.trans he.symm
    exact congrArg some (inv_injective (mul_right_cancel e))
  have eu' : finPts v b (.ofSeam q) = {some x'} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx',fun y hy => ?_⟩
    obtain ⟨z,rfl,hz,hz'⟩ := of_active hy
    exact congrArg some (mul_left_cancel ((h x z (ho.symm.trans hz) hp hz').1.trans he.symm))
  rw [charge_single eu eu', charge_single eu' eu, M_comm v (some x')]
  exact ⟨h₁,h₂⟩

end Pair

namespace Scene
variable (s : Scene S T bad R L X C W H δ)
include s

variable {y : I × Y} {z : J × Z} {q : Nat.Primes} {v : FPlace F}

open scoped Classical

private lemma mixed (he : s.g.Edge bad y z q)
    (hv : Place.finite v ∈ (S.cell y).links (T.cell z) q)
    {x x'} (ho : SameOrbit v x x')
    (hx : x ∈ (S.cell y).region) (hx' : x' ∈ (T.cell z).region) :
    x⁻¹ * x' = (S.cell y).jump (T.cell z) q ∧
      M v (some x) (some x') = ENNReal.ofReal (x.R * log (size q)) := by
  let d := x⁻¹ * x'
  have hd : d ∈ (S.cell y).disp (T.cell z) :=
    Cell.mem_disp hx (by rwa [mul_inv_cancel_left])
  have hn : x ≠ x' := ne_of_apply_ne TimeType.t
    (hx.1.2.trans ((s.g.lt y z).trans hx'.1.1)).ne
  have e := congrArg (fun μ : Measure F.Time => μ {d}) (s.gamma_disp he (.finite v))
  rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_self_of_subset_left
        (singleton_subset_iff.mpr hd), _root_.ite_eq_left hv, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply] at e
  rw [M_eq_gamma v ho hn]
  by_cases hj : (S.cell y).jump (T.cell z) q ∈ ({d} : Set F.Time)
  · rw [indicator_of_mem hj, Pi.one_apply, mul_one] at e
    exact ⟨(mem_singleton_iff.mp hj).symm, by rw [e, ENNReal.ofReal_mul x.R_pos.le]⟩
  · have h := M_pos v (some x) (some x')
    rw [M_eq_gamma v ho hn, e, indicator_of_notMem hj, mul_zero, mul_zero] at h
    exact (lt_irrefl _ h).elim

private lemma edge_charges (he : s.g.Edge bad y z q)
    (hv : Place.finite v ∈ (S.cell y).links (T.cell z) q) :
    Charges (.finite v) (.ofSeam (S.P y)) (.ofSeam (T.sink H z))
      (ENNReal.ofReal (S.tip q y)) (ENNReal.ofReal (T.toll H q z)) := by
  refine charges_pair ((S.cell y).jump (T.cell z) q) ?_
  intro x x' ho hp hq
  have hx := S.downP_mem hp.ne'
  rw [Sides.sink, Profile.down_smul] at hq ⊢
  have hx' := T.downQ_mem (right_ne_zero_of_mul hq.ne')
  obtain ⟨hd,hm⟩ := s.mixed he hv ho hx hx'
  rw [hm, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hq.le,
    S.downP_eq hx, T.downQ_eq hx']
  refine ⟨hd, ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal (le_of_eq ?_)⟩
  · rw [← mul_assoc, mul_comm (S.ρ y)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx.1.2.le) (S.pos y).le)
      (log_pos (one_lt_size q)).le
  · have hr : x'.R = x.R * size q := by
      nth_rw 1 [show x' = x * (S.cell y).jump (T.cell z) q by rw [← hd, mul_inv_cancel_left]]
      rw [TimeType.mul_R]
      exact congrArg (x.R * ·) (exp_log (size_pos q))
    rw [hr, Sides.toll, Graph.weight]
    have := x.R_pos
    have := size_pos q
    field_simp

private lemma edge_budget (he : s.g.Edge bad y z q)
    {w} (hw : w ∈ (S.cell y).links (T.cell z) q) {h : ℝ} (hh : 0 ≤ h) :
    Guard.Budget w (.ofSeam (h • S.P y)) (.ofSeam (T.sink H z))
      (ENNReal.ofReal (T.toll H q z + h*S.tip q y)) := by
  obtain ⟨_,v,rfl,_⟩ := Cell.mem_links.mp hw
  have hc := (s.edge_charges he hw).smul hh zero_le_one
  rw [one_smul, ENNReal.ofReal_one, one_mul] at hc
  rw [Rx.ofSeam_smul]
  refine hc.budget ?_
  rw [ENNReal.ofReal_add (T.toll_pos s.b.h0 q z).le (mul_nonneg hh (S.tip_pos q y).le),
    ENNReal.ofReal_mul hh, add_comm]

omit s in
private lemma scale_contact (w : Place F) (p q : Profile) (a : ℝ) :
    seamContact F w p (a • q) = a * seamContact F w p q := by
  simp only [seamContact, potential, Profile.down_smul, integral_const_mul]
  simp only [mul_left_comm _ a, integral_const_mul]

lemma sink_seam (he : s.g.Edge bad y z q) (w : Place F) :
    seamContact F w (S.P y) (T.sink H z) =
      if w ∈ (S.cell y).links (T.cell z) q then (S.P y).mu * (F.mass w * T.toll H q z)
      else 0 := by
  rw [Sides.sink, scale_contact, s.edge_seam he, Sides.toll]
  split <;> ring

lemma guarded (g : Bip I J Y Z δ) (hf : g.f = s.g.flow bad) (y) :
    Guarded g F H y (S.P y) (fun z => T.sink H z) := by
  unfold Guarded
  rw [hf]
  have hex (z) : ∃ q, 0 < s.g.flow bad y z → s.g.Edge bad y z q := by
    by_cases h : 0 < s.g.flow bad y z
    · obtain ⟨q,hq⟩ := s.g.edge_of_pos h
      exact ⟨q,fun _ => hq⟩
    · exact ⟨⟨2,Nat.prime_two⟩,fun he => (h he).elim⟩
  choose v hv using hex
  refine ⟨fun z => (S.cell y).links (T.cell z) (v z),
    (fun _ _ hn => s.g.disjoint_links hn ..), fun z hz => ?_⟩
  have he := hv z hz
  have ht := (T.toll_pos s.b.h0 (v z) z).le
  have hd := (S.tip_pos (v z) y).le
  refine ⟨_, _, ht, hd, ?_, ?_, fun w hw => ?_, fun w hw => ?_,
    fun w hw h hh => s.edge_budget he hw hh.1.le⟩
  · rw [he.flow_eq, ← mul_assoc]; rfl
  · exact (mul_le_of_le_one_right (add_nonneg ht hd) (s.g.k_le (v z) y z)).trans
      ((s.g.duration_le s.b he.hit).trans
        (mul_le_of_le_one_left s.b.h0.le (by linarith only [s.b.d_le])))
  · rw [s.sink_seam he, _root_.ite_eq_left hw]
  · rw [s.sink_seam he, _root_.ite_eq_right hw]

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
