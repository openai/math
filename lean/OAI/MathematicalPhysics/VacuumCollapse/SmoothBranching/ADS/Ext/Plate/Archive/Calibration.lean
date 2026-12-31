module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi

/-!
# Calibration check on the optical plate

Transfer of bounds through order two with the margin kept in archive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

/-!
## Respecting low-jet test boxes

Elementary representative lemmas to place phase points and directions
in the exact domains used by the checkpoint, including boundary values.
-/

section

variable [Zoom]
omit [Zoom] in
private theorem top_choice {n : ℕ} [Nonempty (Fin n)] (x : Hy (Fin n → ℝ)) :
    ∃ i, Ev (∀ j, |x j| ≤ |x i|) := by
  by_contra! h
  have e : Ev (∀ i, ¬∀ j, |x j| ≤ |x i|) :=
    Filter.eventually_all.mpr fun i => ev_not.mpr (h i)
  exact ev_const.mp (e.mono fun a => by
    obtain ⟨i, _, b⟩ := Finset.univ.exists_max_image (fun i => |x i|) Finset.univ_nonempty
    exact a i (fun j => b _ (Finset.mem_univ j)))

variable [GenericAPI.SizeTheory]

theorem size_fn {n : ℕ} [Nonempty (Fin n)] {z : Fin n → K} {x : Hy (Fin n → ℝ)}
    (h : Reads z x) : Reads (Cart.size z) ‖x‖ := by
  obtain ⟨i, hi⟩ := top_choice x
  have e : Cart.size z = |z i| := by
    refine le_antisymm ?_ ?_
    swap
    · have a := Cart.abs_coord_le_size z (Sigma.mk i ())
      exact a
    exact Cart.size_le_iff.mpr ⟨abs_nonneg _, fun ⟨j, _⟩ =>
      (h.apply j).abs.le (h.apply i).abs (hi.mono fun h => h j)⟩
  exact e ▸ (h.apply i).abs.congr (hi.mono fun b =>
    le_antisymm (norm_le_pi_norm x i) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr b))

private theorem size_pair (z : Pt K) :
    Cart.size z = max (Cart.size z.1) (Cart.size z.2) := by
  refine le_antisymm (Cart.size_le_iff.mpr ⟨le_max_of_le_left (Cart.size_nonneg _), ?_⟩)
    (max_le (Cart.size_le_iff.mpr ⟨Cart.size_nonneg _, ?_⟩)
      (Cart.size_le_iff.mpr ⟨Cart.size_nonneg _, ?_⟩))
  · rintro (i|i)
    · exact le_max_of_le_left (Cart.abs_coord_le_size z.1 i)
    · exact le_max_of_le_right (Cart.abs_coord_le_size z.2 i)
  · intro i
    have a := Cart.abs_coord_le_size z (Sum.inl i)
    exact a
  · intro i
    have a := Cart.abs_coord_le_size z (Sum.inr i)
    exact a

theorem size_pair_read {z : Pt K} {x : Hy (Pt ℝ)}
    (h : Reads z x) : Reads (Cart.size z) ‖x‖ :=
  size_pair z ▸ (size_fn h.fst).max (size_fn h.snd)

theorem rep_unit {n : ℕ} {v : Fin n → Pt K} (hv : ∀ i, Cart.size (v i) ≤ 1) :
    ∃ raw : Hy (Fin n → Pt ℝ), Reads v raw ∧ Ev (‖raw‖ ≤ 1) := by
  refine ⟨(fun i => (max 1 ‖rep v i‖)⁻¹ • rep v i), ?_, .of_forall ?_⟩
  · intro i
    have r := (Reads.rep v).apply i
    have e := Reads.one.max (size_pair_read r)
    rw [max_eq_left (hv i)] at e
    simpa only [inv_one, one_smul] using (e.inv one_ne_zero).smul r
  · intro _
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have h : 0 < max 1 ‖rep v i‖ := lt_max_of_lt_left zero_lt_one
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_le_iff₀ h, mul_one]
    exact le_max_right ..

omit [GenericAPI.SizeTheory] in
theorem half_read : Reads (1/2 : K) (1/2) :=
  Reads.one.div (Reads.ofNat 2) (by norm_num)

theorem rep_belt {z} (hz : z ∈ belt) :
    ∃ x : Hy (Pt ℝ), Reads z x ∧ Ev (1/2 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 2) := by
  let c : Hy ℝ := max (1/2) (min ‖rep z.2‖ 2)
  refine ⟨(rep z.1, (c / ‖rep z.2‖) • rep z.2), ?_, ?_⟩
  all_goals
    have p : 0 < Cart.size z.2 := (by norm_num : (0 : K) < 1/2).trans_le hz.1
    have r := size_fn (Reads.rep z.2)
  · have d : Reads (Cart.size z.2) c := by
      have e := half_read.max (r.min (Reads.ofNat 2))
      rwa [min_eq_left hz.2, max_eq_right hz.1] at e
    have e := (d.div r p.ne').smul (.rep z.2)
    rw [div_self p.ne', one_smul] at e
    exact (Reads.rep z.1).pair e
  · refine (r.ev_pos p).mono fun a => ?_
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_of_le_left (by norm_num)) a.le),
      div_mul_cancel₀ _ a.ne']
    exact ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩

end

/-!
## Compact tests for a spatially supported mix

Box geometry and reduction to the box by time translations,
for a regular field with the time symmetry and support conditions
in the archive.
-/

section

variable [Zoom]

/-- Region of the jet test. -/
def Box {F : Type} [Field F] [LinearOrder F] [Hall.Scalar F] (ν : F) (z : Pt F) : Prop :=
  |z.1 0| ≤ span ν ∧ Hall.radius z.1 ≤ 8

theorem span_read {ν : K} {N : Hy ℝ} (h : Reads ν N) (p : 0 < ν) :
    Reads (span ν) (span N) := ((Reads.ofNat 4).mul (Reads.real _)).div h p.ne'

theorem len (p) : Hall.length p = krad (p : Fin 3 → K) := (krad_def _).symm

theorem radius_read {x : Fin 4 → K} {y : Hy (Fin 4 → ℝ)} (h : Reads x y) :
    Reads (Hall.radius x) (Hall.radius y) := by
  rw [Hall.radius, len]
  exact Reads.krad (fun i => h.apply i.succ)

theorem read_box {ν : K} {N : Hy ℝ} (h : Reads ν N) (p : 0 < ν)
    {x : Hy (Pt ℝ)} (hx : Ev (Box N x)) (b : Ev (‖x.2‖ ≤ 2)) :
    ∃ z : Pt K, Reads z x := by
  apply Moderate.exists_norm_value
  apply ((span_read h p).max (Reads.ofNat 8)).moderate.of_bound
  refine .of_abs_le ((hx.and b).mono fun ⟨⟨a, r⟩, c⟩ => ?_)
  rw [abs_norm, Prod.norm_def]
  apply le_trans _ (le_abs_self _)
  refine max_le ?_ (le_max_of_le_right (c.trans (by norm_num)))
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by norm_num))).mpr
  intro i
  cases i using Fin.cases
  · exact le_max_of_le_left a
  · rename_i i
    exact le_max_of_le_right
      ((norm_le_pi_norm (Hall.spatialPart x.1) i).trans ((norm_le_rad _).trans r))

theorem reduce {ν : K} (p : 0 < ν) (x : K) :
    ∃ t, Turn ν t ∧ |x+t| < span ν := by
  obtain ⟨T, hT⟩ := ev_exists.mp (((Reads.rep ν).ev_pos p).mono fun i => turnR_reduceTime i (rep x))
  have r := ((Reads.ofNat 2).mul Reads.pi_const).div (Reads.rep ν) p.ne'
  obtain ⟨v, hv⟩ := read_bounded r (hT.mono And.right)
  have b := (hv.sub (.rep x)).congr (.of_forall (add_sub_cancel_left ..))
  refine ⟨_, turn_read (.rep ν) b (hT.mono And.left), ?_⟩
  rw [add_sub_cancel]
  refine (hv.abs.le r (hT.mono And.right)).trans_lt ?_
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by norm_num : (2:K) < 4) K.pi_pos) p

theorem radius_high {p} {x y : Fin 4 → K} (h : High p (y-x)) :
    High p (Hall.radius y - Hall.radius x) := by
  rw [Hall.radius, Hall.radius, len, len]
  obtain ⟨q, e, h⟩ := h
  exact ⟨q, e, Price.krad_sub (fun i => h i.succ)⟩

theorem belt_band [GenericAPI.SizeTheory] : belt ⊆ band := by
  rintro z ⟨l, u⟩
  have d : Low 0 (1/2 : K) :=
    (sub_zero (0:ℝ)) ▸ (ExactPrice.one.low.div (Price.ofNat 2) (by norm_num))
  refine ⟨Cart.price_size.mp ((Price.ofNat 2).of_le (Cart.size_nonneg _) u), ?_⟩
  intro h
  have e := (Cart.high_size.mpr h).abs_lt d
  rw [abs_of_pos (by norm_num : (0:K)<1/2)] at e
  exact e.not_ge (l.trans (le_abs_self _))

/-- Reduction of any jet to a jet in a box (strict time and spatial
bounds), or zero. -/
theorem box_reduce [GenericAPI.SizeTheory] {ν X : K} (p : 0 < ν) (hX : 0 < X)
    {f} (c : Confined X f) (h : Time ν f) {z} (hz : z ∈ belt) (n v) :
    iterZ n f z v = 0 ∨ ∃ x ∈ belt,
      |x.1 0| < span ν ∧ Hall.radius x.1 < 8 ∧ iterZ n f z v = iterZ n f x v := by
  have d : disc 0 z ⊆ slit :=
    Set.Subset.trans (disc_subset_band (belt_band hz) le_rfl) band_subset_slit
  by_cases b : Hall.radius z.1 < 8
  · obtain ⟨t, ht, e⟩ := reduce p (z.1 0)
    right
    refine ⟨shift t z, hz, by simpa [shift] using e, by rwa [radius_shift], ?_⟩
    have eq (x) : shift t x = x + (Pi.single 0 t, 0) :=
      Prod.ext rfl (add_zero _).symm
    rw [eq, ← iterZ_add_const]
    refine iterZ_congr ?_ _ _
    filter_upwards [disc_mem_nhdsZ 0] with x hx
    rw [← eq, h t ht x (d hx)]
  · left
    refine (iterZ_congr ?_ n v).trans (iterZ_const_zero ..)
    filter_upwards [disc_mem_nhdsZ 0] with x hx
    apply c x (d hx)
    unfold radius
    have e := (radius_high (x := z.1) (y := x.1) (mem_disc.mp hx).fst).abs_lt ExactPrice.one.low
    rw [abs_one] at e
    linarith only [b, (abs_lt.mp e).1, inv_pos.mpr hX]

end

/-!
## Transfer of the low-jet check

It is both necessary and sufficient to test these bounds on the real
representative in the archive, up to using a slightly stricter bound
for the necessity direction.
-/

section

variable [Zoom]

structure Snapshot (ν ε : K) (N E σ : Hy ℝ) (f : Fn K) (g : Hy (Fn ℝ)) : Prop where
  time : Reads ν N
  freq : 0 < ν
  cap : Reads ε E
  renders {z} {x : Hy (Pt ℝ)} {n} {v : Fin n → Pt K} {r : Hy (Fin n → Pt ℝ)} :
    z ∈ band → Reads z x → Reads v r →
      Reads (iterZ n f z v) (Render.iterZ σ n g x r)

namespace Snapshot
variable {ν ε : K} {N E σ : Hy ℝ} {f : Fn K} {g : Hy (Fn ℝ)}
  (h : Snapshot ν ε N E σ f g)

theorem make [TransferTheory] [FilterTheory] {w d : ℝ} {δ : K}
    (hf : Regular w f) (hg : ModelsOn f g band)
    (hd : ExactPrice d δ) (hs : Reads δ σ) (hp : 0 < d) (hw : w ≤ d)
    (ht : Reads ν N) (hn : 0 < ν) (he : Reads ε E) :
    Snapshot ν ε N E σ f g :=
  ⟨ht, hn, he, fun hz hx hv =>
    (hg.mono (disc_subset_band hz hf.nonneg)).render_iterZ (hf.hol _ hz) hs hd hp hw hx hv⟩

variable [GenericAPI.SizeTheory]
include h

theorem ingress {X : K} (hX : 0 < X) (hc : Confined X f) (ht : Time ν f)
    (hp : 0 ≤ ε) (t : Ev (CheckJets σ (span N) E g)) :
    Neat belt ε f := by
  intro z hz n hn v hv
  rcases box_reduce h.freq hX hc ht hz n v with e | ⟨w, hw, b, s, e⟩
  · simpa [e] using hp
  rw [e]
  obtain ⟨x, hx, m⟩ := rep_belt hw
  obtain ⟨r, hr, d⟩ := rep_unit hv
  have tm := (hx.fst.apply 0).abs.ev_lt (span_read h.time h.freq) b
  have sp := (radius_read hx.fst).ev_lt (Reads.ofNat 8) s
  refine (h.renders (belt_band hw) hx hr).abs.le h.cap ?_
  filter_upwards [m, d, tm, sp, t] with _ i d' t' s' c
  exact c _ i.1 i.2 t'.le s'.le n hn _ d'

theorem egress {ε' : K} (neat : Neat belt ε' f) (lt : ε' < ε) :
    Ev (CheckJets σ (span N) E g) := by
  unfold CheckJets
  refine ev_forall.mpr fun x => ev_imp.mpr fun lo => ev_imp.mpr fun hi =>
    ev_imp.mpr fun tm => ev_imp.mpr fun sp => ?_
  obtain ⟨z, hx⟩ := read_box h.time h.freq (tm.and sp) hi
  have r := size_fn hx.snd
  have hz : z ∈ belt := ⟨half_read.le r lo, r.le (Reads.ofNat 2) hi⟩
  suffices a : Ev (∀ n : Fin 3, ∀ v, ‖v‖ ≤ 1 → |Render.iterZ σ n g x v| ≤ E) from
    a.mono fun b n hn => b ⟨n, by omega⟩
  refine Filter.eventually_all.mpr fun n => ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  have m : Moderate ‖v‖ :=
    Reads.one.moderate.of_bound (.of_abs_le (hv.mono fun h => by simpa using h))
  obtain ⟨d, hd⟩ := m.exists_norm_value (A:= Fin n → Pt K)
  have db (i) : Cart.size (d i) ≤ 1 :=
    (size_pair_read (hd.apply i)).le .one (hv.mono fun h => (norm_le_pi_norm v i).trans h)
  have gt := (neat z hz n (by omega) d db).trans_lt lt
  exact ((h.renders (belt_band hz) hx hd).abs.ev_lt h.cap gt).mono fun h => h.le

end Snapshot

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
