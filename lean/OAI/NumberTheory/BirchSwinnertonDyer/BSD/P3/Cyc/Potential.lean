module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Splitting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge WeilGroup
open Filter MeasureTheory
variable {p : Nat.Primes}

public lemma volume_right :
    Measure.IsMulRightInvariant (volume : Measure (WeilGroup p)) := by infer_instance

public section

variable {a b : WithTop ℝ} {r c : ℝ}

def cap (c : ℝ) (a : WithTop ℝ) : ℝ :=
  (min ↑c a).untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))

lemma coe_cap (c : ℝ) (a : WithTop ℝ) : (cap c a : WithTop ℝ) = min ↑c a :=
  WithTop.coe_untop _ _

lemma le_cap : r ≤ cap c a ↔ r ≤ c ∧ ↑r ≤ a := by
  rw [← WithTop.coe_le_coe, coe_cap, le_min_iff, WithTop.coe_le_coe]

lemma cap_add_le (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cap c (a+b) ≤ cap c a + cap c b := by
  rw [← WithTop.coe_le_coe, WithTop.coe_add, coe_cap, coe_cap, coe_cap]
  have hz := WithTop.coe_nonneg.mpr hc
  rcases le_total (↑c) a with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (le_add_of_nonneg_right (le_min hz hb))
  rcases le_total (↑c) b with h'|h'
  · rw [min_eq_left h']
    exact (min_le_left ..).trans (le_add_of_nonneg_left (le_min hz ha))
  rw [min_eq_right h, min_eq_right h']
  exact min_le_right ..

lemma cap_sum_le {ι : Type*} (s : Finset ι) (hc : 0 ≤ c) {f : ι → WithTop ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    cap c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cap c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ← WithTop.coe_le_coe, coe_cap]; exact min_le_right ..
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (cap_add_le hc (hf _) (Finset.sum_nonneg (fun i _ => hf i))).trans (by gcongr)

@[expose] def scale (p : Nat.Primes) (d : ℤ) : ℝ := (p : ℝ)^(-d)

lemma scale_pos (d) : 0 < scale p d := zpow_pos (zero_lt_one.trans (p_gt p)) _

namespace Chart

variable (A : Chart p) {x y z : WeilGroup p}

@[expose] def contact (c : ℝ) (x y : WeilGroup p) :=
  cap c (v (x.hatTilt A.t - y.hatTilt A.t))

lemma le_contact : r ≤ A.contact c x y ↔
    r ≤ c ∧ ↑r ≤ v (x.hatTilt A.t - y.hatTilt A.t) := le_cap

lemma contact_le : A.contact c x y ≤ c := (A.le_contact.mp le_rfl).1

lemma contact_le_v : ↑(A.contact c x y) ≤ v (x.hatTilt A.t - y.hatTilt A.t) :=
  (A.le_contact.mp le_rfl).2

lemma contact_mono (h : r ≤ c) : A.contact r x y ≤ A.contact c x y :=
  A.le_contact.mpr ⟨A.contact_le.trans h, A.contact_le_v⟩

lemma contact_nonneg (hc : 0 ≤ c) : 0 ≤ A.contact c x y := A.le_contact.mpr ⟨hc,v_nonneg _⟩

lemma contact_comm (c x y) : A.contact c x y = A.contact c y x := by
  unfold contact
  rw [← neg_sub (y.hatTilt A.t), v.map_neg]

lemma contact_trans (h : r ≤ A.contact c x y) (h' : r ≤ A.contact c y z) :
    r ≤ A.contact c x z := by
  rw [le_contact] at *
  exact ⟨h.1, le_v_sub_trans h.2 h'.2⟩

lemma contact_eq (h : c ≤ A.contact c x y) (z) : A.contact c x z = A.contact c y z :=
  le_antisymm
    (A.contact_trans (A.contact_le.trans ((A.contact_comm ..) ▸ h)) le_rfl)
    (A.contact_trans (A.contact_le.trans h) le_rfl)

lemma eventually_contact (c x) : ∀ᶠ y in nhds x, c ≤ A.contact c y x :=
  ((continuous_hatTilt A.t).continuousAt.eventually (eventually_v_sub c _)).mono
    fun _ hy => A.le_contact.mpr ⟨le_rfl,hy⟩

lemma loc_rows (c) : IsLocallyConstant (A.contact c) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => ?_)
  filter_upwards [A.eventually_contact c x] with y hy
  exact funext (A.contact_eq hy)

lemma loc_contact (c x) : IsLocallyConstant (A.contact c x) := by
  rw [show A.contact c x = fun y => A.contact c y x from funext (A.contact_comm c x)]
  exact (A.loc_rows c).comp (fun f => f x)

lemma stable_contact (c x) : A.Stable (A.contact c x) := by
  intro g hg y
  unfold contact
  rw [hatTilt_mul, RingAut.mul_apply, (A.hat_self_iff g).mpr hg]

lemma separation {s t : Set (WeilGroup p)} (hs : IsCompact s) (ht : IsCompact t)
    (hne : ∀ x ∈ s, ∀ y ∈ t, x⁻¹*y ∉ A.H) :
    ∃ c : ℝ, ∀ x ∈ s, ∀ y ∈ t, v (x.hatTilt A.t - y.hatTilt A.t) ≤ ↑c := by
  by_cases h : (s ×ˢ t).Nonempty
  · let f (x y : WeilGroup p) := x.hatTilt A.t - y.hatTilt A.t
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := (hs.prod ht).exists_isMinOn h (f := fun z => ‖(f z.1 z.2).val‖)
      (by unfold f; fun_prop)
    have hn : f x y ≠ 0 := sub_ne_zero.mpr
      (Ne.symm (mt (A.hat_eq y x).mp (hne x hx y hy)))
    obtain ⟨r,hr⟩ := v_real hn
    exact ⟨r, fun a ha b hb => (v_le_iff.mpr (hm (show (a,b) ∈ s ×ˢ t from ⟨ha,hb⟩))).trans_eq hr⟩
  · exact ⟨0, fun x hx y hy => (h ⟨(x,y),hx,hy⟩).elim⟩

end Chart

section Volume

lemma vol_deg (d : ℤ) : volume.real {g : WeilGroup p | g.deg = d} = 1 := by
  simp [measureReal_def, volume_deg]

variable {K : Type*} [Fintype K] [Group K] (f : WeilGroup p →* K) (hf : IsLocallyConstant f)

@[expose] def cell (d : ℤ) (u : K) : Set (WeilGroup p) := {g | g.deg = d ∧ f g = u}
omit [Fintype K] in
lemma vol_cell_eq (x y : WeilGroup p) :
    volume.real (cell f x.deg (f x)) = volume.real (cell f y.deg (f y)) := by
  rw [measureReal_def, measureReal_def, ← measure_preimage_mul volume (x*y⁻¹)]
  congr 2
  ext z; simp [cell, mul_assoc]
  rw [neg_add_eq_zero, inv_mul_eq_one]
  exact and_congr eq_comm eq_comm

include hf

omit [Fintype K] in
lemma compact_cell (d u) : IsCompact (cell f d u) :=
  (isCompact_deg d).inter_right (hf.isClopen_fiber u).isClosed

lemma sum_vol_cell (d) : ∑ u, volume.real (cell f d u) = 1 := by
  rw [← measureReal_iUnion_fintype _ (fun u => (compact_cell f hf d u).measurableSet)
    (fun u => (compact_cell f hf d u).measure_lt_top.ne)]
  · convert! vol_deg (p := p) d using 2
    ext; simp [cell]
  · exact fun _ _ h => Set.disjoint_left.mpr fun _ ha hb => h (ha.2.symm.trans hb.2)

lemma vol_cell_lower (x : WeilGroup p) :
    1 ≤ Fintype.card K * volume.real (cell f x.deg (f x)) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← sum_vol_cell f hf x.deg]
  refine Finset.sum_le_sum (fun u _ => ?_)
  rcases Set.eq_empty_or_nonempty (cell f x.deg u) with h | ⟨y,he,rfl⟩
  · rw [h, measureReal_empty]; positivity
  · rw [vol_cell_eq f x y, he]

lemma vol_cell {d} (h : ∀ u, (cell f d u).Nonempty) (u) :
    Fintype.card K * volume.real (cell f d u) = 1 := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← sum_vol_cell f hf d]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  obtain ⟨x,rfl,rfl⟩ := h u
  obtain ⟨y,he,rfl⟩ := h w
  rw [vol_cell_eq f x y, he]

end Volume

lemma v_phi_ge (z : TiltInt p) (j : ℤ) (r : ℝ) :
    ↑(r * (p:ℝ)^j) ≤ v ((TiltInt.phi ^ j) z) ↔ ↑r ≤ v z := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨s,hs⟩ := v_real hz
  rw [hs, v_eq, v_phi hs j, WithTop.coe_le_coe, WithTop.coe_le_coe,
    mul_le_mul_iff_left₀ (zpow_pos (zero_lt_one.trans (p_gt p)) _)]

lemma phi_smul (g : Gp p) (z : TiltInt p) (j : ℤ) :
    g • ((TiltInt.phi ^ j) z) = (TiltInt.phi ^ j) (g • z) :=
  ringAut_intertwine TiltInt.phi TiltInt.phi (g • ·)
    (fun x => smul_pow' g x _) j z

lemma v_hat_sub_ge {x y : WeilGroup p} (h : y.deg = x.deg) (z : TiltInt p) (r : ℝ) :
    ↑(r * scale p x.deg) ≤ v (x.hatTilt z - y.hatTilt z) ↔
      ↑r ≤ v (gal x • z - gal y • z) := by
  rw [hatTilt_apply, hatTilt_apply, h, phi_smul, phi_smul, ← map_sub, scale, v_phi_ge]

@[expose] def χn (n : ℕ) : WeilGroup p →* (ZMod ((p:ℕ)^n))ˣ :=
  (Units.map (PadicInt.toZModPow n).toMonoidHom).comp χ.toMonoidHom

lemma χn_val (n) (x : WeilGroup p) : (χn n x).val = PadicInt.toZModPow n (χ x).val := rfl

/-- Canonical cap at level n in degree d. -/
@[expose] def cutoff (p : Nat.Primes) (d : ℤ) (n : ℕ) : ℝ :=
  (p:ℝ)^n * depth p * scale p d

lemma cutoff_pos (d n) : 0 < cutoff p d n :=
  mul_pos (mul_pos (pow_pos (zero_lt_one.trans (p_gt p)) _) (depth_pos p)) (scale_pos _)

lemma cutoff_bot {x y : WeilGroup p} (h : y.deg = x.deg) (n : ℕ) :
    cutoff p x.deg n ≤ (⊥ : Chart p).contact (cutoff p x.deg n) x y ↔ χn n x = χn n y := by
  rw [Chart.le_contact, and_iff_right le_rfl, Chart.bot_t, cutoff, v_hat_sub_ge h,
    param_smul, param_smul, sub_sub_sub_cancel_right, v_epsPow_ge, Units.ext_iff, χn_val, χn_val]

lemma loc_χn (n : ℕ) : IsLocallyConstant (χn (p := p) n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [(isOpen_deg x.deg).mem_nhds (x := x) rfl,
    (⊥ : Chart p).eventually_contact (cutoff p x.deg n) x] with y hy h
  rw [Chart.contact_comm, cutoff_bot hy] at h
  exact h.symm

lemma card_units (n) :
    (Fintype.card (ZMod ((p:ℕ)^(n+1)))ˣ : ℝ) = (p:ℝ)^n * ((p:ℝ)-1) := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ p.2, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub p.2.one_lt.le, Nat.cast_one]

end -- public

namespace Chart

public lemma integr_contact (A : Chart p) {s : Set (WeilGroup p)} (hs : IsCompact s) (c x) :
    IntegrableOn (A.contact c x) s :=
  (A.loc_contact c x).continuous.continuousOn.integrableOn_compact hs

private lemma lower_bot (x : WeilGroup p) (n : ℕ) :
    n * (depth p * scale p x.deg) ≤
      ∫ y in {y : WeilGroup p | y.deg = x.deg}, (⊥ : Chart p).contact (cutoff p x.deg n) x y := by
  let A : Chart p := ⊥
  let c := cutoff p x.deg
  let w := depth p * scale p x.deg
  let s := {y : WeilGroup p | y.deg = x.deg}
  have hw : 0 < w := mul_pos (depth_pos p) (scale_pos _)
  have hi (m) := A.integr_contact (isCompact_deg x.deg) (c m) x
  induction n with
  | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact integral_nonneg (fun _ => A.contact_nonneg (cutoff_pos _ _).le)
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      refine (add_le_add le_rfl ih).trans ?_
      rw [← le_sub_iff_add_le, ← integral_sub (hi _) (hi _)]
      let M := Fintype.card (ZMod ((p:ℕ)^(n+1)))ˣ
      have diff : c (n+1) - c n = M * w := by
        unfold c cutoff M w
        rw [card_units, pow_succ]
        ring
      let t := cell (χn (n+1)) x.deg (χn (n+1) x)
      have ht : IsCompact t := compact_cell _ (loc_χn _) _ _
      have hs : t ⊆ s := fun _ h => h.1
      refine le_trans ?_ (setIntegral_mono_set ((hi (n+1)).sub (hi n))
        (Eventually.of_forall fun y => sub_nonneg.mpr (A.contact_mono (by
          rw [← sub_nonneg, diff]; positivity))) (Eventually.of_forall hs))
      have htw : w ≤ ∫ _y in t, (M:ℝ)*w := by
        rw [setIntegral_const, smul_eq_mul, ← mul_assoc, mul_comm _ (M:ℝ)]
        exact le_mul_of_one_le_left hw.le (vol_cell_lower _ (loc_χn _) x)
      refine htw.trans (setIntegral_mono_on
        (continuous_const.continuousOn.integrableOn_compact ht)
        (((hi _).sub (hi _)).mono_set hs) ht.measurableSet (fun y hy => ?_))
      exact diff.ge.trans (sub_le_sub ((cutoff_bot hy.1 _).mpr hy.2.symm) A.contact_le)

private lemma right (f : WeilGroup p → ℝ) (d) {g : WeilGroup p} (h : g.deg = 0) :
    ∫ y in {y | deg y = d}, f (y*g) = ∫ y in {y | deg y = d}, f y := by
  rw [← (measurePreserving_mul_right volume g).setIntegral_preimage_emb
    (Homeomorph.mulRight g).measurableEmbedding f]
  simp [h]

/-- Lower slope on a full degree fiber. -/
public theorem lower (A : Chart p) (x : WeilGroup p) (n : ℕ) :
    n * (A.wt * scale p x.deg) ≤
      ∫ y in {y : WeilGroup p | y.deg = x.deg}, A.contact (cutoff p x.deg n) x y := by
  let U := reps ⊥ A
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < Fintype.card U.ι by positivity)).mp
  have he : depth p = Fintype.card U.ι * A.wt := by
    rw [← bot_wt]
    exact wt_split bot_le U
  rw [mul_left_comm, ← mul_assoc (Fintype.card U.ι : ℝ) A.wt, ← he]
  refine (lower_bot x n).trans ?_
  let s := {y : WeilGroup p | y.deg = x.deg}
  have hs := isCompact_deg (p := p) x.deg
  let c := cutoff p x.deg n
  let f (i : U.ι) (y) := A.contact c x (y*U.elt i)
  have hi (i) : IntegrableOn (f i) s :=
    ((A.loc_contact c x).continuous.comp
      (continuous_id.mul continuous_const)).continuousOn.integrableOn_compact hs
  calc
    _ ≤ ∫ y in s, ∑ i, f i y := by
      refine integral_mono (integr_contact _ hs _ _) (integrable_finsetSum _ (fun i _ => hi i))
        (fun y => ?_)
      rw [contact, val_split bot_le U]
      exact cap_sum_le _ (cutoff_pos _ _).le (fun i => v_nonneg _)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i), ← nsmul_eq_mul, ← Finset.card_univ,
        ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i _ => right (A.contact c x) x.deg (U.mem i).1

/-- Logarithmic lower bound for right H-invariant clopen pieces. -/
public theorem piece_lower (A : Chart p) {s : Set (WeilGroup p)} {d : ℤ}
    (hs : IsClopen s) (hd : ∀ x ∈ s, deg x = d) (he : A.Stable (· ∈ s)) :
    ∃ b : ℝ, ∀ x ∈ s, ∀ n : ℕ,
      (n-b) * (A.wt * scale p d) ≤ ∫ y in s, A.contact (cutoff p d n) x y := by
  let t := {y : WeilGroup p | y.deg = d}
  let u := t \ s
  have ht := isCompact_deg (p := p) d
  have hcs : IsCompact s := ht.of_isClosed_subset hs.isClosed (fun _ => hd _)
  have hcu : IsCompact u := ht.inter_right hs.isOpen.isClosed_compl
  obtain ⟨c,hc⟩ := A.separation hcs hcu (fun x hx y hy hg => by
    have hm := (he _ hg x).mpr hx
    rw [mul_inv_cancel_left] at hm
    exact hy.2 hm)
  refine ⟨volume.real u * c / (A.wt * scale p d), fun x hx n => ?_⟩
  have hl := A.lower x n
  rw [hd x hx, show {y | deg y = d} = s ∪ u from (Set.union_sdiff_cancel (show s ⊆ t from fun _ => hd _)).symm,
    setIntegral_union Set.disjoint_sdiff_right hcu.measurableSet (A.integr_contact hcs _ _)
      (A.integr_contact hcu _ _)] at hl
  rw [sub_mul, div_mul_cancel₀ _ (mul_pos A.pos (scale_pos _)).ne', sub_le_iff_le_add,
    ← smul_eq_mul _ c, ← setIntegral_const]
  exact hl.trans (add_le_add le_rfl (setIntegral_mono_on (A.integr_contact hcu _ _)
    (continuous_const.continuousOn.integrableOn_compact hcu) hcu.measurableSet
    (fun y hy => WithTop.coe_le_coe.mp (A.contact_le_v.trans (hc x hx y hy)))))

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
