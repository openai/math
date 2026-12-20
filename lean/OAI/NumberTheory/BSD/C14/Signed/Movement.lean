module

public import OAI.NumberTheory.BSD.C14.Signed.Spec
public import OAI.NumberTheory.BSD.C14.Signed.Hop
import OAI.NumberTheory.ShaFiniteness.Flags.Rare

/-!
# Small movements and shielding

Absorbing separator + gauge:
* rare controls move the separating cut little;
* gliding over a box word moves the corresponding guard flag little
  for good keys. The resulting average estimate is the movement
  condition we need for a shield.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Signed
open ShaFiniteness HeckeWeil.AR
open scoped BigOperators

universe v
variable {σ : Type v} {B : Bank σ} {p : Param} {s : Separator p B} {M : Gauge B}

/-- Size of the movement by a gate. -/
def swing (g : Gate) (x : B.X) : ℝ := dist x (B.act g x)

lemma swing_approx (g : Gate) (x y : B.X) :
    swing g x ≤ 2 * dist x y + swing g y := by
  have h := dist_triangle4 x y (B.act g y) (B.act g x)
  rw [B.dist_act, dist_comm y x] at h
  unfold swing
  linarith

lemma swing_mul (g h : Gate) (x : B.X) :
    swing (g*h) x ≤ swing g x + swing h x := by
  unfold swing
  rw [B.act_mul]
  exact (dist_triangle _ (B.act g x) _).trans (by rw [B.dist_act])

lemma swing_guard (s : Separator p B) (g : Gate) {x : B.X} (hx : B.act g x = x) :
    swing g (guardFlag s x) ≤ swing g (indic s.X) := by
  unfold swing guardFlag
  rw [B.act_cadd, B.act_dil, hx]
  exact (dist_cadd_le ..).trans (by rw [dist_self, zero_add])

lemma dist_guard (s : Separator p B) (x y : B.X) :
    dist (guardFlag s x) (guardFlag s y) ≤ p.X * dist x y :=
  (dist_cadd_le ..).trans (by rw [dist_self, add_zero, dist_dil p.X_pos.le])

lemma swing_guard_approx (s : Separator p B) (g : Gate) (x y : B.X) :
    swing g (guardFlag s x) ≤
      2 * (p.X * dist x y) + swing g (guardFlag s y) :=
  (swing_approx _ _ (guardFlag s y)).trans (by gcongr; exact dist_guard ..)

lemma d1_dist (x y : B.X) : d1 x y ≤ dist x y := by
  simpa [B.rate_eq] using d1_le x y

lemma swing_fresh (s : Separator p B) (M : Gauge B)
    {J : Finset ℕ} {g : Gate} (sub : s.I ⊆ J) (hg : g.On J)
    (v : Reg p.Γ) (d : Disjoint v.bits J) :
    swing g (guardFlag s (M.read v)) = swing g (indic s.X) := by
  have hr := (M.read_on v.balanced v.dep).dil p.X
  have hi : B.On (bits J) (indic s.X) :=
    Bank.on_indic.mpr (s.here.mono (bits_mono sub))
  unfold swing guardFlag
  rw [B.act_cadd, hr.act_fix hg (disjoint_bits.mpr d.symm)]
  exact B.dist_ext (disjoint_bits.mpr d) hr hi (hi.act_bits hg)

/-- Absorb at a nearby flag, at movement cost at most `2∙X^(-.25)`. -/
lemma absorb_near (ha : s.Absorbs M.toMeter)
    {J : Finset ℕ} (d : Disjoint J s.I)
    {α : Type} {r : TapeBits → α} (hr : Balanced r) (dep : DependsOn r J)
    (f : α → p.Γ)
    {x : B.X} (near : dist x (M.read r) ≤ p.P ^ (-0.1 : ℝ)) :
    swing (s.y.subGate (f ∘ r)) (guardFlag s x) ≤ 2 * p.X ^ (-0.25 : ℝ) := by
  refine (swing_guard_approx _ _ _ (M.read r)).trans ?_
  exact le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left near p.X_pos.le) (by norm_num))
    (ha d.symm hr dep f)) (by money)

/-- Shifts by a rare control hardly move the cut, by applying the
absorption property twice after adding a fresh register. -/
lemma rare (ha : s.Absorbs M.toMeter)
    {J : Finset ℕ} (d : Disjoint J s.I)
    {f : TapeBits → p.Γ} (dep : DependsOn f J)
    (low : prob (fun w => f w ≠ 0) ≤ p.P ^ (-1 : ℝ)) :
    swing (s.y.subGate f) (indic s.X) ≤ 3 * p.X ^ (-0.25 : ℝ) := by
  obtain ⟨v, dv⟩ := reg_Γ_exists p (s.I ∪ J)
  have on : (s.y.subGate f).On (s.I ∪ J : Finset ℕ) :=
    Reg.subGate_on (fun _ h => Finset.mem_union_left _ (s.sub h))
      (fun _ _ h => dep (fun _ a => h _ (Finset.mem_union_right _ a)))
  rw [← swing_fresh s M Finset.subset_union_left on v dv]
  obtain ⟨dvi, dvj⟩ := Finset.disjoint_union_right.mp dv
  let r : TapeBits → p.Γ := fun w => v w + f w
  have br : Balanced r := by
    have e : r = fun w => v ((v.subGate f)⁻¹ w) :=
      funext fun w => ((Reg.control dvj dep).apply_subGate_inv w).symm
    rw [e]; exact v.balanced.gate _
  have dr : DependsOn r (v.bits ∪ J : Finset ℕ) :=
    fun _ _ h => congrArg₂ (· + ·)
      (v.dep (fun _ a => h _ (Finset.mem_union_left _ a)))
      (dep (fun _ a => h _ (Finset.mem_union_right _ a)))
  have dj := Finset.disjoint_union_left.mpr ⟨dvi,d⟩
  have cr := Reg.control (dj.symm.mono_left s.sub) dr
  have cv := Reg.control_reg (dvi.symm.mono_left s.sub)
  have near : dist (M.read v) (M.read r) ≤ p.P ^ (-0.1 : ℝ) := by
    refine (M.tensor.dist_read_le v.balanced br ((prob_mono ?_).trans low)).trans ?_
    · intro w h e; exact h (by simp [r,e])
    · rw [B.rate_eq, ← Param.g]; money
  rw [show f = -(v : TapeBits → p.Γ) + r by funext w; simp [r]]
  rw [cv.neg.subGate_add cr]
  refine (swing_mul ..).trans ?_
  exact le_trans (add_le_add
    (ha dvi.symm v.balanced v.dep (- ·))
    (absorb_near ha dj br dr id near)) (by linarith)

/-- Rare differences of two controls. Also allowing an invariant
summand. -/
lemma rare_pair (ha : s.Absorbs M.toMeter)
    {J : Finset ℕ} (d : Disjoint J s.I)
    {f g : TapeBits → p.Γ} (df : DependsOn f J) (dg : DependsOn g J)
    (low : prob (fun w => f w ≠ g w) ≤ p.P ^ (-1 : ℝ))
    {x : B.X} (fixf : B.act (s.y.subGate f) x = x)
    (fixg : B.act (s.y.subGate g) x = x) :
    dist (B.act (s.y.subGate f) (cadd x (indic s.X)))
      (B.act (s.y.subGate g) (cadd x (indic s.X))) ≤ 3 * p.X ^ (-0.25 : ℝ) := by
  rw [B.act_cadd, B.act_cadd, fixf, fixg]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, zero_add]
  have sep := d.symm.mono_left s.sub
  have cf := Reg.control sep df
  have cg := Reg.control sep dg
  rw [dist_comm, ← B.dist_act (s.y.subGate g)⁻¹, B.act_inv_act, ← B.act_mul,
    ← cg.subGate_neg, ← cg.neg.subGate_add cf, neg_add_eq_sub]
  apply rare ha d
  · exact fun _ _ h => congrArg₂ (· - ·) (df h) (dg h)
  · simpa only [Pi.sub_apply, ne_eq, sub_eq_zero]

lemma gate_hit_fix (M : Gauge B)
    {x : Reg p.Box} (d : Disjoint x.bits s.I)
    (r : Key p) (f : TapeBits → p.Γ) :
    B.act (s.y.subGate f) (hit M x r) = hit M x r :=
  act_hit M r (fun _ => (Reg.control_reg (d.symm.mono_left s.sub)).eq_subGate _ _)

lemma swing_hit (ha : s.Absorbs M.toMeter)
    {x : Reg p.Box} (d : Disjoint x.bits s.I)
    {r : Key p} (hr : GoodKey r) :
    swing (glide s x r) (guardFlag s (hit M x r)) ≤ 5 * p.X ^ (-0.25 : ℝ) := by
  let f w := horiz r (x w)
  let g w := repaired r (x w)
  have df : DependsOn f x.bits := fun _ _ h => congrArg (horiz r) (x.dep h)
  have dg : DependsOn g x.bits := fun _ _ h => congrArg (repaired r) (x.dep h)
  have low : prob (fun w => f w ≠ g w) ≤ p.P ^ (-1 : ℝ) :=
    (x.balanced.prob_eq_frac (fun v => horiz r v ≠ repaired r v)).le.trans
      ((repaired_error hr).trans (by money))
  have fix' (a) : B.act (s.y.subGate a) (dil p.X (hit M x r)) = dil p.X (hit M x r) := by
    rw [B.act_dil, gate_hit_fix M d r a]
  exact (dist_triangle_right ..).trans ((add_le_add
    (absorb_near ha d (repaired_balanced r x) dg id ((dist_hit M hr x).trans (by money)))
    (rare_pair ha d df dg low (fix' f) (fix' g))).trans (by linarith))

def makeShield (ha : s.Absorbs M.toMeter) : Shield s where
  H := hit M
  split := split_hit M
  center := len_hit M
  cap x r := (cap_hit M x r).mono (neg_le_neg (by money)) (by money)
  twins := hit_twins M
  act _ _ _ h := act_hit M _ h
  movement x d := by
    classical
    refine le_trans (b := 5 * p.X ^ (-0.25 : ℝ) + frac (fun r : Key p => ¬ GoodKey r)) ?_ ?_
    · rw [frac_eq, ← Finset.expect_const (ι := Key p) Finset.univ_nonempty (5 * _),
        ← Finset.expect_add_distrib]
      apply Finset.expect_le_expect
      intro r _
      refine (d1_dist ..).trans ?_
      rw [dist_comm, ← swing]
      by_cases hr : GoodKey r
      · simpa [hr] using swing_hit ha d hr
      rw [ite_eq_left hr]
      have fix' : B.act (glide s x r) (hit M x r) = hit M x r := gate_hit_fix M d r _
      refine (swing_guard _ _ fix').trans ?_
      apply le_trans _ (le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (Real.rpow_nonneg p.X_pos.le _)))
      apply le_of_sq_le_sq _ zero_le_one
      rw [swing, B.act_indic, dist_sq_ind, one_pow]
      exact (dist_le_total ..).trans B.total_eq.le
    · have := bad_keys p
      money

/-! ## Movement after a hop

We transport a low-cost glide to a drift (glide conjugated by the
hop). Then add a ramp; on this enlarged flag the drift essentially
acts as the desired shift (pay gate).
-/

variable {m : ℕ} {x : Reg p.Box} {z : Reg (Fin m)}

def drift (s : Separator p B) (x : Reg p.Box) (z : Reg (Fin m))
    (a : Fin p.d → ℤ) (r : Key p) : Gate :=
  s.y.subGate (fun w => horiz r (x ((hop x z a)⁻¹ w)))

def pay (s : Separator p B) (z : Reg (Fin m))
    (e : Fin p.d → ℤ) (k : ℤ) (r : Key p) : Gate :=
  s.y.subGate (fun w => (k * (z w).val) • dot e r)

def ramp (M : Gauge B) (x : Reg p.Box) : B.X :=
  dil p.X (M.read x)

lemma ramp_neutral (M : Gauge B) (x : Reg p.Box) : B.Neutral (ramp M x) :=
  (M.read_neutral _).dil _

lemma ramp_on (M : Gauge B) (x : Reg p.Box) : B.On (bits x.bits) (ramp M x) :=
  (M.read_on x.balanced x.dep).dil _

lemma ramp_fix (M : Gauge B) (dx : Disjoint x.bits s.I) (f : TapeBits → p.Γ) :
    B.act (s.y.subGate f) (ramp M x) = ramp M x := by
  rw [ramp, B.act_dil, M.act_read_fix x.balanced
    ((Reg.control_reg (dx.symm.mono_left s.sub)).eq_subGate f)]

private lemma drift_dep (x : Reg p.Box) (z : Reg (Fin m)) a r :
    DependsOn (fun w => horiz r (x ((hop x z a)⁻¹ w))) (x.bits ∪ z.bits : Finset ℕ) :=
  fun _ _ h => congrArg _ <| x.dep fun _ hi =>
    (hop_on x z a).inv.agree h _ (Finset.mem_union_left _ hi)

lemma drift_on (s : Separator p B) (x : Reg p.Box) (z : Reg (Fin m)) a r :
    (drift s x z a r).On (s.I ∪ (x.bits ∪ z.bits) : Finset ℕ) :=
  Reg.subGate_on (fun _ h => Finset.mem_union_left _ (s.sub h))
    (fun _ _ h => drift_dep x z a r (fun _ i => h _ (Finset.mem_union_right _ i)))

lemma pay_on (s : Separator p B) (z : Reg (Fin m)) e k r :
    (pay s z e k r).On (s.I ∪ z.bits : Finset ℕ) :=
  Reg.subGate_on (fun _ h => Finset.mem_union_left _ (s.sub h))
    (fun _ _ h => by rw [z.dep (fun _ i => h _ (Finset.mem_union_right _ i))])

lemma drift_hop (dx : Disjoint x.bits s.I) (dz : Disjoint z.bits s.I) a r :
    drift s x z a r * hop x z a = hop x z a * glide s x r := by
  have d := (Finset.disjoint_union_left.mpr ⟨dx,dz⟩).mono_right s.sub
  have hg := (hop_on x z a).inv.mono (show _ ⊆ (s.y.bits : Set ℕ)ᶜ from
    fun _ h => Finset.disjoint_left.mp d h)
  have h : glide s x r * (hop x z a)⁻¹ = (hop x z a)⁻¹ * drift s x z a r :=
    ((Reg.control_reg (dx.symm.mono_left s.sub)).map (horiz r)).subGate_mul hg
  exact (inv_mul_eq_iff_eq_mul.mp (by rw [← mul_assoc, ← h, mul_assoc]; simp))

lemma drift_pay (ha : s.Absorbs M.toMeter)
    (dx : Disjoint x.bits s.I) (dz : Disjoint z.bits s.I)
    (d : Disjoint x.bits z.bits) (hm : (m : ℝ) ≤ p.L)
    {e : Fin p.d → ℤ} (he : IsEdge e) {k : ℤ} (hk : |(k : ℝ)| ≤ p.L) (r : Key p) :
    dist (B.act (drift s x z (k • e) r) (cadd (ramp M x) (indic s.X)))
      (B.act (pay s z e k r) (cadd (ramp M x) (indic s.X))) ≤ 4 * p.X ^ (-0.25 : ℝ) := by
  let g w := horiz r (x w)
  let h w := (k * (z w).val) • dot e r
  have cg : s.y.Control g := (Reg.control_reg (dx.symm.mono_left s.sub)).map _
  have ch : s.y.Control h :=
    (Reg.control_reg (dz.symm.mono_left s.sub)).map (fun b => (k * b.val) • dot e r)
  have dg : DependsOn g x.bits := fun _ _ a => congrArg (horiz r) (x.dep a)
  have dh : DependsOn h z.bits := fun _ _ a => by unfold h; rw [z.dep a]
  have dep : DependsOn (g + h) (x.bits ∪ z.bits : Finset ℕ) :=
    fun _ _ a => congrArg₂ (· + ·)
      (dg (fun _ i => a _ (Finset.mem_union_left _ i)))
      (dh (fun _ i => a _ (Finset.mem_union_right _ i)))
  have low := rare_pair ha (Finset.disjoint_union_left.mpr ⟨dx,dz⟩)
    (drift_dep x z (k • e) r) dep ((hop_mul_error d hm he hk r).trans (by money))
    (ramp_fix M dx _) (ramp_fix M dx _)
  let flag := cadd (ramp M x) (indic s.X)
  have close : dist (B.act (s.y.subGate h) flag) (B.act (s.y.subGate (g+h)) flag) ≤
      p.X ^ (-0.25 : ℝ) := by
    rw [add_comm, ch.subGate_add cg, B.act_mul, B.dist_act]
    exact ha dx.symm x.balanced x.dep (horiz r)
  exact (dist_triangle_right ..).trans ((add_le_add low close).trans (by linarith))

lemma compare_move (ha : s.Absorbs M.toMeter)
    (dx : Disjoint x.bits s.I) (dz : Disjoint z.bits s.I)
    (d : Disjoint x.bits z.bits) (hm : (m : ℝ) ≤ p.L)
    {e : Fin p.d → ℤ} (he : IsEdge e) {k : ℤ} (hk : |(k : ℝ)| ≤ p.L) (r : Key p)
    {F : B.X} {S} (hf : B.On S F) (sub : bits x.bits ⊆ S)
    (di : Disjoint S (bits s.I)) (ds : Disjoint S (bits z.bits))
    (hfix : B.act (glide s x r) F = F)
    (near : dist (B.act (hop x z (k • e)) F) F ≤ p.P ^ (-1 : ℝ)) :
    dist (B.act (drift s x z (k • e) r)
        (cadd (cadd (B.act (hop x z (k • e)) F) (ramp M x)) (indic s.X)))
      (B.act (pay s z e k r) (cadd (cadd F (ramp M x)) (indic s.X)))
      ≤ p.X ^ (-1/8 : ℝ) := by
  have di' : Disjoint (S ∪ bits z.bits) (bits s.I) :=
    Finset.disjoint_union_left.mpr ⟨di,disjoint_bits.mpr dz⟩
  have hf' : B.On (S ∪ bits z.bits) (B.act (hop x z (k • e)) F) :=
    (hf.mono Finset.subset_union_left).act (hop_on ..)
      (by rw [bits_union]; exact Finset.union_subset_union sub le_rfl)
  have hr := (ramp_on M x).mono sub
  have hi := Bank.on_indic.mpr s.here
  rw [(B.rotates di' hf' (hr.mono Finset.subset_union_left) hi).assoc,
    (B.rotates di hf hr hi).assoc,
    B.act_cadd, B.act_cadd (pay ..) F,
    ← B.act_mul, drift_hop dx dz, B.act_mul, hfix,
    hf.act_fix (pay_on ..) (by
      rw [bits_union]; exact Finset.disjoint_union_left.mpr ⟨di.symm,ds.symm⟩)]
  exact (dist_cadd_le ..).trans
    ((add_le_add near (drift_pay ha dx dz d hm he hk r)).trans (by money))

end OAI.NumberTheory.BSD.C14.Signed
