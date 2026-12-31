module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Shop.Stave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Flask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Cargo

/-!
# Assembly of the finite certificate for the reversed chamber

After the polar expansion in K, we realize the amplitudes and transfer on
the moderate part of the belt. The quality of the intended phase matters
for the width estimates already in K; here we need the *literal*
identities for real fields, including periodicity in longitude. We test
at bounded longitude (there is already a time restriction), restore
all longitudes periodically, and package the bounds into `Clear`.
Finally we apply this after filling to close `Cipher` (both ring
expansion and Moon estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Shop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Carry the whole toolkit telescope for these internal theorems

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open Ultra ZoomCalc _root_.Filter Topology
open scoped Matrix _root_.ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design] [Block]
variable [TransferTheory] [ArcTheory]
variable [AxK.Theory] [KerrK.Theory] [Atlas.Geometry] [ElemTheory]
variable [Ridge]
open AxK

variable [Ridge.Valid] [Radii.Spec]
variable [FourierTheory] [IntegrationTheory]
open T.Round (axial nVal)
open RawVac

variable [Kerr.BLTheory] [FilterTheory]

open Seed.Chamber hiding gap
open Gear (region)
variable {q : KV 4} {x : Hy (V 4)}

/-! ## Spending derivative prices -/

namespace Receipt

def dir {F : Type} [Field F] (u : F) (i : Fin 4) : Fin 4 → F :=
  Pi.single i (if i < 2 then 1 else u)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rate_pos {r} (hr : 0 < r) (i) : 0 < rate r i := by
  unfold rate; split; exact zero_lt_one; exact inv_pos.mpr hr

theorem rates {r} (hr : 0 < r) (l : List (Fin 4)) :
    0 < (l.map (rate r)).prod := List.prod_pos (by simpa using (fun i _ => rate_pos hr i))

theorem render {f : V 4 → E} {x} (h : ContDiffAt ℝ ∞ f x)
    (l : List (Fin 4)) {r s} (hr : 0 < r)
    (b : ‖iteratedFDeriv ℝ l.length f x (fun i => dir r (l.get i))‖ ≤ s) :
    ‖pds l f x‖ ≤ s * (l.map (rate r)).prod := by
  have u (i) : Pi.single i (1 : ℝ) = rate r i • dir r i := by
    funext j
    rcases eq_or_ne j i with rfl | n
    · simp [rate, dir]
      split <;> simp [hr.ne']
    · simp [dir, n]
  have e : (l.map (rate r)).prod = ∏ i, rate r (l.get i) := by
    conv => lhs; rw [← List.ofFn_get l, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [pds_eq_iteratedFDeriv (h.of_le (WithTop.coe_le_coe.mpr le_top)), funext (fun i => u (l.get i)),
    ContinuousMultilinearMap.map_smul_univ, ← e, norm_smul, Real.norm_of_nonneg (rates hr l).le, mul_comm]
  exact mul_le_mul_of_nonneg_right b (rates hr l).le

-- As in Tilt

theorem lists : Set.Finite {l : List (Fin 4) | l.length ≤ depth} := by
  apply (Set.finite_iUnion (fun i : Fin (depth + 1) =>
    Set.finite_range (fun g : Fin i → Fin 4 => List.ofFn g))).subset
  intro l h
  exact Set.mem_iUnion.mpr ⟨⟨l.length, Nat.lt_succ_of_le h⟩, l.get, List.ofFn_get l⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Reps A E] [RepsCart A E]

theorem read_dir {u : K} {r : Hy ℝ} (e : Reads u r) (i) : Reads (dir u i) (dir r i) := by
  intro j
  rcases eq_or_ne j i with rfl | n
  · by_cases h : j < 2
    · simp only [dir, ite_eq_left h, Pi.single_eq_same]; exact .one
    · simpa [dir, h]
  · simp only [dir, Pi.single_eq_of_ne n]; exact .zero

theorem dirP {u : K} {p} (h : Price p u) (i j) :
    Price (split leak (p + leak) j + -leak) (dir u i j) := by
  rcases eq_or_ne j i with rfl | n
  · rw [dir, Pi.single_eq_same, split]
    split
    · rw [add_neg_cancel]; exact .one
    · simpa
  · simp [dir, n]

variable {F : KV 4 → A} {f : Hy (V 4 → E)}

theorem raised {p v} {r principal : Hy ℝ} {u : K} (e : Reads q x)
    (m : DrawsAt F f q) (a : Ev (ContDiffAt ℝ ∞ f x))
    (hu : Reads u r) (hu' : Price p u) (pos : Ev (0 < r))
    (b : Ev (principal = d ^ v))
    (h : Hol F (tray leak (p + leak) q))
    (k : ∀ y ∈ tray leak (p + leak) q, Price (v - s 330) (F y)) :
    Ev (Raised principal r f x) := by
  unfold Raised
  refine lists.eventually_all.mpr fun l hl => ?_
  change l.length ≤ depth at hl
  obtain ⟨_, n, m, t⟩ := m
  have r : Reads (fun i => dir u (l.get i)) (fun i => dir r (l.get i)) :=
    fun i => read_dir hu (l.get i)
  have ca := m.reads_iterZ t n e r
  have cb := ca.price_norm_iff.mp (h.price_iterZ_box k mem_box_self _ (fun _ _ => dirP hu' ..))
  have lt : -border + v < v - s 330 + ∑ _i : Fin l.length, -leak := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg]
    have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl) (show 0 ≤ leak by zprice [])
    zprice [b]
  filter_upwards [Test.power cb lt, a, pos, b] with _ i j k w
  rw [w, fee, ← Real.rpow_add d_pos]
  exact render j _ k i

theorem mute (cd : Ev (ContDiffAt ℝ ∞ f x)) (h : JetAt thin depth (stepR tint) f x) :
    Ev (Mute f x) := by
  filter_upwards [cd, h.cd, Test.power h.bound (show (s 425 : ℝ) < tint by zprice [])] with _ a b c
  exact ⟨a, fun _ m => (norm_pds_le_jnorm b m).trans c⟩

end Receipt

/-! ## Realization -/

open Gear

def loop (n : ℤ) := Ax.shiftZ (n * (2 * Real.pi))

theorem loop_eq (n) : loop n = fun x => x + vec4 0 (n * (2 * Real.pi)) 0 0 :=
  funext fun _ => ext4 (add_zero _).symm rfl (add_zero _).symm (add_zero _).symm

theorem polar_loop (n x) : Ax.polar (loop n x) = Ax.polar x := by
  simp [loop, Ax.polar_eq, Ax.shiftZ]

theorem jac_loop (n x) : Ax.polarJac (loop n x) = Ax.polarJac x := by
  simp [loop, Ax.polarJac, Ax.shiftZ]

theorem belt {x} (h : Belt band x) : Raw.Edge x := by
  have a : |x 2 - 3| + |x 3| < 1 / 100 := h.2
  have r := abs_lt.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans_lt a)
  have y := (le_add_of_nonneg_left (abs_nonneg _)).trans_lt a
  have lo : 2.98 < x 2 := lt_trans (by norm_num) (lt_sub_iff_add_lt.mp r.1)
  exact ⟨⟨lt_trans (by norm_num) lo, y.trans (by linarith only [Real.two_le_pi])⟩,
    lo, (sub_lt_iff_lt_add.mp r.2).trans (by norm_num)⟩

def invJ (q : KV 4) := (polarJac q)⁻¹
def realJ (x : V 4) := (Ax.polarJac x)⁻¹

theorem realJ_cd {x} (e : Raw.Edge x) : ContDiffAt ℝ ∞ realJ x :=
  (Raw.polJ_cd x).matrix_inv e.unit.ne_zero

theorem Deck.invD (h : Deck q) : DrawsAt invJ realJ q :=
  (drawJac q).matrix_inv h.unit.ne_zero

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Reps A E] [RepsCart A E]

/-- Smooth presentation of a symbolic amplitude with periodicity
on the nose. -/
structure Baked (F : KV 4 → A) (f : Hy (V 4 → E)) : Prop where
  draw (q : KV 4) : Deck q → DrawsAt F f q
  cd [UIdx] (x : V 4) : Raw.Edge x → ContDiffAt ℝ ∞ f x
  periodic [UIdx] (n : ℤ) (x : V 4) : f (loop n x) = f x

theorem reset_cd : ContDiff ℝ ∞ (reset : V 4 → V 4) :=
  contDiff_pi.mpr (four (contDiff_apply _ _ 0) (contDiff_const (c := 0))
    (contDiff_apply _ _ 2) (contDiff_apply _ _ 3))

theorem resetD (q) : DrawsAt reset reset (q : KV 4) :=
  .pi (four (proj q 0) .zero (proj q 2) (proj q 3))

theorem bake {F : KV 4 → A} (l : LiftsOn F region)
    (a : ∀ q, Deck q → Hol F (disc width q))
    (e : ∀ q, Deck q → F (reset q) = F q) :
    ∃ f : Hy (V 4 → E), Baked F f := by
  obtain ⟨g, m, t, r⟩ := l.exists_smooth (r := width) (fun q h =>
    ⟨fun _ d => Deck.ball h (disc_anti (by zprice []) d), a q h⟩)
  refine ⟨fun x => g (reset x), fun q h => ?_, fun _ _ => (r.1.comp reset_cd).contDiffAt,
    fun _ _ => rfl⟩
  have d : DrawsAt F g (reset q) :=
    m.drawsAt t ⟨0, fun _ => (reset_deck h).ball⟩
  exact (d.comp (resetD q)).congr ⟨0, fun _ u => (e _ (h.ball u)).symm⟩

end

def dense (c : Gear) (t : Tin) (q) := pull (invJ q) (c.soft t q)
def stripe (c : Gear) (t : Tin) (l : Charge) (q) := dye (invJ q) (c.amp t l q)

theorem dense_exists (c : Gear) (t : Tin) : ∃ f : Hy Wine, Baked (dense c t) f := by
  obtain ⟨f, m⟩ := bake (c.softL t) (fun _ h =>
    (c.softH t h (show 0 ≤ hVal by zprice []) (fun l => by exfalso; zprice [l])).mono
      (disc_tray (by zprice []) le_rfl)) (fun _ h => c.soft_reset t h)
  refine ⟨fun x => pull (realJ x) (f x),
    fun _ h =>
      let k := (h.invD.transpose.matrix_mul (m.draw _ h)).matrix_mul h.invD
      k,
    fun _ e => Raw.pull_cd (realJ_cd e) (m.cd _ e),
    fun n x => ?_⟩
  simp only [realJ, jac_loop, m.periodic]

theorem dye_cd {j : Wine} {f : V 4 → RAmp} {x} (h : ContDiffAt ℝ ∞ j x)
    (a : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => dye (j y) (f y)) x :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => ContDiffAt.sum
    (fun i _ => (h.matrix_elem _ _).smul (ContDiffAt.sum fun k _ =>
      (h.matrix_elem _ _).smul (contDiffAt_pi.mp (contDiffAt_pi.mp a k) i)))

theorem stripe_exists (c : Gear) (t : Tin) (l) :
    ∃ f, Baked (stripe c t l) f := by
  obtain ⟨f, m⟩ := bake (c.ampL t l)
    (fun _ h => (c.ampH t h l).mono (disc_tray (by zprice []) le_rfl))
    (fun q _ => c.amp_reset t q l)
  refine ⟨fun x => dye (realJ x) (f x), fun _ h => dyeD h.invD (m.draw _ h),
    fun _ e => dye_cd (realJ_cd e) (m.cd _ e), ?_⟩
  intro _ n x; simp only [realJ, jac_loop, m.periodic]

structure Fits (c : Gear) (t : Tin) (A : Hy Bands) : Prop where
  soft : Baked (dense c t) A.soft
  hard (l) : l ∈ t.charges → Baked (stripe c t l) (A.amp l)
  off [UIdx] (l) : l ∉ t.charges → A.amp l = 0
  zero [UIdx] : A.amp 0 = 0

theorem fits (c : Gear) (t : Tin) : ∃ A, Fits c t A := by
  obtain ⟨f, h⟩ := dense_exists c t
  choose g m using stripe_exists c t
  refine ⟨⟨f, fun l => if l ∈ t.charges ∧ l ≠ 0 then g l else 0⟩,
    h, fun l hl => ?_, fun l n => ite_eq_right fun p => n p.1, ite_eq_right (fun p => p.2 rfl)⟩
  rcases eq_or_ne l 0 with rfl | n
  · have e : stripe c t 0 = fun _ => 0 := by
      funext q; rw [stripe, c.amp_zero, dye_zero]
    simp only [e, ne_eq, not_true_eq_false, and_false, ite_false]
    exact ⟨fun _ _ => .zero, fun _ _ => contDiffAt_const, fun _ _ => rfl⟩
  · simpa [hl, n] using m l

section

def sound [UIdx] (s : Finset Charge) (A : Bands) (x) :=
  ∑ l ∈ s, bare (realCarrier l x • A.amp l x)

theorem sound_eq [UIdx] (s : Finset Charge) (A : Bands)
    (off : ∀ l, l ∉ s → A.amp l = 0) (n) :
    hard realPitch (wind n) A = sound s A := by
  funext x
  ext
  rw [hard, Matrix.of_apply, finsum_eq_sum_of_support_subset _ (s := s) ?_,
    Complex.re_sum, sound, Matrix.sum_apply]
  · rfl
  · intro l hl
    by_contra e
    exact hl (by simp [off _ e])

theorem bare_cd {f : V 4 → RAmp} {x} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => bare (f y)) x := by
  have k (a b) := Complex.reCLM.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mp (contDiffAt_pi.mp h a) b)
  exact contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => k a b

def out (c : Gear) (t : Tin) (q) := pull (invJ q) (c.song t q)

theorem out_eq (c : Gear) (t : Tin) :
    out c t = fun q => ∑ l ∈ t.charges, pale (carrier l q • stripe c t l q) := by
  funext q; simp only [out, song, stripe, shade_dye, pale_dye, map_sum]

namespace Fits
variable {c : Gear} {t : Tin} {A : Hy Bands}

theorem snd (h : Fits c t A) : Baked (out c t) (sound t.charges A) := by
  rw [out_eq]
  refine ⟨fun _ d => .sum (fun l hl =>
    paleD ((carrierD l _).smul ((h.hard _ hl).draw _ d))),
    fun _ e => ContDiffAt.sum (fun l hl =>
      bare_cd ((carrierSmooth l).contDiffAt.smul ((h.hard _ hl).cd _ e))),
    fun n x => Finset.sum_congr rfl (fun l hl => ?_)⟩
  rw [(h.hard _ hl).periodic, loop, carrierPeriod]

theorem music (h : Fits c t A) (n) :
    Baked (out c t) (Seed.Chamber.hard realPitch (wind n) A) := by
  have e [UIdx] := sound_eq t.charges A h.off n
  simp only [e]
  exact h.snd

theorem regular (h : Fits c t A) [UIdx] : Regular band A where
  amp_zero := h.zero
  soft_cd _ e := h.soft.cd _ (belt e)
  amp_cd l x e := by
    by_cases a : l ∈ t.charges
    · exact (h.hard l a).cd _ (belt e)
    rw [h.off _ a]; exact contDiffAt_const
  soft_per x _ := by simpa [loop] using h.soft.periodic 1 x
  amp_per l x _ := by
    by_cases a : l ∈ t.charges
    · simpa [loop] using (h.hard l a).periodic 1 x
    rw [h.off _ a]; rfl

end Fits
end

/-! ## Taking longitude modulo a turn -/

theorem span {a b : ℝ} {x : Hy ℝ} (h : Ev (x ∈ Set.Icc a b)) :
    ∃ z, Reads z x ∧ Span a b z := by
  obtain ⟨r, m, n⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds' (ultra.map @x) h
  have e : Moderate x := .trans (.of_abs_le (h.mono fun p =>
    (abs_le.mpr (show -(max (-a) b) ≤ _ ∧ _ from
      ⟨(neg_le.mp (le_max_left _ _)).trans p.1, p.2.trans (le_max_right _ _)⟩)).trans
        (le_abs_self _))) (Reads.real _).moderate
  exact ⟨_, e.reads, r, m, e.reads.shadows n⟩

theorem read_belt (h : Ev (Belt band x)) (hz : Ev (x 1 ∈ Set.Icc 0 (2 * Real.pi))) :
    ∃ q, Deck q ∧ Reads q x := by
  have a : Ev (x 0 ∈ Set.Icc (-7) 7) := h.mono fun b => by
    have u := abs_lt.mp b.1
    have v := (belt b).r
    constructor <;> linarith only [u.1, u.2, v.1, v.2]
  have d : Ev (x 3 ∈ Set.Icc (-0.02) 0.02) :=
    h.mono fun b => abs_le.mp (((le_add_of_nonneg_left (abs_nonneg _)).trans_lt b.2).le.trans
      (by norm_num [band]))
  obtain ⟨p, s, _⟩ := span a
  obtain ⟨u, l, _⟩ := span hz
  obtain ⟨v, m, i⟩ := span (h.mono fun b => Set.Ioo_subset_Icc_self (belt b).r)
  obtain ⟨w, n, j⟩ := span d
  exact ⟨vec4 p u v w, ⟨i, j⟩, four s l m n⟩

theorem reduce_belt {P : Hy (V 4 → Prop)} (per : ∀ [UIdx] n x, P (loop n x) → P x)
    (check : ∀ x : Hy (V 4), Ev (Belt band x) → ∀ q, Deck q → Reads q x → Ev (P x)) :
    Ev (∀ x, Belt band x → P x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun h => ?_
  have s : Ev (∃ n, loop n x 1 ∈ Set.Icc 0 (2 * Real.pi)) := by
    refine .of_forall ?_
    intro
    obtain ⟨n, a, _⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) (x 1) 0
    rw [zero_add, zsmul_eq_mul] at a
    exact ⟨n, a.1, a.2.le⟩
  obtain ⟨n, l⟩ := ev_exists.mp s
  obtain ⟨q, d, e⟩ := read_belt (x := loop n x) h l
  exact (check (loop n x) h _ d e).mono fun a => per _ _ a

section
variable [UIdx] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : V 4 → E} {n : ℤ} (e : ∀ x, f (loop n x) = f x)
include e

theorem pds_loop (l) : ∀ x, pds l f (loop n x) = pds l f x := by
  induction l with
  | nil => exact e
  | cons i l ih =>
      intro x
      rw [loop_eq] at ih
      rw [pds_cons, pd, pd, loop_eq, ← fderiv_comp_add_right, funext ih]

theorem raised_loop {x p u} (a : Raised p u f (loop n x)) : Raised p u f x :=
  fun l m => pds_loop e l x ▸ a l m

theorem mute_loop {x} (a : Mute f (loop n x)) : Mute f x := by
  refine ⟨?_, fun l m => pds_loop e l x ▸ a.2 l m⟩
  have c : ContDiffAt ℝ ∞ (loop n) x := by
    rw [loop_eq]; exact contDiffAt_id.add contDiffAt_const
  have b := a.1.comp x c
  rwa [show f ∘ loop n = f from funext e] at b

end

/-! ## Amplitude estimates -/

theorem gapD (s : Reads q x) : Reads (gap q) (normalGap x) :=
  ((s 2).sub (.ofNat 3)).abs.add (s 3).abs

theorem h_read : Reads hZ h := mon_reads hVal

namespace Fits
variable {c : Gear} {t : Tin} {A : Hy Bands} (k : Fits c t A)
include k

theorem soft_bound :
    Ev (∀ x, Belt band x → Raised (h ^ 2) (h + normalGap x) A.soft x) := by
  refine reduce_belt (fun n _ b => raised_loop (k.soft.periodic n) b) (fun x a q d e => ?_)
  obtain ⟨p, m⟩ := exists_exact (add_pos_of_pos_of_nonneg (mon_pos hVal)
    (show 0 ≤ gap q by unfold gap; positivity)).ne'
  change ExactPrice p (hZ + gap q) at m
  have g : Price 0 (gap q) := by unfold gap; zprice [d.r.price, d.y.price]
  have u : 0 ≤ p := by zprice [m, g]
  have v : tray leak (p + leak) q ⊆ disc 0 q :=
    tray_disc (by zprice []) (by zprice [u])
  exact Receipt.raised e (k.soft.draw _ d) (a.mono fun b => k.soft.cd _ (belt b))
    (h_read.add (gapD e)) m.price (.of_forall (add_pos_of_pos_of_nonneg h_pos
      (by unfold normalGap; positivity))) (.of_forall money)
    (pullH (d.invHol.mono v) (c.softH t d u (fun b => by zprice [m, b])))
    (fun _ y => pullP (d.ball (v y)).priceInv (c.softP t (d.ball (v y))))

theorem hard_bound {l} (m : l ∈ t.charges) {v} {p : Hy ℝ}
    (a : ∀ y, Deck y → Price v (c.amp t l y)) (e : Ev (p = d ^ v)) :
    Ev (∀ x, Belt band x → Raised p h (A.amp l) x) :=
  let w := k.hard _ m
  reduce_belt (fun n _ b => raised_loop (w.periodic n) b) (fun _ b _ d r =>
    Receipt.raised r (w.draw _ d) (b.mono fun g => w.cd _ (belt g)) h_read
      (Price.mon hVal) (.of_forall h_pos) e
      (dyeH (d.invHol.mono hardSub) (c.ampH t d l))
      (fun _ y => dyeP (d.ball (hardSub y)).priceInv
        ((a _ (d.ball (hardSub y))).mono (by zprice []))))

omit k in
theorem quiet (r : Reads q x) (g : Ev (loss * h < normalGap x)) :
    ¬ Price sVal (gap q) := by
  have e : Reads (mon (-border + hVal)) (loss * h) :=
    (mon_reads _).congr (.of_forall (Real.rpow_add d_pos _ _))
  have a := e.le (gapD r) (g.mono fun h => h.le)
  zprice +sign [a]

theorem rapid {l} (m : l ∈ t.charges) :
    Ev (∀ x, Belt band x → loss * h < normalGap x → Mute (A.amp l) x) := by
  have w := k.hard _ m
  refine reduce_belt (fun n _ a b => mute_loop (w.periodic n) (a b))
    (fun x b q d r => ev_imp.mpr fun g => Receipt.mute
      (b.mono fun e => w.cd _ (belt e)) (Paid.cash (Paid.zero.congr ?_) (w.draw _ d) r))
  refine ⟨sVal, fun y e => ?_⟩
  have n : ¬ Price sVal (gap y) := by
    rw [price_gap]
    rintro ⟨a, b⟩
    apply quiet r g
    rw [price_gap]
    have m (i) : High sVal (y i - q i) := (mem_disc.mp e).apply i
    constructor
    · rw [show q 2 - 3 = (y 2 - 3) - (y 2 - q 2) by ring]; zprice [a, m 2]
    · zprice [b, m 3]
  change 0 = stripe c t l y
  rw [stripe, c.amp_quiet t n, dye_zero]

structure Color [UIdx] (A : Bands) (l) : Prop where
  hard (x : V 4) : Belt band x → Raised (h ^ 2) h (A.amp l) x
  mixed : Mixed l → ∀ x, Belt band x → Raised (h ^ 3) h (A.amp l) x
  rapid (x : V 4) : Belt band x → loss * h < normalGap x → Mute (A.amp l) x

theorem color_in {l} (m : l ∈ t.charges) : Ev (Color A l) := by
  have a := k.hard_bound m (fun _ d => c.ampP t d _) (.of_forall money)
  have b : Ev (Mixed l → ∀ x, Belt band x → Raised (h ^ 3) h (A.amp l) x) := by
    refine ev_imp.mpr (fun g => k.hard_bound m
      (fun _ d => c.mixP t d (ev_const.mp g)) (.of_forall ?_))
    intro
    rw [show 3 * hVal = tall + hVal by unfold tall; ring, Real.rpow_add d_pos, ← money, pow_succ]; rfl
  exact ((a.and b).and (k.rapid m)).mono fun h => ⟨h.1.1, h.1.2, h.2⟩

theorem color_off [UIdx] {l} (m : l ∉ t.charges) : Color A l := by
  have p (x n) : Raised (h ^ n) h (A.amp l) x := by
    rw [k.off _ m]
    intro r _
    rw [pds_zero, norm_zero]
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos d_pos _) (pow_pos h_pos n))
      (Receipt.rates h_pos _)).le
  refine ⟨fun _ _ => p _ 2, fun _ _ _ => p _ 3, fun _ _ _ => ?_⟩
  rw [k.off _ m]
  refine ⟨contDiffAt_const, fun _ _ => ?_⟩
  rw [pds_zero, norm_zero]
  exact (Real.rpow_pos_of_pos d_pos _).le

theorem color : Ev (∀ l, Color A l) :=
  (t.charges.finite_toSet.eventually_all.mpr fun _ m => k.color_in m).mono fun _ h l =>
    if m : l ∈ t.charges then h l m else k.color_off m

end Fits

/-! ## Overlap and expansion -/

/-- The comparison available at every moderately-timed point test in
our ring region. No equality or periodicity is needed. -/
def Still (t : Tin) (g : Hy Wine) :=
  ∀ q : KV 4, Deck q → ∀ x : Hy (V 4), Reads (polar q) x →
    Mirror (polar q) x t.world g ∧ Ev (ContDiffAt ℝ ∞ g x)

theorem Deck.uncross (d : Deck q) : Stable q id invJ id realJ :=
  ⟨.id, fun _ a => a, ⟨d.invHol, fun _ e => (d.ball e).priceInv⟩, .id, d.invD⟩

variable {t : Tin} {c : Gear} {g a : Hy Wine}
variable {f : Hy HarborClock} {o : Hy ℝ} {k : Hy KCore}

theorem act_mirror (r : c.ReadsGear f o) (d : Deck q) (e : Reads q x) {F : Flask}
    (m : Mirror (polar (c.warp q)) (Ax.polar (Raw.warp f o x)) F g) :
    Mirror q x (c.act F) (Raw.act f o g) :=
  (r.stable d).mirror e ((c.deck d).stable.mirror ((r.draw d).reads e) m)

theorem plain_mirror (d : Deck q) (e : Reads q x) :
    Mirror q x (plain.act base) (Raw.act Raw.neutral 0 (Kerr.bl holeSpin)) :=
  act_mirror standard d e (.draws (plain.deck d).yard.draw)

def field (c : Gear) (t : Tin) (q) := pull (invJ q) (c.target t q)

theorem faint (c : Gear) (t : Tin) (d : Deck q) :
    Haze (field c t - (dense c t + out c t)) q :=
  (d.uncross.haze (c.error t d)).congr (Eventually.of_forall fun z => by
    simp only [Pi.sub_apply, Pi.add_apply, id_eq, map_sub, map_add, field, dense, out])

namespace Still
variable (s : Still t g) (r : c.ReadsGear f o) (ov : Ev (Raw.Enter f o g k a))
include s r ov

theorem matchup (d : Deck q) (e : Reads q x) (b : Ev (Raw.Edge x)) :
    Mirror q x (field c t) ((a - k.g) ∘ Ax.polar) ∧
      Ev (ContDiffAt ℝ ∞ ((a - k.g) ∘ Ax.polar) x) := by
  have m := ((Reads.ofNat 2).mul r.μ).ev_lt (e 2) (c.big d.r)
  obtain ⟨h, p⟩ := s _ (c.deck d) _ ((drawPol _).reads ((r.draw d).reads e))
  have y : Mirror q x (c.target t) (Raw.target f o g) :=
    (act_mirror r d e h).sub (plain_mirror d e)
  refine ⟨(d.uncross.mirror e y).congr (EventuallyEq.refl ..) ?_, ?_⟩
  · exact ((ov.and b).and m).mono fun h => h.1.1.pol h.1.2 h.2
  · filter_upwards [ov, b, m, p] with _ h l m a
    exact (Raw.pull_cd (realJ_cd l) (Raw.target_cd l m abs_holeSpin_lt_one a)).congr_of_eventuallyEq
      (h.pol l m)

theorem expanded {A : Hy Bands} (u : Fits c t A) (n) :
    Ev (∀ x, Belt band x →
      Mute (((a - k.g) ∘ Ax.polar) - (A.soft + hard realPitch (wind n) A)) x) := by
  have v := u.music n
  refine reduce_belt (fun j _ => mute_loop (fun x => ?_)) (fun x b q d e => ?_)
  · simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, polar_loop, u.soft.periodic, v.periodic]
  · have a := b.mono fun g => belt g
    obtain ⟨h, m⟩ := s.matchup r ov d e a
    exact Receipt.mute
      ((a.and m).mono fun h => h.2.sub ((u.soft.cd _ h.1).add (v.cd _ h.1)))
      ((h.sub (.draws ((u.soft.draw _ d).add (v.draw _ d)))).cash e
        (faint c t d).paid le_rfl le_rfl)

/-- All conditions are real pointwise statements, so we can finally
combine them on a common member of the ultrafilter. -/
theorem clear :
    Ev (∃ spin w A, Clear k a spin w A) := by
  obtain ⟨A, u⟩ := fits c t
  obtain ⟨n, p, v⟩ := depth_for t.charges
  filter_upwards [speed_ok, residual_ok, depth_ok n, gap_ok n,
    u.soft_bound, u.color, s.expanded r ov u n, ov] with _ b z h i j l y w
  refine ⟨realPitch, wind n, A, b, ?_, p, h, fun _ _ nz e => i _ _ e nz, u.regular,
    fun r g => v r (by_contra fun m => g (u.off _ m)), j,
    fun r => (l r).hard, fun r _ m => (l r).mixed m _, fun r => (l r).rapid, y⟩
  intro b x e
  rw [w.quad abs_holeSpin_lt_one b e.2.1 e.2.2]
  exact z b

end Still

theorem Still.loaded (s : Still t g) : Ev (Loaded g) := by
  refine ev_forall.mpr (fun _ => ev_forall.mpr (fun _ => ev_imp.mpr (fun h => ?_)))
  obtain ⟨f, h⟩ := ev_exists.mp (h.mono fun h => Raw.enter h)
  obtain ⟨o, h⟩ := ev_exists.mp h
  obtain ⟨c, r⟩ := exists_gear (h.mono fun h => h.good) (h.mono fun h => h.offset)
  exact s.clear r h

end

/-!
# After filling: using the estimates

We consume the sector cover and the matching/election criterion. Each
sector uses a reference metric with its own computational time (screw
frame) and exact time periodicity. The jets of the actual solution can be
estimated one at a time on the real side; we don't attempt to take a
symbolic limit of the election and splice. For the joint expansion we
do need compatibility of the input data. This comes from the forced
choice of sector at a point seeing one of the hard waves.
-/

section
open Ultra ZoomCalc Filter Topology
open scoped Matrix ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design] [Block]
variable [TransferTheory] [ArcTheory]
variable [AxK.Theory] [KerrK.Theory] [Atlas.Geometry] [ElemTheory]
variable [Ridge]
open AxK

variable [Ridge.Valid] [Radii.Spec]
variable [FourierTheory] [IntegrationTheory]
open T.Round (axial nVal)
open RawVac

open Stage Silo Glide Fill Ell
variable [Kerr.BLTheory] [FilterTheory] [Screw.Theory]

variable {X : KV 4} {x : Hy (V 4)} {g k : Hy Wine}

/-! ## Pricing at any real time -/

/-! The computational period. On pulling a sector back to physical
coordinates this becomes a time shift *and* a rotation. -/

def Turn := 2 * Real.pi

def Whole (t : ℝ) := ∃ n : ℤ, t = n • Turn

def Period (g : Wine) := ∀ x, g (Ax.shiftT Turn x) = g x

theorem Period.shift {g : Wine} (h : Period g) {t} (ht : Whole t) (x) :
    g (Ax.shiftT t x) = g x := by
  obtain ⟨n, rfl⟩ := ht
  have p : Function.Periodic (fun s => g (Ax.shiftT s x)) Turn :=
    fun s => by dsimp; rw [add_comm, Ax.shiftT_add]; apply h
  simpa using p.zsmul n 0

theorem wrap (z : Hy ℝ) : ∃ (u : Hy ℝ) (U : K), Reads U u ∧ Ev (Whole (z - u)) := by
  have p (r : ℝ) : ∃ u ∈ Set.Icc 0 Turn, Whole (r - u) := by
    have e : 0 < Turn := by unfold Turn; positivity
    obtain ⟨n, a, _⟩ := existsUnique_sub_zsmul_mem_Ico e r 0
    rw [zero_add] at a
    exact ⟨_, Set.Ico_subset_Icc_self a, n, sub_sub_cancel ..⟩
  obtain ⟨u, h⟩ := ev_exists.mp (.of_forall (p z))
  obtain ⟨_, r, _⟩ := span (ev_and.mp h).1
  exact ⟨_, _, r, (ev_and.mp h).2⟩

theorem Whole.spin {z u} (h : Whole (z - u)) : Ax.rotM z = Ax.rotM u := by
  obtain ⟨n, e⟩ := h
  rw [sub_eq_iff_eq_add'.mp e]
  unfold Turn Ax.rotM
  simp only [zsmul_eq_mul, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

abbrev Lawn (x) := Ax.srad x ∈ Set.Icc 2.67 3.33

/-- Reduce to a point seen by K by translating in physical time
through whole periods of the computed clock. -/
theorem recent (h : Ev (Lawn x)) {a : Hy ℝ} {A : K} (r : Reads A a) (nz : A ≠ 0) :
    ∃ (t : Hy ℝ) (y : Hy (V 4)) (Y : KV 4), Reads Y y ∧ Yard Y ∧
      Ev (x = Ax.shiftT t y ∧ Whole (a * t)) := by
  obtain ⟨u, U, ru, e⟩ := wrap (a * x 0)
  let y : Hy (V 4) := vec4 (u / a) (x 1) (x 2) (x 3)
  have m i : Ev (sp x i ∈ Set.Icc (-3.33) 3.33) :=
    h.mono fun b => abs_le.mp ((norm_le_pi_norm (sp x) i).trans ((norm_le_rad _).trans b.2))
  obtain ⟨R, s, _⟩ := span (m 0)
  obtain ⟨S, v, _⟩ := span (m 1)
  obtain ⟨T, w, _⟩ := span (m 2)
  have l : Reads (vec4 (U / A) R S T) y := four (ru.div r nz) s v w
  obtain ⟨p, k, b⟩ := span (x := Ax.srad y) h
  refine ⟨x 0 - u / a, y, _, l, by unfold Yard; exact (k.uniq (model_srad trivial l)) ▸ b, ?_⟩
  filter_upwards [e] with _ f
  refine ⟨ext4 (show x 0 = u / a + (x 0 - u / a) by abel) rfl rfl rfl, ?_⟩
  by_cases q : a = 0
  · rw [q, zero_mul]
    exact ⟨0, by simp⟩
  rwa [mul_sub, mul_div_cancel₀ _ q]

section
variable [UIdx] {t u : ℝ} {c : Screw ℝ}

def Near (v k : Wine) (x : V 4) :=
  ContDiffAt ℝ ∞ k x ∧ jnorm depth (k - v) x ≤ d ^ s 555

theorem shifted_map (z : Whole (c.b * t - u)) (y) :
    c.map (Ax.shiftT t y) = Ax.shiftT (c.a * t) (c.map (Ax.rot u y)) := by
  rw [Screw.Theory.real.map_shift, Ax.rot_shiftT, Screw.Theory.real.map_rot,
    ← Ax.rotM_mulVec, z.spin, Ax.rotM_mulVec]

theorem shifted_pull (z : Whole (c.b * t - u)) (k y) :
    c.pull k (Ax.shiftT t y) =
      pull (Ax.rotM u) (c.pull (k ∘ Ax.shiftT (c.a * t)) (Ax.rot u y)) := by
  unfold Screw.pull
  rw [Screw.Theory.real.jet_shift, z.spin, ← Screw.Theory.real.jet_rot, shifted_map z]
  exact pull_mul ..

theorem Near.shift {v k y} (p : Period v) (w : Whole t) (h : Near v k (Ax.shiftT t y)) :
    Near v (k ∘ Ax.shiftT t) y := by
  refine ⟨h.1.comp _ (by rw [Test.shiftT]; fun_prop), ?_⟩
  have e : k ∘ Ax.shiftT t - v = (k - v) ∘ Ax.shiftT t := by
    funext x; simp [p.shift w]
  rw [e]
  simpa only [jnorm_le_iff, Test.shiftT, Function.comp_def,
    iteratedFDeriv_comp_add_right] using h.2

theorem Near.refl {v : Wine} (h : ContDiff ℝ ∞ v) (x) : Near v v x := by
  refine ⟨h.contDiffAt, ?_⟩
  rw [jnorm_le_iff, sub_self]
  intro i hi; simpa using pow_nonneg d_pos.le (s 555)

end

/-- A sector: a reference stage with period and clock (direction
physical → computational). -/
structure Handle where
  clock : Screw K
  c : Hy (Screw ℝ)
  mild : clock.Mild
  reads : Reads clock c
  stage : Flask
  v : Hy Wine
  draw (X : KV 4) : DrawsAt stage v X
  smooth : Ev (ContDiff ℝ ∞ v)
  period : Ev (Period v)

namespace Handle
variable (a : Handle)

def kept := a.clock.pull a.stage

def Fits (x : Hy (V 4)) (g : Hy Wine) :=
  Ev (∃ k, Near a.v k (a.c.map x) ∧ g =ᶠ[𝓝 x] a.c.pull k)

open Screw.Theory

theorem stable (y : Yard X) :
    Stable X a.clock.map a.clock.jet a.c.map a.c.jet :=
  ⟨hol_map a.mild.b _, map_disc le_rfl a.mild (price_srad_iff.mp y.exactP.price),
   ⟨hol_jet a.mild.b _, fun _ h => jet_price a.mild
      (price_srad_iff.mp (y.ball h).exactP.price)⟩,
   (models_map a.reads).drawsAt (tame_map a.reads) ⟨0, Set.subset_univ _⟩,
   (models_jet a.reads).drawsAt (tame_jet a.reads) ⟨0, Set.subset_univ _⟩⟩

theorem tiny (h : Ev (Near a.v k x)) : JetAt thin depth (stepR tint) (k - a.v) x := by
  constructor
  · filter_upwards [a.smooth, h] with _ v l
    exact (l.1.sub v.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  · refine .trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
      (stepR_thin_iff (p := s 555) |>.mpr (by zprice []))
    filter_upwards [h] with _ l
    rw [stepR_eq, Block.zoom_eps, Real.rpow_natCast]
    exact l.2

variable {F : Flask}

theorem mirror (r : Reads X x) (y : Yard X) (f : Haze (a.kept - F) X)
    (h : Ev (Near a.v k (a.c.map x))) :
    Mirror X x F (a.c.pull k) := by
  have m := a.stable y
  exact ⟨_, a.c.pull a.v,
    (m.mat.transpose.matrix_mul ((a.draw _).comp m.map)).matrix_mul m.mat, f,
    (m.jet r (a.tiny h)).congr (.of_forall <| Eventually.of_forall fun _ => by
      simp only [Pi.sub_apply, map_sub]; rfl)⟩

theorem read (r : Reads X x) (y : Yard X) (f : Haze (a.kept - F) X)
    (h : a.Fits x g) : Mirror X x F g := by
  obtain ⟨_, z⟩ := ev_exists.mp h
  obtain ⟨k, e⟩ := ev_and.mp z
  exact (a.mirror r y f k).congr (EventuallyEq.refl ..) e

/-- Even at arbitrarily large real times we have a matched sample. -/
theorem looks (h : Ev (Lawn x)) (f : a.Fits x g)
    (k : ∀ X, Yard X → Sample X F ∧ Haze (a.kept - (base + F)) X) :
    Looks x g := by
  obtain ⟨t, y, Y, r, w, e⟩ := recent h a.reads.1 a.mild.ne_zero
  obtain ⟨u, U, d, z⟩ := wrap (a.c.b * t)
  have m := rotStable d Y
  obtain ⟨s, o⟩ := k _ (w.rotated U)
  refine ⟨_, _, _, _, r, w, (ev_and.mp e).1, s.rotated, ?_⟩
  obtain ⟨v, n⟩ := ev_exists.mp f
  have v' : Ev (Near a.v (v ∘ Ax.shiftT (a.c.a * t)) (a.c.map (Ax.rot u y))) := by
    filter_upwards [e, z, n, a.period] with _ e z n p
    apply Near.shift p e.2
    rw [← shifted_map z, ← e.1]
    exact n.1
  refine (m.mirror r (a.mirror (m.map.reads r) (w.rotated U) o v')).congr ?_ ?_
  · refine ⟨0, fun _ hy => ?_⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, toricPull (w.ball hy).toric]
  · filter_upwards [e, z, n] with _ e z n
    have l := n.2
    rw [e.1] at l
    have c : ContinuousAt (Ax.shiftT t) y := by rw [Test.shiftT]; fun_prop
    filter_upwards [c.eventually l] with _ b
    rw [Function.comp_apply, b, shifted_pull z]

end Handle

/-! ## Handles for the sectors -/

variable [Forecast] [Loop] [Fleet] [Table] [Vista] [Fill.Flask]
variable [Room.Station.Backdrop] [Ell.Respond] [Threshold] [Full]

def central : Handle where
  clock := 1
  c := 1
  mild := ⟨.one, .zero⟩
  reads := ⟨.one, .zero⟩
  stage := readCloth Table.q
  v := Table.q
  draw _ :=
    let t := (Full.holds.bed .main).tame
    t.models_shadowZ.drawsAt t ⟨0, Set.subset_univ _⟩
  smooth := Full.holds.clean.mono fun h => (h.bed .main).1
  period := Full.holds.clean.mono fun h x => ((h.bed .main).2.toric x).time Turn

def annular (l : Lane) {k : Screw K} {r : Hy (Screw ℝ)}
    (m : k.Mild) (h : Reads k r) : Handle where
  clock := k
  c := r
  mild := m
  reads := h
  stage := readCloth (Vista.venue l)
  v := Vista.venue l
  draw _ :=
    let v := Full.holds.venue l
    v.models.drawsAt v.tame ⟨0, Set.subset_univ _⟩
  smooth := (Full.holds.venue l).smooth
  period := (Full.holds.venue l).time_raw

def handle : Sector → Handle
 | none => central
 | some .main => annular .main (k := 1) (r := 1) ⟨.one, .zero⟩ ⟨.one, .zero⟩
 | some (.disk i) =>
    let m := Full.holds.mild i
    annular (.disk i) (Screw.Theory.unwind_mild m)
      (Screw.reads_unwind (Full.holds.screw i) m.ne_zero)

theorem kept (l) : (handle l).kept = Bridge.sector l := by
  rcases l with _|(_|_)
  · exact Screw.Theory.zoom.pull_one _
  · exact Screw.Theory.zoom.pull_one _
  · rfl

section
variable [Aperture] [Play] [MainEnv] [DiskEnv]

theorem handleFits {l} (h : Ev (ours.Matches g x l)) :
    (handle l).Fits x g := by
  rcases l with _|(_|_)
  · unfold Handle.Fits
    filter_upwards [h, (handle none).smooth] with _ h c
    refine ⟨_, Near.refl c _, ?_⟩
    rw [show (handle none).c = (1 : Screw ℝ) from rfl, Screw.Theory.real.pull_one]
    exact h
  · unfold Handle.Fits
    filter_upwards [h] with _ h
    rw [show (handle (some .main)).c = (1 : Screw ℝ) from rfl, Screw.Theory.real.map_one]
    exact ⟨g, h, by rw [Screw.Theory.real.pull_one]⟩
  · exact h

end

theorem Handle.analytic (a : Handle) (y : Yard X)
    (h : HolAt a.stage (a.clock.map X)) : HolAt a.kept X :=
  let s := a.stable y
  let j : HolAt a.clock.jet X := ⟨_, s.clean.hol⟩
  ((j.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap).mul
    (h.comp ⟨_, s.hol⟩)).mul j

theorem diskAnalytic (i) (y : Yard X) :
    HolAt (handle (some (.disk i))).kept X :=
  Handle.analytic _ y ⟨_, (Full.holds.venue (.disk i)).width.hol _⟩

/-! ## The common approximation -/

theorem Yard.radius (y : Yard X) : |srad X - 3| ≤ 0.45 := by
  obtain ⟨_, ⟨a, b⟩, u⟩ := y
  norm_num
  exact (((u.sub (.ofNat 3)).abs).lt
    ((Shadows.ofNat 9).div (.ofNat 20) (by norm_num)) (by rw [abs_lt]; constructor <;> linarith)).le

theorem Yard.region (y : Yard X) : X ∈ kBelt := by
  obtain ⟨l, u⟩ := abs_le.mp y.radius
  exact .inl ⟨le_trans (by norm_num) (le_sub_iff_add_le.mp l),
    (sub_le_iff_le_add.mp u).trans (by norm_num)⟩

theorem toric_sub {F G : Flask} (h : ToricAt F X) (k : ToricAt G X) :
    ToricAt (F - G) X :=
  ⟨fun t => sub_eq_sub_iff_add_eq_add.mpr (by rw [h.time, k.time]),
   fun z => by simp only [Pi.sub_apply, h.axial, k.axial, mul_sub, sub_mul]⟩

theorem sharper {p w p' w' : ℝ} {F}
    (h : Bridge.Feather w p F) (y : Yard X)
    (hp : p' ≤ p) (hw : w ≤ w') (hz : 0 ≤ w') : Strip p' w' F X :=
  ⟨(h.width _ y.region).mono (disc_anti hw), fun _ d =>
    (h.price _ (y.ball (disc_anti hz d)).region).mono hp⟩

variable [KRespond] [RawFamily] [Bridge.Gear] [Bridge.Cargo]
variable [RawVac.Theory] [LightTheory] [Round.Silver]

open Bridge.Cargo (hard tuned)
open Bridge.Gear (quality fire)

/-- Common nectar. -/
def oak : Nectar :=
  let sol := LightTheory.sol (RawVac.Theory.quality (Round.Silver.valid tuned)).light
  { soft := Round.naked fire.θ - base
    toric := fun _ y => toric_sub (sol.toric _ y.region) y.toric
    lifts := (sol.lifts.mono (fun _ y => Yard.region y)).sub
      ⟨Kerr.bl holeSpin, fun _ h _ x => (Yard.draw h).reads x⟩
    clear := fun _ y =>
      have e : 0 ≤ quiet := by zprice []
      ⟨(Round.Silver.clear tuned _ y.region).sub (y.strip.hol.mono (disc_anti e)),
       fun _ d => Round.Silver.close tuned _ (y.ball (disc_anti e d)).region⟩
    far := fun y p h r =>
      (Round.Silver.far tuned p h _ y.region r).sub (y.strip.hol.mono (disc_anti p)) }

def stave (j) : Stave j where
  δ := fire.δ j
  detune := quality.detune j
  page := fire.x.hard j
  quality := quality.hard j
  peak Z ψ := (quality.peak j Z ψ).mono (by zprice [])
  vanishes := quality.vanishes j
  mean := quality.mean j
  mixed := quality.mixed j
  hard := hard j
  support h := ((Bridge.Cargo.raw j).support h).1
  atlas := (Bridge.Cargo.raw j).atlas

def tin : Tin := ⟨oak, stave⟩

def blend (l) := oak.soft + Bridge.optional hard l

theorem aged (l) (y : Yard X) :
    Haze ((handle l).kept - (base + blend l)) X := by
  rw [kept, blend, ← add_assoc, show base + oak.soft = Round.naked fire.θ
    from add_sub_cancel ..]
  obtain ⟨_, _, a, b, c⟩ := Bridge.Cargo.expand l
  refine ⟨_, _, sharper a y (by zprice []) (by zprice []) (by zprice []),
    sharper b y (by zprice []) (by zprice []) (by zprice []), 0, fun Y d => ?_⟩
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, c Y (y.ball d).radius]
  abel

theorem fresh (i) (y : Yard X) : HolAt (hard i) X := by
  have a := (diskAnalytic i y).sub (aged (some (.disk i)) y).paid.hol
  rw [← Pi.sub_def, sub_sub_cancel, blend, ← add_assoc] at a
  have b := a.sub ((show HolAt base X from ⟨_, y.strip.hol⟩).add (oak.sample y).hol)
  rw [← Pi.sub_def, ← Pi.add_def, add_sub_cancel_left] at b
  exact b

theorem scent (l) (y : Yard X) : Sample X (blend l) := by
  rcases l with _|(_|i)
  · simpa [blend, Bridge.optional] using oak.sample y
  · simpa [blend, Bridge.optional] using oak.sample y
  exact (oak.sample y).add ((stave i).sample (fresh i y))

variable [Aperture] [Play] [MainEnv] [DiskEnv]
variable {l : Sector}

theorem query (h : Ev (ours.Evaluates g)) (p : Ev (Outer x)) :
    Ev (ContDiffAt ℝ ∞ g x) ∧ ∃ l, Ev (ours.Elected x l) ∧ Ev (ours.Matches g x l) := by
  obtain ⟨c, e⟩ := ev_and.mp ((h.and p).mono fun h => h.1 _ h.2)
  obtain ⟨u, m⟩ := ev_exists.mp e
  obtain ⟨l, _, a⟩ := fixed (i := u) Set.finite_univ (.of_forall trivial)
  exact ⟨c, l, ev_and.mp (by
    filter_upwards [m, a] with _ m b; rwa [← b])⟩

theorem looks (p : Ev (Lawn x)) (m : Ev (ours.Matches g x l)) : Looks x g :=
  (handle l).looks p (handleFits m) (fun _ y => ⟨scent l y, aged l y⟩)

/-! ## Election and completion -/

variable [GenericTheory] [Rain.River] [Fill.Kit]

theorem find_small (j) {q} (h : Focus q) (p : Price 0 (pin j q)) :
    Cart.size ((Belt.base (.disk j)).find (polar q)) ≤ 1 / 4 := by
  rw [Belt.find, srad_polar h.deck.dom, latitude_polar h.deck.dom]
  apply le_of_lt
  refine Shadows.lt (High.shadows (Cart.high_size.mpr ?_))
    (Shadows.one.div (.ofNat _) (by norm_num)) (by norm_num)
  unfold pin pinpoint at p
  change High 0 ((DZ * K.real (Loop.L (.disk j)))⁻¹ • (Atlas.unmer (bot2 q) - loc j))
  rw [mul_inv, ← map_inv₀]
  zprice [p, Price.real ((Loop.L (.disk j))⁻¹)]

theorem tight {q} (h : Focus q) :
    |srad (polar q) - 3| ≤ 0.04 ∧ |polar q 3| ≤ 0.04 := by
  rw [srad_polar h.deck.dom]
  have r : Shadows (q 2) 3 := Shadows.apply h 0
  have y : Shadows (q 3) 0 := Shadows.apply h 1
  have u : Shadows (1 / 25 : K) (1 / 25) := Shadows.one.div (Shadows.ofNat 25) (by norm_num)
  norm_num
  exact ⟨((r.sub (.ofNat 3)).abs.lt u (by norm_num)).le,
    ((r.mul y.sin).abs.lt u (by norm_num)).le⟩

theorem absent (r : Reads X x) (e : Ev (ours.Elected x l))
    {j} (neq : l ≠ some (.disk j)) : (stave j).Blank X := by
  by_contra nz
  obtain ⟨q, h, rfl, p⟩ := (stave j).find nz
  obtain ⟨i, k, m⟩ := (e.and (Fill.Kit.core r j (find_small j h p) (tight h))).exists
  exact neq (m 0 _ (by simpa using k))

theorem spill (l) (F : Center → Flask) (Y)
    (h : ∀ j, l ≠ some (.disk j) → F j Y = 0) :
    (∑ j, F j) Y = Bridge.optional F l Y := by
  rw [Finset.sum_apply]
  rcases l with _|(_|i)
  · exact Finset.sum_eq_zero fun j _ => h j (by simp)
  · exact Finset.sum_eq_zero fun j _ => h j (by simp)
  exact Fintype.sum_eq_single i (fun j n => h j (by rintro h; cases h; exact n rfl))

theorem unanimous (r : Reads X x) (e : Ev (ours.Elected x l)) :
    tin.world =ᶠ[nhdsZ X] base + blend l := by
  apply (EventuallyEq.refl ..).add
  apply (EventuallyEq.refl ..).add
  have m : ∀ᶠ Y in nhdsZ X, ∀ j, l ≠ some (.disk j) → hard j Y = 0 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun neq => absent r e neq
  exact m.mono (fun Y => spill _ _ Y)

theorem still (h : Ev (ours.Evaluates g)) : Still tin g := by
  intro q d x r
  have k := model_srad trivial r
  rw [srad_polar d.dom] at k
  have p : Ev (Test.Work x) := by
    obtain ⟨_, ⟨lo, hi⟩, sh⟩ := d.r
    filter_upwards [(Reads.real 2.74).ev_lt k
        ((Shadows.real _).lt sh ((by norm_num : (2.74 : ℝ) < _).trans_le lo)),
      k.ev_lt (Reads.real 3.26) (sh.lt (.real _) (hi.trans_lt (by norm_num)))]
      with _ l u
    exact ⟨l.le, u.le⟩
  obtain ⟨a, l, e, m⟩ := query h p
  exact ⟨((handle l).read r d.yard (aged l d.yard) (handleFits m)).congr
    (unanimous r e) (.of_forall (EventuallyEq.refl ..)), a⟩

theorem cipher : Cipher where
  stamp := ev_forall.mpr fun _ => ev_imp.mpr fun h =>
    Test.wax (still h).loaded (fun _ p =>
      let ⟨_, _, _, m⟩ := query h p
      looks (p.mono fun q => Set.Icc_subset_Icc (by norm_num) (by norm_num) q) m)
  lower := Test.lower fun _ p =>
    looks (l := some .main) (p.mono fun q => Set.Icc_subset_Icc (by norm_num) (by norm_num) q)
      ((handle (some .main)).smooth.mono fun h => Near.refl h _)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Barrel.Shop.cipher

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Shop
