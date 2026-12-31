module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor

/-!
# Returning the symbols to an annulus

Internalizing compact support and reducing operators from the large
ambient cutoff to one annulus. We can work at the larger cutoff in
all covariance calculations, as clipping the final synthesis has
negligible cost.

`reads_of_wide` is the criterion used both for horizontal slices
and for deformed slices. It reduces the required wave-column
property to:

* approximate synthesis with a compact symbol;
* covariance statement with a compact target symbol;
* identification of that target on the chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Stat Set
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "K" => capFreq

variable {E I J : Type} {b : Budget}

structure Width (b : Budget) (U : Hy ℝ) : Prop where
  cost : U ≲[b] 1
  large : Ev (4 ≤ U)

variable {U U' : Hy ℝ}

/-- Fits in an annulus with margin. -/
def Encircled (n U : ℝ) (ξ : X) : Prop :=
  4 * n ≤ U * rad ξ ∧ 4 * rad ξ ≤ U * n

theorem Width.pos (h : Width b U) : Ev (0 < U) :=
  h.large.mono fun h => by linarith

theorem Width.max (h : Width b U) (g : Width b U') : Width b (max U U') where
  cost := b.bound_one.mpr (b.max_ok (b.bound_one.mp h.cost) (b.bound_one.mp g.cost))
  large := h.large.mono fun h => h.trans (le_max_left ..)

variable [Freq]

def Covers [Zero E] (U : Hy ℝ) (f : Hy (PS 3 → E)) : Prop :=
  Ev (∀ z, f z ≠ 0 → Encircled N U z.2)

omit [Freq] in
theorem rad_order (x : Hy X) : rad x ≐[b] ‖x‖ :=
  ⟨.trans (.of_le (.of_forall (rad_nonneg _)) (.of_forall (rad_le _))) (by ugrow []),
   .norm_of_le (.of_forall (norm_le_rad _)) (.refl _)⟩

theorem exists_width {ι : Hy Type} [∀ [UIdx], Nonempty ι]
    (p : Family (ι → Prop)) (ξ : Family (ι → X))
    (h : ∀ i : Family ι, Ev (p i) → ‖ξ i‖ ≐[b] N) :
    ∃ U : Hy ℝ, Width b U ∧ Ev (∀ i, p i → Encircled N U (ξ i)) := by
  have g := fun i hi => (rad_order _).trans (h i hi)
  obtain ⟨a, ha, _, ga⟩ := b.uniform p (fun _ => 4 * N) (fun i => rad (ξ i))
    (fun i hi => by ugrow [g i hi])
  obtain ⟨c, hc, _, gc⟩ := b.uniform p (fun i => 4 * rad (ξ i)) (fun _ => N)
    (fun i hi => by ugrow [g i hi])
  refine ⟨max 4 (max a c), ⟨b.bound_one.mpr (b.max_ok (b.const _) (b.max_ok ha hc)),
    .of_forall (le_max_left ..)⟩, ?_⟩
  filter_upwards [ga, gc, Freq.scale.pos] with j ga gc hn i hi
  specialize ga i hi
  specialize gc i hi
  rw [abs_of_nonneg (rad_nonneg _)] at ga
  rw [abs_of_pos hn] at gc
  exact ⟨(le_abs_self _).trans (ga.trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_left ..)) (rad_nonneg _))),
    (le_abs_self _).trans (gc.trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_right ..)) hn.le))⟩

omit [Freq] in
theorem Encircled.mono {n U U' : ℝ} {ξ : X} (h : Encircled n U ξ) (hn : 0 < n)
    (le : U ≤ U') : Encircled n U' ξ :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right le (rad_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right le hn.le)⟩

theorem Covers.mono [Zero E] {f : Hy (PS 3 → E)} (h : Covers U f) (le : Ev (U ≤ U')) :
    Covers U' f := by
  unfold Covers
  filter_upwards [h, Freq.scale.pos, le] with i h hn le
  exact fun z hz => (h z hz).mono hn le

variable {u s r A : Hy ℝ}

theorem OnRing.width [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Z → E)}
    (hf : OnRing b u s r A f) : ∃ U : Hy ℝ, Width b U ∧ Covers U (slice f u s) :=
  exists_width _ _ (fun _ h => hf.supp h)

/-- Convert actual frequencies to normalized frequencies. -/
def normalized (n : ℝ) (f : PS 3 → E) (z : PS 3) : E :=
  f (z.1, n • z.2)

theorem OnRing.ringSym [Fintype I] [Fintype J] {f : Hy (MS I J)}
    (hf : OnRing b u s 1 1 f) (w : Width b U) (hc : Covers U (slice f u s)) :
    RingSym b U (normalized N (slice f u s)) where
  width := w.cost
  large := w.large
  per := hf.ball.per.mono fun h ξ => h (N • ξ)
  supp := by
    filter_upwards [hc, w.pos, Freq.scale.pos] with i hc hu hn
    have sub : tsupport (normalized N (slice f u s)) ⊆
        {z | rad z.2 ∈ Icc (2/U) (U/2)} := by
      refine closure_minimal ?_
        (isClosed_Icc.preimage (continuous_rad.comp continuous_snd))
      intro z hz
      obtain ⟨ha, hc'⟩ := hc (z.1, N • z.2) hz
      rw [rad_smul, abs_of_pos hn] at ha hc'
      constructor
      · rw [div_le_iff₀ hu]
        apply le_of_mul_le_mul_right _ hn
        linarith
      · apply le_of_mul_le_mul_right _ hn
        linarith [mul_pos hu hn]
    exact fun _ hz => sub hz
  jet z := by
    apply NiceAt.one_iff.mp
    have hj := hf.ball.good z.1 (N • z.2)
    simpa only [NiceAt, inv_one, one_smul, GoodAt, normalized, Prod.fst_add, Prod.snd_add,
      smul_add] using hj

theorem Width.sub (w : Width b U) (hb : b ≤ subpow) (I : Type) :
    Ev (Rf.ann (I := I) U N ⊆ portBox K) := by
  have h : U * N ≺ₛ K := by fgrow [w.cost.mono hb, Freq.scale.cap]
  exact (strict_le h capFreq_pos).mono fun hi _ hk =>
    (norm_le_brk _).trans (hk.2.trans hi)

theorem Width.enclose (w : Width b U) (hb : b ≤ subpow)
    {x y : Hy X} (hx : Ev (Encircled N U x)) (h : ‖y - x‖ ≺ₛ N) :
    Ev (brk y ∈ Icc (N/U) (U*N)) := by
  have gap : brk y - brk x ≺ₛ N / U := by
    refine (Budget.Bound.of_abs_le (.of_forall (fun [_] => (abs_brk_sub_le y x).trans
      (le_abs_self _)))).trans_strict ?_
    fgrow [w.cost.mono hb, w.pos, h]
  filter_upwards [gap.strict.lt, hx, w.large, Freq.huge.one_lt] with i hg hx hu hn
  have up : 1 ≤ U := by linarith
  have hp : 0 < U := by linarith
  have hn0 : 0 < N := by linarith
  rw [abs_of_pos (div_pos hn0 hp), abs_lt] at hg
  have e : eucl x = rad x := by simp only [eucl, rad, dotProduct, pow_two]
  have lo : 4 * (N/U) ≤ brk x := by
    apply le_trans _ (eucl_le_brk _)
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm _ U]
    rw [e]
    exact hx.1
  have hi : brk x ≤ 1 + rad x := by rw [← e]; exact brk_le_one_add_eucl _
  have t := mul_le_mul_of_nonneg_right hu hn0.le
  exact ⟨by linarith [div_pos hn0 hp], by linarith [hx.2, div_le_self hn0.le up]⟩

/-! ## Clipping -/

omit [Freq] in
theorem clip_mat (t : Set J) (s : Set I) (X₀ : Op I J) (j : J) (i : I) :
    let e := mat (X₀ - projOp t ∘ₗ X₀ ∘ₗ projOp s) j i
    (‖e‖ ≤ ‖mat X₀ j i‖) ∧ (j ∈ t → i ∈ s → e = 0) := by
  change (‖mat X₀ j i - mat (sandwich (projOp t) (projOp s) X₀) j i‖ ≤ _) ∧ _
  constructor
  · by_cases hj : j ∈ t
    · by_cases hi : i ∈ s
      · rw [mat_sandwich _ hj hi, sub_self, norm_zero]
        exact norm_nonneg _
      rw [(box_sandwich ..).inp.mat_eq_zero j hi, sub_zero]
    rw [(box_sandwich ..).out.mat_eq_zero hj, sub_zero]
  · exact fun hj hi => sub_eq_zero.mpr (mat_sandwich _ hj hi).symm

section

variable [HardAPI] [Fintype I] [Fintype J]

theorem Width.active {f : Hy (MSym 3 I J)}
    (w : Width b U) (hb : b ≤ subpow) (sep : Gap N r)
    (hf : SymReg r f) (hc : Covers U f)
    (k : Hy (Λ 3 × J)) (l : Hy (Λ 3 × I)) (hm : ¬ Tiny ‖mat (op K 0 f) k l‖) :
    Ev (k ∈ Rf.ann U N) ∧ Ev (l ∈ Rf.ann U N) := by
  obtain ⟨j, hj⟩ := ev_eq_const_finite k.2
  obtain ⟨i, hi⟩ := ev_eq_const_finite l.2
  have hm' : ¬ Tiny ‖mat (op K 0 f) (k.1, j) (l.1, i)‖ := by
    intro h
    refine hm (h.of_eq ?_)
    filter_upwards [hj, hi] with n hj hi
    rw [← hj, ← hi]
  obtain ⟨near, x, hx⟩ := hf.mat_visible sep.slow 0 hm'
  simp only [qtCenter_zero] at hx
  have h : Ev (Encircled N U (freq l.1)) := by
    filter_upwards [hc, visible_ne_zero hx] with n hc hx
    exact hc _ hx
  refine ⟨w.enclose hb h (near.trans_strict sep.gap), w.enclose hb h ?_⟩
  simp only [sub_self, norm_zero]
  exact Budget.Bound.trans_strict .zero Freq.large

/-- Clip outputs and any number of inputs outside the annulus.
The matrix coefficients lost are negligible. -/
theorem Width.clip {f : Hy (MSym 3 I J)} {s : Hy (Set (Λ 3 × I))}
    (w : Width b U) (hb : b ≤ subpow) (sep : Gap N r)
    (hf : SymReg r f) (hc : Covers U f)
    (hs : Ev (Rf.ann U N ⊆ s)) (hS : Ev (s ⊆ portBox K)) :
    DustOp (op K 0 f - projOp (Rf.ann U N) ∘ₗ op K 0 f ∘ₗ projOp s) := by
  apply dustOp_of_mat
  · filter_upwards [hS, w.sub hb J] with n hS ht
    exact (box_op ..).sub ((box_sandwich ..).mono hS ht)
  intro k l
  by_cases h : Tiny ‖mat (op K 0 f) k l‖
  · exact h.of_bound (.norm_of_le (.of_forall (fun [_] => (clip_mat ..).1)) (.refl _))
  obtain ⟨hk, hl⟩ := w.active hb sep hf hc k l h
  apply Tiny.of_zero
  filter_upwards [hk, hl, hs] with n hk hl hs
  exact norm_eq_zero.mpr ((clip_mat ..).2 hk (hs hl))

theorem Width.act_clip [PacketAPI] {f : Hy (MSym 3 I J)}
    (w : Width b U) (hb : b ≤ subpow) (sep : Gap N r)
    (hf : SymReg r f) (hc : Covers U f) {z : Hy (Field I)} (hz : TReg z) :
    act K 0 f z ≋ vsynth (projOp (Rf.ann U N) (op K 0 f (vanalyze z))) := by
  have h := w.clip hb sep hf hc (w.sub hb I) (.of_forall id)
  have e [UIdx] : op K 0 f ∘ₗ projOp (portBox K) = op K 0 f := (box_op ..).inp
  simp only [e] at h
  have hs : Ev (OutSupp (portBox K) (op K 0 f - projOp (Rf.ann U N) ∘ₗ op K 0 f)) :=
    (w.sub hb J).mono fun sub => (box_op ..).out.sub ((outSupp_projOp.comp _).mono sub)
  apply Fuzz.sub_zero_iff.mp
  simpa only [map_sub, LinearMap.sub_apply, realize_apply, act_apply, LinearMap.comp_apply]
    using h.realize_cap hs hz

end

/-! ## The criterion -/

theorem Error.congr {T T' : Hy (Op I J)} (h : Error b T) (e : Ev (T = T')) : Error b T' :=
  ⟨h.op.congr e, h.hs.congr (e.mono (congrArg _))⟩

theorem Error.both {T : Hy (Op I I)} (h : Error b T) (S : Hy (Set I)) :
    Error b (projOp S ∘ₗ T ∘ₗ projOp S) := by
  have hp (b : Budget) : OBd b 1 1 (projOp S) 1 :=
    ⟨1, .of_forall (bd_projOp ..), .refl _⟩
  constructor
  · simpa only [one_mul] using (hp _).comp_right (h.op.comp (hp _))
  · simpa only [one_mul, mul_one] using
      (hp b).vec_comp_one (h.hs.vec_comp_one (hp b) h.op.maps)

omit [Freq] in
theorem bandOp_clip [Fintype I] (q : MSym 3 I I) {n U R : ℝ} (hn : n ≠ 0)
    (h : Rf.ann (I := I) U n ⊆ portBox R) :
    bandOp n U (normalized n q) =
      projOp (Rf.ann U n) ∘ₗ op R 0 q ∘ₗ projOp (Rf.ann U n) := by
  have e : (fun z : PS 3 => normalized n q (z.1, n⁻¹ • z.2)) = q :=
    funext fun z => by rw [normalized, smul_inv_smul₀ hn]
  rw [bandOp, e, op_eq]
  apply LinearMap.ext
  intro v
  change _ = projOp _ (projOp _ (qt _ _ (projOp _ (projOp _ v))))
  rw [projOp_projOp, projOp_projOp, inter_eq_self_of_subset_left h, inter_eq_self_of_subset_right h]
  rfl

open Stat.D

theorem reads_of_wide [HardAPI] [PacketAPI] [Fintype I]
    {c : Hy Chart} {d : Hy Core} {bs : Family (Backstage NoiseSlot)}
    {e : Hy Render.Seed} {j : Hy ℤ} {h : Hy (X → ℝ)}
    {f : Hy (MS I JetIx)} {q : Hy (MS JetIx JetIx)} {z : Family (NoiseSlot → Field I)}
    {Y : Family (Op NoiseSlot (Λ 3 × JetIx))}
    (hb : b ≤ subpow) (sep : Gap N r)
    (lamp_cost : ∀ x : Hy X, lamp c (point c h x) ≲ₛ 1)
    (hf : OnRing b u s r 1 f) (hq : OnRing b u s 1 1 q)
    (hid : Ev (Identifies c d j h (normalized N (slice q u s))))
    (hz : ∀ i : Family NoiseSlot, TReg (z i))
    (col : Ev (∀ i, Y (unit i) = op K 0 (slice f u s) (vanalyze (z i))))
    (cov : Error b (Y ∘ₗ adj Y - op K 0 (slice q u s)))
    (approx : ∀ (x : Hy X) (i : Family NoiseSlot), Ev (point c h x ∈ c.zone (1/10)) →
      ‖bs.slot N c e j (c.phys j (point c h x)) i -
        lamp c (point c h x) • act K 0 (slice f u s) (z i) x‖ ≲ₛ N ^ (-350 : ℝ)) :
    Reads b c d bs e j h := by
  obtain ⟨U₁, w₁, c₁⟩ := hf.width
  obtain ⟨U₂, w₂, c₂⟩ := hq.width
  let U : Hy ℝ := max U₁ U₂
  have w : Width b U := w₁.max w₂
  refine ⟨_, U, projOp (Rf.ann U N) ∘ₗ Y,
    hq.ringSym w (c₂.mono (.of_forall (le_max_right ..))), hid,
    .of_forall ⟨inSupp_univ _, outSupp_projOp.comp _⟩, ?_, ?_⟩
  · refine (cov.both (Rf.ann U N)).congr ?_
    filter_upwards [w.sub hb JetIx, Freq.scale.pos] with n sub hn
    rw [bandOp_clip _ hn.ne' sub, adj_projOp_comp, LinearMap.sub_comp, LinearMap.comp_sub]
    rfl
  refine ev_forall.mpr fun x => ev_forall'.mpr fun i => ev_imp.mpr fun hc => ?_
  have clip := w.act_clip hb sep (hf.band hb sep.slow Tame.one).reg
    (c₁.mono (.of_forall (le_max_left ..))) (hz i)
  have h1 := (clip.norm_sub x).small (tameN (-350))
  have h2 : ‖lamp c (point c h x) • act K 0 (slice f u s) (z i) x -
      lamp c (point c h x) • vsynth (projOp (Rf.ann U N) (Y (unit i))) x‖ ≲ₛ N ^ (-350 : ℝ) := by
    simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
    refine .trans (.of_ev_eq ?_) (((lamp_cost x).abs.mul h1).trans (by ugrow []))
    filter_upwards [col] with n he using by rw [he]
  exact strict_le (((approx x i hc).norm_gap_trans h2).trans_strict
    (by fgrow [Freq.large, Freq.scale.pos]))
    (Freq.scale.pos.mono fun hn => by positivity)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
