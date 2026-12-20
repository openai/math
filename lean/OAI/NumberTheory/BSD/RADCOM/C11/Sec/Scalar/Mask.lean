module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Deck
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Weave

/-!
# Scalar degree: lane masks and changes of atlas

Lifting multipliers. If a cut lives on a set S of lanes:

* To upper bound, a twist making all those lane degrees negative
  has zero sections supported there.
* To shift by a common line on S (for cuts stable under parameter
  multipliers), transfer through the cut by a multiplier chosen
  depending on parameter but independently of the lane on S.

In both, amplification removes the bounded twist loss.

Also invariance under commuting units.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Ob Hom Filter Topology

variable {C : Sheet} {V : C.Ob} [C.Length] [C.Complete]

namespace SectCode

variable {T : Type} {s s' : SectCode V T}

/-- Evaluation-wise injection on all needed images gives rank comparison. -/
lemma through_compare (f : s.obj.Hom s'.obj) (m : T → V.End)
    (eq : ∀ t, s'.eval t ⊚ₜ f = m t ⊚ₜ s.eval t)
    {D} (hd : s.Detects D) {Y Z}
    (h : ∀ t, (m t).arr.map Y ≤ Z)
    (inj : ∀ t ∈ D, ∀ a ∈ Y, (m t).arr a = 0 → a = 0) :
    len (s.through Y) ≤ len (s'.through Z) := by
  have e (t) : s'.ev t ⊚ f.arr = (m t).arr ⊚ s.ev t := congrArg arr (eq t)
  have sub : f.arr.map (s.through Y) ≤ s'.through Z := by
    refine (s'.le_through_iff _).mpr ⟨by wt, fun t ↦ ?_⟩
    rw [← Arr.map_comp, e, Arr.map_comp]
    exact ((m t).arr.map_mono (s.map_through Y t)).trans (h t)
  have dis : s.through Y ⊓ f.arr.ker = ⊥ := by
    apply bot_unique
    intro x hx
    refine hd (s.through_le_full Y hx.1) fun t ht ↦ ?_
    refine inj t ht _ (s.ev_mem_through Y t hx.1) ?_
    rw [← Arr.comp_apply, ← e, Arr.comp_apply, (Arr.mem_ker.mp hx.2).2, map_zero]
  refine le_trans ?_ (len_mono sub)
  rw [Arr.len_map (by wt), gap, dis]
  simp

end SectCode

variable [C.Linear KB] {I Λ : Type} [Fintype I] [Fintype Λ]
  (g : Grid V I Λ) (A B : Atlas I Λ) (x : I → ℤ)
  [C.Reg] [CodeFacts]

namespace Grid

local notation "ρ" => g.curveReturn x 0
local notation "S" => g.sec A x

omit [C.Length] [C.Complete] [Fintype Λ] [C.Reg] [CodeFacts] in
lemma mul_gen {H u a} (ha : (S H).Gen g.B ρ u a)
    (t) (m : V.End) (q : GridBase I Λ → KB)
    (hm : m * ρ t = ρ t * g.B q) :
    (m ⊚ₜ (S H).eval t) ⊚ₜ a = ρ t * g.B (fun w ↦ q w * u w t) := by
  rw [comp_assoc, ha t, ← mul_def, ← mul_assoc, hm, mul_assoc, ← map_mul]
  rfl

omit [C.Length] [C.Complete] in
lemma lift_mul {H G : Twist} (q : GridBase I Λ → Γ → KB) (m : Γ → V.End)
    (hm : ∀ t, m t * ρ t = ρ t * g.B (fun w ↦ q w t))
    (h : ∀ w u, u ∈ A.curveCode x 0 H.L w → q w * u ∈ B.curveCode x 0 G.L w) :
    ∃ f, ∀ t, (g.sec B x G).eval t ⊚ₜ f = m t ⊚ₜ (S H).eval t := by
  apply (g.sec_model A x H).lift
  intro u hu a ha
  obtain ⟨k,hk⟩ := (g.sec_model B x G).generate _ (fun w ↦ h w _ (hu w))
  exact ⟨k, fun t ↦ (hk t).trans (g.mul_gen A x ha t _ _ (hm t)).symm⟩

variable {Y : C.Cut} {s : Set Λ} {H G : Twist}

lemma through_neg (hy : Y ≤ g.lane.cut s)
    (h : ∀ i ∈ s, H.deg + A.width i x < 0) :
    (S H).through Y = ⊥ := by
  let p := g.lane s
  have hs := g.sec_model A x H
  have zero (t) : p ⊚ₜ (S H).eval t = 0 := by
    apply hs.gen_ext
    intro u hu a ha
    let q := fun w : GridBase I Λ ↦ s.indicator (1 : Λ → KB) w.1
    have hz : (fun w ↦ q w * u w t) = 0 := by
      funext w
      by_cases hw : w.1 ∈ s
      · have he := CodeFacts.code_neg (A.curveLine_twist x 0 H.isTwist w) (h _ hw)
        have z : u w = 0 := by simpa only [Atlas.curveCode, he] using! hu w
        simp [z]
      · simp [q,hw]
    have hm : p * ρ t = ρ t * g.B q := ((g.commutes_lane s).σ _).eq
    rw [g.mul_gen A x ha t p q hm, hz, map_zero, mul_zero, zero_comp]
  apply bot_unique
  intro z hz
  refine hs.detects ((S H).through_le_full _ hz) fun t _ ↦ ?_
  have he : p.arr ((S H).ev t z) = (S H).ev t z :=
    (g.lane.proj s).fix (hy ((S H).ev_mem_through Y t hz))
  rw [← he]
  change (p ⊚ₜ (S H).eval t).arr z = 0
  rw [zero]; rfl

omit [CodeFacts] in
lemma le_of_sq {a b : ℝ} (c : ℝ)
    (h : ∀ (n : ℕ) [NeZero n], (n : ℝ)^2 * a ≤ (n : ℝ)^2 * b + c) :
    a ≤ b := by
  by_contra! hb
  obtain ⟨n,hn⟩ := exists_nat_gt (max (c/(a-b)) 1)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have : NeZero n := ⟨by rintro rfl; norm_num at h₂⟩
  have h₃ := (div_lt_iff₀ (sub_pos.mpr hb)).mp
    (h₁.trans_le (show (n : ℝ) ≤ (n : ℝ)^2 by nlinarith))
  linarith [h n]

lemma lower_amplify {c} (d : ℝ)
    (h : ∀ (n : ℕ) [NeZero n], g.Lower A (n • x) Y ((n : ℝ)^2 * c - d)) :
    g.Lower A x Y c := by
  apply lower_iff_rate.mpr
  intro H
  apply le_of_sq d
  intro n _
  have hp : 0 < (n : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast NeZero.ne n)
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hp]
  refine Lower.rate ((g.lower_nsmul A x n _ _).mp ?_) H
  rw [mul_div_cancel₀ _ hp.ne']
  exact h n

lemma deg_le_width (hy : (g.delta A x).Reg Y) (hs : Y ≤ g.lane.cut s)
    (z : ℤ) (hz : ∀ i ∈ s, A.width i x ≤ z) :
    (g.delta A x).deg Y ≤ len Y * z := by
  apply le_of_sq (len Y)
  intro n _
  let H := Twist.std (-((n : ℤ)^2 * z) - 1)
  refine (((g.lower_nsmul A x n ..).mpr (deg_lower hy)).rate H).trans ?_
  rw [rate_def, g.through_neg A _ hs (H := H), Cut.len_bot]
  · unfold H
    rw [Twist.deg_std]
    push_cast; exact le_of_eq (by ring)
  intro i hi
  rw [Atlas.width_nsmul]
  unfold H
  rw [Twist.deg_std]
  linarith [mul_le_mul_of_nonneg_left (hz i hi) (sq_nonneg (n : ℤ))]

lemma deg_le_lane (hy : (g.delta A x).Reg Y) {i}
    (hi : Y ≤ g.lane.cut {i}) :
    (g.delta A x).deg Y ≤ len Y * A.width i x :=
  g.deg_le_width A x hy hi _ (by simp)

/-- Transfer between atlases by a parameter-only multiplier on s. -/
private lemma through_zone (hy : Y ≤ g.lane.cut s)
    (hz : ∀ v, (g.zone v).arr.map Y ≤ Y)
    (u : (I → Γ) → Γ → KB)
    (h : ∀ w : GridBase I Λ, w.1 ∈ s →
      u w.2 ∈ code (B.curveLine x 0 G.L w - A.curveLine x 0 H.L w))
    {D} (hd : (S H).Detects D) (nz : ∀ t ∈ D, ∀ p, u p t ≠ 0) :
    len ((S H).through Y) ≤ len ((g.sec B x G).through Y) := by
  classical
  let q (w : GridBase I Λ) := if w.1 ∈ s then u w.2 else 0
  let v t p := u (p - pathT 0 x t) t
  let m t := g.zone (v t) * g.lane s
  have he t : m t * ρ t = ρ t * g.B (fun w ↦ q w t) := by
    rw [curveReturn, g.σ_mul_B]
    unfold m
    rw [zone_apply, lane_apply, color_apply, ← map_mul]
    congr 2
    funext w
    by_cases hw : w.1 ∈ s <;> simp [v,q,hw]
  obtain ⟨f,hf⟩ := g.lift_mul A B x (H := H) (G := G) q m he (fun w a ha ↦ by
    unfold q
    split
    · next hw => simpa only [sub_add_cancel] using! code_mul (h w hw) ha
    · rw [zero_mul]; exact Submodule.zero_mem _)
  have eq t a (ha : a ∈ Y) : (m t).arr a = (g.zone (v t)).arr a := by
    unfold m
    rw [arr_mul, Arr.comp_apply, (g.lane.proj s).fix (hy ha)]
  have hy' := hy.trans (g.lane.cut_le_full _)
  apply through_compare f m hf hd
  · intro t
    apply Arr.map_le_iff.mpr
    intro a ha
    rw [eq _ _ ha]
    exact Arr.map_le_iff.mp (hz _) _ ha
  · intro t ht a ha e
    rw [eq _ _ ha] at e
    have unit : IsUnit (v t) :=
      isUnit_iff_exists_inv.mpr ⟨(v t)⁻¹, funext fun _ ↦ mul_inv_cancel₀ (nz t ht _)⟩
    exact ((isUnit_iff_iso _).mp (unit.map g.zone)).mono.inj
      (by wt) (by wt) (by rw [map_zero,e])

private lemma lower_shift_error (hy : Y ≤ g.lane.cut s)
    (hz : ∀ v, (g.zone v).arr.map Y ≤ Y)
    (i : Λ) (h : ∀ j ∈ s, B.L j - A.L j = B.L i - A.L i)
    {c} (hc : g.Lower A x Y c) :
    g.Lower B x Y (c + len Y * ((B.width i x : ℝ) - A.width i x) - 2 * len Y) := by
  apply lower_iff_rate.mpr
  intro G
  let H := Twist.std (G.deg + (B.width i x - A.width i x) - 2)
  have bound : 2 ≤ G.deg + B.width i x - (H.deg + A.width i x) := by
    unfold H
    rw [Twist.deg_std]
    omega
  let M (p : I → Γ) := B.curveLine x 0 G.L (i,p) - A.curveLine x 0 H.L (i,p)
  obtain ⟨D,-,hd⟩ := exists_superset_large (α := Γ) ∅ (fun j ↦ H.deg + A.width j x)
  have ex p : ∃ u ∈ code (M p), ∀ t ∈ D, u t ≠ 0 := by
    obtain ⟨_, -, dis, u, hu, hz⟩ := CodeFacts.code_boost
      ((B.curveLine_twist x 0 G.isTwist (i,p)).sub
        (A.curveLine_twist x 0 H.isTwist (i,p))) bound D
    exact ⟨u,hu, fun t ht e ↦ Finset.disjoint_left.mp dis ((hz t).mp e) ht⟩
  choose u hu nz using ex
  have hM w (hw : (w : GridBase I Λ).1 ∈ s) :
      B.curveLine x 0 G.L w - A.curveLine x 0 H.L w = M w.2 := by
    unfold M Atlas.curveLine
    rw [add_sub_add_comm, add_sub_add_comm G.L,
      ← AG.Line.pull_sub, ← AG.Line.pull_sub, h _ hw]
  have tr := g.through_zone A B x (H := H) (G := G) hy hz u
    (fun w hw ↦ by rw [hM w hw]; exact hu w.2)
    (g.sec_detects A x H hd) (fun t ht p ↦ nz p t ht)
  rw [rate_def]
  apply le_sub_iff_add_le.mpr
  refine le_trans ?_ ((hc.through H).trans tr)
  unfold H
  rw [Twist.deg_std]
  push_cast
  exact le_of_eq (by ring)

lemma lower_shift (hy : Y ≤ g.lane.cut s)
    (hz : ∀ v, (g.zone v).arr.map Y ≤ Y)
    (i : Λ) (h : ∀ j ∈ s, B.L j - A.L j = B.L i - A.L i)
    {c} (hc : g.Lower A x Y c) :
    g.Lower B x Y (c + len Y * ((B.width i x : ℝ) - A.width i x)) := by
  apply g.lower_amplify B x (2 * len Y)
  intro n _
  refine (g.lower_shift_error A B (n • x) hy hz i h
    ((g.lower_nsmul A x n Y c).mpr hc)).mono ?_
  rw [Atlas.width_nsmul, Atlas.width_nsmul]
  push_cast
  exact le_of_eq (by ring)

lemma delta_shift (hy : (g.delta A x).Reg Y) (hs : Y ≤ g.lane.cut s)
    (hz : ∀ v, (g.zone v).arr.map Y ≤ Y)
    (i : Λ) (h : ∀ j ∈ s, B.L j - A.L j = B.L i - A.L i) :
    (g.delta B x).Reg Y ∧
    (g.delta B x).deg Y =
      (g.delta A x).deg Y + len Y * ((B.width i x : ℝ) - A.width i x) := by
  have lb := g.lower_shift A B x hs hz i h (deg_lower hy)
  have hr := lb.reg hy.1
  refine ⟨hr,le_antisymm ?_ lb.le⟩
  have h' : ∀ j ∈ s, A.L j - B.L j = A.L i - B.L i := by
    intro j hj
    rw [← neg_sub, h j hj, neg_sub]
  linarith [(g.lower_shift B A x hs hz i h' (deg_lower hr)).le]

lemma rate_invariant {p : V.End} (hc : g.Commutes p) (hp : IsUnit p)
    (hy : Y ≤ V.full) (H : Twist) :
    g.rate A x H (p.arr.map Y) = g.rate A x H Y := by
  have hm := ((isUnit_iff_iso p).mp hp).mono
  have hs := g.sec_model A x H
  obtain ⟨f,hf⟩ := hs.exists_intertwines hc.B (fun _ ↦ hc.σ _)
  have hz : (S H).through ⊥ = ⊥ := hs.detects.via_bot
  have hi : f.arr.Iso := by
    refine Arr.Mono.iso_of_le ?_ (by simp)
    have h := hf.comap_through ⊥
    rw [hz, Arr.comap_bot, Arr.comap_bot, hm, hz] at h
    exact h
  rw [rate_def, rate_def, ← hi.epi.map_comap (U := (S H).through _) (by wt),
    hi.mono.len_map (by wt), hf.comap_through, hm.comap_map (by wt), hm.len_map (by wt)]

lemma delta_invariant {p : V.End} (hc : g.Commutes p) (hp : IsUnit p)
    (hy : (g.delta A x).Reg Y) :
    (g.delta A x).Reg (p.arr.map Y) ∧ (g.delta A x).deg (p.arr.map Y) = (g.delta A x).deg Y := by
  have eq c : g.Lower A x (p.arr.map Y) c ↔ g.Lower A x Y c := by
    simp only [lower_iff_rate, g.rate_invariant A x hc hp hy.1]
  have lb := (eq _).mpr (deg_lower hy)
  have hr := lb.reg (by wt)
  exact ⟨hr, le_antisymm ((eq _).mp (deg_lower hr)).le lb.le⟩

/-! At zero probe, or with zero line and shift-stability, the degree vanishes.
Use constant sections in the untwisted code and boost. -/

private lemma lower_constant (hy : Y ≤ V.full)
    (h : ∀ t, (ρ t).arr.map Y ≤ Y)
    (hL : ∀ w, A.curveLine x 0 0 w = 0) :
    g.Lower A x Y (- (2 * len Y)) := by
  have hs := g.sec_model A x 0
  obtain ⟨a,ha⟩ := hs.generate (fun _ ↦ 1) (fun _ ↦ by
    rw [Atlas.curveCode, Twist.L_zero, hL]
    exact code_one)
  have e t : (S 0).valAt (a.arr.map Y) t = (ρ t).arr.map Y := by
    rw [valAt, ← Arr.map_comp]
    congr 1
    have ht : (S 0).eval t ⊚ₜ a = ρ t := by
      rw [ha t, show (fun _ : GridBase I Λ ↦ (1 : Γ → KB) t) = 1 from rfl, map_one, mul_one]
    exact congrArg arr ht
  have l t : len ((S 0).valAt (a.arr.map Y) t) = len Y := by
    rw [e, (hs.iso t).mono.len_map (by wt)]
  apply lower_of_eventually
  filter_upwards [Twist.high_ge 2] with G hG
  obtain ⟨T,-,hT⟩ := (Set.infinite_univ (α := Γ)).exists_subset_card_eq (G.deg - 2).toNat
  have ht : (T.card : ℤ) = G.deg - 2 := by omega
  obtain ⟨Z,hZ,big,le⟩ := g.boost_harvest A x (H := 0) (G := G) (X := a.arr.map Y)
    T (by simp [ht]) (by wt)
  have sub : Z ≤ (S G).through Y :=
    (through_iff hZ).mpr (fun t ↦ (le t).trans ((e t).trans_le (h t)))
  simp only [l, Finset.sum_const, nsmul_eq_mul] at big
  rw [← Int.cast_natCast, ht] at big
  push_cast at big
  rw [rate_def]
  linarith [Cut.len_nonneg (a.arr.map Y),len_mono sub]

lemma delta_probe_zero (hy : Y ≤ V.full) :
    (g.delta A 0).Reg Y ∧ (g.delta A 0).deg Y = 0 := by
  have h : (g.delta A 0).Reg Y := by
    refine (g.lower_constant A 0 hy (fun t ↦ ?_) (fun w ↦ ?_)).reg hy
    · have : pathT (0 : I → Γ) 0 t = 0 := by funext; simp [pathT]
      rw [curveReturn, this, σ_zero, arr_one, Ob.map_id]
      exact inf_le_left
    · rw [Atlas.curveLine, path_zero, (A.isMat _).pull_tors, add_zero]
  refine ⟨h, ?_⟩
  have e := g.deg_nsmul A 0 2 h
  rw [smul_zero] at e
  push_cast at e
  linarith

lemma deg_zsmul (z : ℤ) (hy : (g.delta A x).Reg Y) :
    (g.delta A (z • x)).deg Y = (z : ℝ)^2 * (g.delta A x).deg Y := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp [(g.delta_probe_zero A hy.1).2]
  · exact g.deg_zsmul_ne A x hz hy

lemma delta_zero (hy : Y ≤ V.full) (hs : ∀ a, (g.σ a).arr.map Y ≤ Y) :
    (g.delta 0 x).Reg Y ∧ (g.delta 0 x).deg Y = 0 := by
  have h : g.Lower 0 x Y 0 := by
    apply g.lower_amplify 0 x (2 * len Y)
    intro n _
    rw [mul_zero, zero_sub]
    exact g.lower_constant 0 _ hy (fun _ ↦ hs _) (fun _ ↦ by simp [Atlas.curveLine])
  refine ⟨h.reg hy, le_antisymm ?_ h.le⟩
  simpa using g.deg_le_width 0 x (h.reg hy) (s := Set.univ) (by simpa) 0 (by simp)

lemma delta_projector {p : V.End} (hc : g.Commutes p) (hp : p * p = p) :
    (g.delta A x).Reg p.arr.im ∧ (g.delta A x).deg p.arr.im =
      ∑ i, len (p.arr.im ⊓ g.lane.cut {i}) * A.width i x := by
  have hs := ((g.lane.commutes_iff_intertwines p).mp (fun _ ↦ (hc.B _).symm)).stable_im
  apply of_eventually_rate_eq (by wt)
  filter_upwards [A.high_rich x] with H h
  rw [rate_def, sec, g.curve_through_im A x 0 H.isTwist h hc hp, ← hs.sum_len_inf,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
