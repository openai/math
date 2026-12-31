module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Shape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Convolution

/-!
# Convolution and homogeneous profiles of shapes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape

variable {I J K : Band}

section

variable {S : Type} [AddCommGroup S] [Lattice S] [IsOrderedAddMonoid S]

theorem pos_add_le (s t : S) : (s + t)⁺ ≤ s⁺ + t⁺ :=
  sup_le (add_le_add (le_posPart _) (le_posPart _))
    (add_nonneg (posPart_nonneg _) (posPart_nonneg _))

variable [Module ℝ S]

theorem lip_neg {v : ℝ → S} (h : I.Lip v) : I.Lip (fun r => -v r) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ha.nonneg, fun r hr t ht => ?_⟩
  rw [← sub_le_iff_le_add, ← neg_add', neg_le_neg_iff, abs_sub_comm]
  exact ha.bound t ht r hr

variable [PosSMulMono ℝ S]

theorem lip_pos {v : ℝ → S} (h : I.Lip v) : I.Lip (fun r => (v r)⁺) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ha.nonneg, fun r hr t ht => ?_⟩
  exact sup_le ((ha.bound r hr t ht).trans (add_le_add (le_posPart _) le_rfl))
    (add_nonneg (posPart_nonneg _) (smul_nonneg (abs_nonneg _) ha.nonneg))

omit [IsOrderedAddMonoid S] in
theorem pos_smul {r : ℝ} (hr : 0 ≤ r) (s : S) : (r • s)⁺ = r • s⁺ := by
  apply le_antisymm
  · exact sup_le (smul_le_smul_of_nonneg_left (le_posPart _) hr) (smul_nonneg hr (posPart_nonneg _))
  rcases hr.eq_or_lt with rfl | h
  · simp
  have hs := smul_le_smul_of_nonneg_left (le_posPart (r • s)) (inv_nonneg.mpr hr)
  rw [inv_smul_smul₀ h.ne'] at hs
  have hs' : s⁺ ≤ r⁻¹ • (r • s)⁺ :=
    sup_le hs (smul_nonneg (inv_nonneg.mpr hr) (posPart_nonneg _))
  exact (smul_le_smul_of_nonneg_left hs' hr).trans (smul_inv_smul₀ h.ne' _).le

end

theorem lip_pair {U S : Type} [AddCommGroup U] [PartialOrder U] [Module ℝ U]
    [AddCommGroup S] [PartialOrder S] [Module ℝ S] {p : ℝ → U} {v : ℝ → S}
    (hp : I.Lip p) (hv : I.Lip v) : I.Lip (fun r => (p r, v r)) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hv
  exact ⟨(a, b), ⟨ha.nonneg, hb.nonneg⟩, fun _ hr _ hs =>
    ⟨ha.bound _ hr _ hs, hb.bound _ hr _ hs⟩⟩

theorem Live.test {S : Type} [AddCommGroup S] [Lattice S]
    {v : ℝ → S} {t : S} (h : Live I (v 0)) (hi : J ≤ I)
    (ht : ∀ r ∈ J.range, t ≤ (v r)⁺) : Live J t := by
  rcases J.lo_nonneg.eq_or_lt with e|e
  · rcases h with h|h
    · exact .inl (h.trans_le hi.1)
    · exact .inr ((ht 0 ⟨e.ge, J.hi_pos.le⟩).trans (posPart_of_nonpos h).le)
  · exact .inl e

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {B : Budget R U} {S : Type} {X : Shape B S}
variable [Module ℝ U] [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {C D F : ℝ → U} {u v w : ℝ → S} {x y : R} {a b c : U} {r s t : S}

namespace Regular

variable (h : X.Regular)
include h

theorem hasProducts (hi : Live I (u 0)) (hj : Live J (v 0)) :
    h.layer.HasProducts I J (fun r => (C r, -(u r)⁺)) (fun r => (D r, -(v r)⁺)) := by
  intro i j p q x y hiI hjJ hp hq hx hy
  change _ ∈ X.level _ _ (-(p.2 + q.2))
  rw [neg_add]
  exact h.mul (hi.test hiI fun r hr => neg_le.mp (hp r hr).2)
    (hj.test hjJ fun r hr => neg_le.mp (hq r hr).2) hx hy

/-- Convolution into a family. -/
theorem slice_mul_mem_family (hi : Live I (u 0)) (hj : Live J (v 0))
    (hc : I.Lip C) (hd : J.Lip D) (hu : I.Lip u) (hv : J.Lip v)
    (hp : ∀ r ∈ I.range, ∀ s ∈ J.range, r + s ∈ K.range → C r + D s ≤ F (r + s))
    (ht : ∀ r ∈ I.range, ∀ s ∈ J.range, r + s ∈ K.range → w (r + s) ≤ (u r)⁺ + (v s)⁺)
    (hx : x ∈ X.family I C u) (hy : y ∈ X.family J D v) :
    B.slice K (x * y) ∈ X.family K F w := by
  rw [h.to_layer] at hx hy ⊢
  refine h.layer_closed.slice_mul_mem (lip_pair hc (lip_neg (lip_pos hu)))
    (lip_pair hd (lip_neg (lip_pos hv))) ?_ (h.hasProducts hi hj) hx hy
  intro r hr s hs hrs
  refine ⟨hp r hr s hs hrs, ?_⟩
  change -(u r)⁺ + -(v s)⁺ ≤ -(w (r+s))⁺
  rw [← neg_add, neg_le_neg_iff]
  exact sup_le (ht r hr s hs hrs) (add_nonneg (posPart_nonneg _) (posPart_nonneg _))

theorem mul_mem_family (hi : Live I (u 0)) (hj : Live J (v 0))
    (hc : I.Lip C) (hd : J.Lip D) (hu : I.Lip u) (hv : J.Lip v)
    (hp : ∀ r ∈ I.range, ∀ s ∈ J.range, C r + D s ≤ F (r + s))
    (ht : ∀ r ∈ I.range, ∀ s ∈ J.range, w (r + s) ≤ (u r)⁺ + (v s)⁺)
    (hx : x ∈ X.family I C u) (hy : y ∈ X.family J D v) :
    x * y ∈ X.family (I + J) F w := by
  rw [← B.mem_part.mp (B.mul_mem_part hx.1 hy.1)]
  exact h.slice_mul_mem_family hi hj hc hd hu hv (fun r hr s hs _ => hp r hr s hs)
    (fun r hr s hs _ => ht r hr s hs) hx hy

theorem mul_mem_strip (hi : Live I s) (hj : Live J t)
    (hx : x ∈ X.strip I a b r s) (hy : y ∈ X.strip J a c r t) :
    x * y ∈ X.strip (I + J) a (b + c) r (s + t) := by
  refine h.mul_mem_family ?_ ?_ (I.lip_affine ..) (J.lip_affine ..)
    (I.lip_affine ..) (J.lip_affine ..) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_) hx hy
  · simpa only [zero_smul, zero_add] using hi
  · simpa only [zero_smul, zero_add] using hj
  · rw [add_smul, add_add_add_comm]
  · rw [add_smul, add_add_add_comm]
    exact add_le_add (le_posPart _) (le_posPart _)

theorem mul_mem_cone (hx : x ∈ X.cone I a s) (hy : y ∈ X.cone J a s) :
    x * y ∈ X.cone (I + J) a s := by
  rw [← strip_zero] at hx hy
  simpa only [add_zero, strip_zero] using h.mul_mem_strip (.inr le_rfl) (.inr le_rfl) hx hy

theorem static_mul_mem (hx : B.Static x) (hx' : x ∈ B.box a)
    (ht : Live I t) (hy : y ∈ X.level I b t) : x * y ∈ X.level I (a + b) t := by
  rw [← B.mem_part.mp (hx.mul_mem_part (h.le_part _ _ _ hy))]
  have hx0 : x ∈ X.level .unit a 0 := (h.zero ..).ge
    ⟨(B.mem_part_upto 1 one_pos).mpr (hx.below one_pos), hx'⟩
  simpa only [zero_add] using h.slice_mem I (h.mul (.inr le_rfl) ht hx0 hy)

theorem static_mul_mem_family (hx : B.Static x) (hx' : x ∈ B.box a)
    (ht : Live I (v 0)) (hy : y ∈ X.family I C v) :
    x * y ∈ X.family I (fun r => a + C r) v := by
  refine ⟨hx.mul_mem_part hy.1, fun J hJ p t hp ht' => ?_⟩
  have := h.static_mul_mem hx hx' (ht.test hJ ht') (hy.2 J hJ (p-a) t
    (fun r hr => by rw [le_sub_iff_add_le, add_comm]; exact hp r hr) ht')
  rwa [add_sub_cancel, ← hx.slice_mul] at this

theorem below_mem_family (hx : ∀ e : ℝ, 0 < e → B.Below e x)
    (hx' : x ∈ B.box (C 0)) (hv : v 0 ≤ 0) (e : ℝ) (he : 0 < e) :
    x ∈ X.family (.upto e he) C v := by
  refine ⟨(B.mem_part_upto _ he).mpr (hx e he), fun J _ p t hp ht => ?_⟩
  rcases J.lo_nonneg.eq_or_lt with h0|h0
  · have hz : 0 ∈ J.range := ⟨h0.ge, J.hi_pos.le⟩
    exact (h.nonpos ((ht 0 hz).trans (posPart_of_nonpos hv).le) J p).ge
      (B.slice_mem_wire J (B.box_mono (hp 0 hz) hx'))
  · rw [B.slice_zero_of_below (hx _ h0)]
    exact AddSubgroup.zero_mem _

theorem cone_nonpos (ht : t ≤ 0) (I : Band) (a : U) :
    X.cone I a t = B.family I (fun r => r • a) :=
  h.family_nonpos (fun _ hr =>
    smul_nonpos_of_nonneg_of_nonpos (I.lo_nonneg.trans hr.1) ht) _

theorem cone_mono (hi : I ≤ J) (ha : a ≤ b) (ht : t ≤ s) :
    X.cone I a s ≤ X.cone J b t :=
  h.family_mono hi
    (fun _ hr => smul_le_smul_of_nonneg_left ha (I.lo_nonneg.trans hr.1))
    (fun _ hr => smul_le_smul_of_nonneg_left ht (I.lo_nonneg.trans hr.1))

theorem cone_pos (I : Band) (a : U) (s : S) : X.cone I a s⁺ = X.cone I a s := by
  refine le_antisymm (h.cone_mono le_rfl le_rfl (le_posPart _)) ?_
  exact h.family_mono' le_rfl (fun _ _ => le_rfl)
    (fun _ hr => (pos_smul (I.lo_nonneg.trans hr.1) _).ge)

/-- For conical depths one may always test at the lower endpoint. -/
theorem ray_test : x ∈ X.family I C (fun r => r • s) ↔
    x ∈ B.part I ∧ ∀ J ≤ I, ∀ p, (∀ r ∈ J.range, C r ≤ p) →
      B.slice J x ∈ X.level J p (J.lo • s) := by
  refine ⟨fun hx => ⟨hx.1, fun J hJ p hp => hx.2 J hJ p _ hp (fun r hr => ?_)⟩, ?_⟩
  · rw [pos_smul (J.lo_nonneg.trans hr.1)]
    exact (smul_le_smul_of_nonneg_left (le_posPart _) J.lo_nonneg).trans
      (smul_le_smul_of_nonneg_right hr.1 (posPart_nonneg _))
  · intro hx
    exact ⟨hx.1, fun J hJ p _ hp ht =>
      h.mono' le_rfl le_rfl (ht J.lo J.lo_mem) (hx.2 J hJ p hp)⟩

theorem const_test : x ∈ X.family I C (fun _ => s) ↔
    x ∈ B.part I ∧ ∀ J ≤ I, ∀ p, (∀ r ∈ J.range, C r ≤ p) →
      B.slice J x ∈ X.level J p s :=
  ⟨fun hx => ⟨hx.1, fun J hJ p hp => hx.2 J hJ p _ hp (fun _ _ => le_posPart _)⟩,
   fun hx => ⟨hx.1, fun J hJ p _ hp ht =>
      h.mono' le_rfl le_rfl (ht J.lo J.lo_mem) (hx.2 J hJ p hp)⟩⟩

theorem cone_closed {d : U} {e : S} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : ∀ ε : ℝ, 0 < ε → x ∈ X.cone I (a + ε • d) (s - ε • e)) :
    x ∈ X.cone I a s := by
  refine h.family_closed (smul_nonneg I.hi_pos.le hd) (smul_nonneg I.hi_pos.le he)
    (fun ε hε => h.family_mono le_rfl (fun r hr => ?_) (fun r hr => ?_) (hx ε hε))
  · rw [smul_add, smul_comm ε]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right hr.2 (smul_nonneg hε.le hd))
  · rw [smul_sub, smul_comm ε]
    exact sub_le_sub le_rfl (smul_le_smul_of_nonneg_right hr.2 (smul_nonneg hε.le he))

end Regular
end OAI.NumberTheory.Langlands.BlochKato.TP.Shape
