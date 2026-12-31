module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Time
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Pulse scales

Elementary algebra and scales for a short packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

namespace BandSpec

section
variable [Zoom] (T : BandSpec)

theorem N_pos : 0 < T.N := mon_pos _
theorem b_pos : 0 < T.b := mon_pos _
theorem B_pos : 0 < T.B := mon_pos _

theorem N_ne : T.N ≠ 0 := T.N_pos.ne'
theorem b_ne : T.b ≠ 0 := T.b_pos.ne'
theorem B_ne : T.B ≠ 0 := T.B_pos.ne'

theorem N_exact : ExactPrice (-T.r) T.N := .mon _
theorem b_exact : ExactPrice T.j T.b := .mon _
theorem B_exact : ExactPrice (-T.β) T.B := .mon _

end

section
variable [Request] [Design] [Block] (T : BandSpec)

/-- Ratio of station to short scale. -/
def eps : K := massUnit * T.N

theorem eps_pos : 0 < T.eps := mul_pos (mon_pos _) T.N_pos

theorem eps_ne : T.eps ≠ 0 := T.eps_pos.ne'

theorem floor_eq : T.floor = 3 * T.eps := mul_assoc _ _ _
theorem floor_pos : 0 < T.floor := T.floor_eq ▸ mul_pos (by norm_num) T.eps_pos

theorem eps_exact : ExactPrice ((s 800 : ℝ) - T.r) T.eps :=
  (ExactPrice.mon _).mul T.N_exact

theorem shortY_eq (u) : T.shortY u = burner * T.eps / u :=
  congrArg (· / u) (mul_assoc _ _ _)

theorem shortY_pos {u} (hu : 0 < u) : 0 < T.shortY u :=
  T.shortY_eq u ▸ div_pos (mul_pos burner_pos T.eps_pos) hu

theorem gap_eq : T.gap = burner * T.eps / T.b := T.shortY_eq _

theorem gap_pos : 0 < T.gap := T.shortY_pos T.b_pos

theorem gap_ne : T.gap ≠ 0 := T.gap_pos.ne'

theorem gap_div (x) : T.gap / x = T.shortY (T.b * x) := div_div _ _ _

variable {T}
theorem OK.eps_cost (ht : T.OK) : (s 470 : ℝ) - 20 ≤ (s 800 : ℝ) - T.r := by
  have h := ht.top
  unfold pitchExp at h
  price [ht.narrow, ht.span, h]

theorem OK.eps_price (ht : T.OK) : Price (s 469) T.eps :=
  T.eps_exact.price.mono (by price [ht.eps_cost])

theorem OK.b_high (ht : T.OK) : High 0 T.b :=
  T.b_exact.high_iff.mpr (by price [ht.neck.1])

theorem OK.β_pos (ht : T.OK) : 0 < T.β := by price [ht.buffer.1]

theorem OK.gap_price (ht : T.OK) : Price (s 469) T.gap := by
  rw [gap_eq]
  unfold burner
  zprice [T.eps_exact, T.b_exact, ht.eps_cost, ht.neck.2]

theorem OK.gap_high (ht : T.OK) : High 0 T.gap :=
  ht.gap_price.high (by price [])

theorem OK.l_sub (ht : T.OK) : -20 ≤ T.l - T.r := by price [ht.narrow]
theorem OK.h_sub (ht : T.OK) : T.h - T.r ≤ 0 := sub_nonpos.mpr ht.freq

theorem OK.r_pos (ht : T.OK) : 0 < T.r := by price [ht.high]

end

section

variable [Zoom] {T : BandSpec} {A C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {f g : K → A}

namespace string

theorem zero : T.string (fun _ => (0 : A)) :=
  ⟨.zero, fun _ h => False.elim (h rfl)⟩

theorem off (hf : T.string f) {q} (hq : ¬Price (-T.β) q) : f q = 0 :=
  not_ne_iff.mp (fun h => hq (hf.support q h))

theorem of_off (hf : TimeBand T.lower (T.l - T.r) (T.h - T.r) f)
    (ho : ∀ q, ¬Price (-T.β) q → f q = 0) : T.string f :=
  ⟨hf, fun q => not_imp_comm.mp (ho q)⟩

theorem linear (hf : T.string f) (L : A →ₗ[K] C) :
    T.string (fun q => L (f q)) :=
  of_off (hf.band.linear L) (fun q hq => by rw [hf.off hq, map_zero])

theorem add (hf : T.string f) (hg : T.string g) : T.string (fun q => f q + g q) :=
  of_off (hf.band.add hg.band) fun q hq => by rw [hf.off hq, hg.off hq, add_zero]

theorem sub (hf : T.string f) (hg : T.string g) : T.string (fun q => f q - g q) :=
  of_off (hf.band.sub hg.band) fun q hq => by rw [hf.off hq, hg.off hq, sub_self]

theorem neg (hf : T.string f) : T.string (fun q => -f q) :=
  hf.linear (-LinearMap.id)

theorem const_smul (hf : T.string f) (a : K) : T.string (fun q => a • f q) :=
  hf.linear (a • LinearMap.id)

theorem sum {ι : Type*} {I : Finset ι} {f : ι → K → A} (hf : ∀ i ∈ I, T.string (f i)) :
    T.string (fun q => ∑ i ∈ I, f i q) :=
  of_off (.sum fun i hi => (hf i hi).band) fun _ hq =>
    Finset.sum_eq_zero fun i hi => (hf i hi).off hq

theorem shift (hf : T.string f) {x} (hx : Price (-T.β) x) :
    T.string (fun q => f (q + x)) :=
  ⟨hf.band.shift x, fun q h => by simpa using (hf.support _ h).sub hx⟩

theorem loosen {T' : BandSpec} (hf : T.string f) (h : T.Loosen T') :
    T'.string (fun q => f (mon (T'.r - T.r) * q)) :=
  ⟨(hf.band.rebase (T'.r - T.r)).mono (by price [h.width])
    (fun hl => ⟨(h.gap hl).1, by price [(h.gap hl).2]⟩),
   fun q hq => by zprice [hf.support _ hq, h.buffer]⟩

theorem mono {T' : BandSpec} (hf : T.string f) (h : T.Loosen T') (hr : T.r = T'.r) :
    T'.string f := by
  simpa [hr] using hf.loosen h

theorem coord_iff : T.string f ↔ ∀ i, T.string (fun q => Cart.coord (f q) i) := by
  constructor
  · exact fun h i => .of_off (TimeBand.coord_iff.mp h.band i) (fun q hq => by simp [h.off hq])
  · exact fun h => .of_off (TimeBand.coord_iff.mpr fun i => (h i).band)
      fun _ hq => Cart.coord.injective (by rw [map_zero]; exact funext fun i => (h i).off hq)

end string

end

end BandSpec

section Balls
variable [Zoom] {p q : ℝ} {x y : K}

theorem relBall_val (hp : 0 ≤ p) (hx : x ≠ 0) (h : y ∈ relBall p x) :
    valZ y = valZ x := by
  zprice [hp, hx, mem_relBall.mp h]

theorem self_shortBall : x ∈ shortBall p x := ⟨mem_kBall, self_relBall⟩

theorem shortBall_anti (h : p ≤ q) : shortBall q x ⊆ shortBall p x :=
  Set.inter_subset_inter_right _ (relBall_anti h)

theorem shortBall_eq_kBall (p) (hx : ExactPrice q x) :
    shortBall p x = kBall (max 0 (p + q)) x := by
  rw [shortBall, relBall_eq_kBall p hx]
  rcases le_total 0 (p + q) with h|h
  · rw [max_eq_right h, Set.inter_eq_self_of_subset_right (kBall_anti h)]
  · rw [max_eq_left h, Set.inter_eq_self_of_subset_left (kBall_anti h)]

theorem shortBall_eq (hp : 0 ≤ p) (hx : x ≠ 0) (h : y ∈ shortBall p x) :
    shortBall p y = shortBall p x := by
  rw [shortBall, shortBall, kBall_eq h.1, relBall_eq hp hx h.2]

theorem shortBall_eq_rel (hp : 0 ≤ p) (hx : x ≠ 0) (h : Price 0 x) :
    shortBall p x = relBall p x :=
  Set.inter_eq_self_of_subset_right (fun y hy => by
    rw [kBall_eq_disc]
    zprice [mem_relBall.mp hy, hp, hx, h])

end Balls

namespace BandSpec

variable [Request] [Design] [Block]
variable {p w : ℝ} {x y : K}

section Reach

variable (T : BandSpec)

theorem floor_exact : ExactPrice ((s 800 : ℝ) - T.r) T.floor := by
  rw [floor_eq]
  zprice [T.eps_exact]

theorem reach_center :
    x ∈ T.reach w .center ↔ HaloLE (w + ((s 800 : ℝ) - T.r)) T.floor x :=
  (HaloLE.lower_rel_iff T.floor_exact).symm

theorem reach_pos (hw : 0 ≤ w) (hx : x ∈ T.reach w .center) : 0 < x :=
  (T.reach_center.mp hx).pos T.floor_pos (T.floor_exact.low.mono (le_add_of_nonneg_left hw))

theorem reach_low (hw : 0 ≤ w) (hx : x ∈ T.reach w .center) :
    Low ((s 800 : ℝ) - T.r) x :=
  (T.reach_center.mp hx).low T.floor_pos T.floor_exact.low (le_add_of_nonneg_left hw)

theorem reach_rel (hw : 0 ≤ w) (hx : x ∈ T.reach w .center) :
    relBall w x ⊆ T.reach w .center :=
  fun _ hy => T.reach_center.mpr ((T.reach_center.mp hx).move hw
    (by simpa using T.floor_exact.price) (T.reach_pos hw hx).ne' hy)

theorem reach_wall : x ∈ T.reach w .wall ↔ HaloLE 0 0 x :=
  or_congr Iff.rfl (by rw [sub_zero])

theorem reach_wall_ball (hx : x ∈ T.reach w .wall) : kBall 0 x ⊆ T.reach w .wall :=
  fun _ hy => T.reach_wall.mpr ((T.reach_wall.mp hx).trans (.ball hy))

theorem shortY_rel (hp : 0 ≤ p) (hx : 0 < x) (hy : y ∈ relBall p x) :
    valZ (T.shortY y) = valZ (T.shortY x) := by
  unfold shortY
  zprice [relBall_val hp hx.ne' hy]

theorem shortY_high (hp : 0 ≤ p) (hx : 0 < x) (hy : y ∈ relBall p x)
    (h : High 0 (T.shortY x)) : High 0 (T.shortY y) := by
  zprice [T.shortY_rel hp hx hy, h]

theorem floor_lt (hx : 0 < x) (h : Price 0 (T.shortY x)) : T.floor < x := by
  rw [shortY_eq] at h
  unfold burner at h
  zprice +sign [T.eps_exact, T.floor_exact, h, hx]

theorem reach_of_far (hx : 0 < x) (h : High 0 (T.shortY x)) :
    x ∈ T.reach w .center :=
  Or.inl (T.floor_lt hx h.price).le

theorem reach_rel_far (hp : 0 ≤ p) (hx : 0 < x) (h : High 0 (T.shortY x)) :
    relBall p x ⊆ T.reach w .center :=
  fun _ hy => T.reach_of_far (pos_of_relBall hp hx hy) (T.shortY_high hp hx hy h)

theorem belt_far (hx : x ∈ Neck.belt T.gap) : High 0 (T.shortY (T.b * x)) :=
  T.gap_div x ▸ hx.2.2

theorem reach_belt (hx : x ∈ Neck.belt T.gap) : T.b * x ∈ T.reach w .center :=
  T.reach_of_far (mul_pos T.b_pos hx.1) (T.belt_far hx)

theorem shortY_shortY (x) : T.shortY (T.shortY x) = x := by
  rw [shortY_eq, shortY_eq, div_div_eq_mul_div, mul_div_cancel_left₀]
  exact (mul_pos burner_pos T.eps_pos).ne'

theorem gap_div_shortY (x) : T.gap / T.shortY x = x / T.b := by
  rw [gap_eq, div_right_comm, ← shortY_eq, shortY_shortY]

theorem gap_div_div (x) : T.gap / (x / T.b) = T.shortY x := by
  rw [gap_div, mul_div_cancel₀ _ T.b_ne]

end Reach

variable {T : BandSpec}

theorem OK.gap_ok (ht : T.OK) : Neck.Gap T.gap := ⟨T.gap_pos.le, ht.gap_high⟩

theorem OK.belt_high (ht : T.OK) (hx : x ∈ Neck.belt T.gap) :
    High 0 (T.b * x) := by
  simpa using ht.b_high.mul hx.2.1

theorem OK.far (ht : T.OK) (hx : Low (s 435) x) : High (s 468) (T.shortY x) := by
  rw [shortY_eq]
  unfold burner
  zprice [ht.eps_price, hx]

end BandSpec

namespace BandSpec.Loosen

variable {T T' T'' : BandSpec}

theorem refl (T : BandSpec) : T.Loosen T :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun h => ⟨h, le_rfl⟩⟩

theorem trans (h : T.Loosen T') (h' : T'.Loosen T'') : T.Loosen T'' := by
  refine ⟨h.freq.trans h'.freq, h.width.trans h'.width, h.neck.trans h'.neck,
    h.buffer.trans h'.buffer, fun hl => ?_⟩
  have a := h'.gap hl
  have b := h.gap a.1
  exact ⟨b.1, a.2.trans b.2⟩

theorem β_le (h : T.Loosen T') : T.β ≤ T'.β := by
  price [h.freq, h.buffer]

theorem pad {j β : ℝ} (hj : T.j ≤ j) (hβ : T.β ≤ β) :
    T.Loosen { T with j, β } :=
  ⟨le_rfl, le_rfl, hj, sub_le_sub_right hβ _, fun h => ⟨h, le_rfl⟩⟩

end BandSpec.Loosen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
