module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Memory.StreamPhaseMemoryChart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Phase memory: chart geometry

Width, branch and stripe estimates. Also plain bounds vs. horizontal rates:
bridge between the structural horizontal packet class and pointwise plain
jet bounds, and `squareOK`, admitting these rates in interpolation.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField HarmonicTransfer.Frame
open scoped FastPack

namespace Packet

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {b : Tile X} {f : Packet b} {τ ζ : X → ℝ} {a : ℝ} {x : X}

theorem Horizontal.promote (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ)
    (hx : x ∈ b.dom)
    (h : ∀ y ∈ b.dom, ‖Frame.t y - Frame.t x‖ < (τ x)⁻¹ →
      ‖Frame.z y - Frame.z x‖ < (ζ x)⁻¹ → ‖ev y f‖ ≤ a) :
    Pays (.box (b.square τ ζ x) x) f a := by
  refine Pays.box hx (fun i => ?_)
  split
  · exact hf.jet ok hx h i
  · rename_i hi
    rw [hf.low i hi]
    change JetBound _ (fun _ => (0:𝓒)) _ _
    rw [← norm_zero (E := 𝓒)]
    exact .const _

theorem Horizontal.pays (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ)
    (hx : x ∈ b.dom) : Pays (.box (b.square τ ζ x) x) f ‖f‖ :=
  hf.promote ok hx fun _ _ _ _ => norm_ev_le ..

theorem Horizontal.of_pays (ok : b.SquareOK τ ζ) (hr : star f = f)
    (h : ∀ x ∈ b.dom, Pays (.box (b.square τ ζ x) x) f a) :
    Horizontal τ ζ f := by
  refine Horizontal.of_jet (a := a) ok hr ?_ ?_
  · intro i hi
    apply TrigonometricField.ext
    intro x hx
    have hh := ((h x hx).cjet (ok.zero_mem hx) i).norm
    simpa [hi] using hh
  · intro x hx i
    refine ((h x hx).cjet (ok.zero_mem hx) i).mono ?_
    split
    · exact le_rfl
    · exact (h x hx).nonneg

theorem horizontal_iff_pays (ok : b.SquareOK τ ζ) :
    Horizontal τ ζ f ↔ star f = f ∧
      ∃ a, ∀ x ∈ b.dom, Pays (.box (b.square τ ζ x) x) f a :=
  ⟨fun hf => ⟨hf.real, ‖f‖, fun _ => hf.pays ok⟩,
   fun ⟨hr, _, h⟩ => .of_pays ok hr h⟩

end Packet

namespace Memory

namespace Chart

variable [Scale] (c : Chart) {t t' : 𝓡} {x x' : TZ}

theorem B_pos : 0 < c.B := zero_lt_one.trans_le c.B_one

theorem base_pos : 0 < c.base :=
  (norm_pos_iff.mpr (cpowN_pos _).ne').trans_le c.base_big

theorem norm_le_S (t) : ‖t‖ ≤ c.S t := le_max_left ..
theorem base_le_S (t) : c.base ≤ c.S t := le_max_right ..
theorem emissionTimescale_le_S (t) : ‖emissionTimescale‖ ≤ c.S t := c.base_big.trans (c.base_le_S t)
theorem S_le_Z (x) : c.S x.1 ≤ c.Z x := le_max_left ..

theorem S_pos (t) : 0 < c.S t := c.base_pos.trans_le (c.base_le_S t)
theorem Z_pos (x) : 0 < c.Z x := (c.S_pos x.1).trans_le (c.S_le_Z x)

theorem τ_pos (t) : 0 < c.τ t := div_pos c.B_pos (c.S_pos t)
theorem ζ_pos (x) : 0 < c.ζ x := div_pos c.B_pos (c.Z_pos x)

theorem ζ_le_τ (x) : c.ζ x ≤ c.τ x.1 :=
  div_le_div_of_nonneg_left c.B_pos.le (c.S_pos _) (c.S_le_Z x)

theorem τ_le (t) : c.τ t ≤ ‖Bc‖ / ‖emissionTimescale‖ :=
  div_le_div₀ (norm_nonneg _) c.B_le (norm_pos_iff.mpr (cpowN_pos _).ne') (c.emissionTimescale_le_S t)

theorem τ_lt_one (t) : c.τ t < 1 := by
  apply (c.τ_le t).trans_lt
  rw [norm_cpowN, norm_cpowN, ← Real.exp_sub, Real.exp_lt_one_iff]
  norm_num [Ex.Bc, Ex.b, Ex.T]

theorem ζ_lt_one (x) : c.ζ x < 1 := (c.ζ_le_τ x).trans_lt (c.τ_lt_one _)

theorem inv_τ (t) : (c.τ t)⁻¹ = c.S t / c.B := inv_div ..
theorem inv_ζ (x) : (c.ζ x)⁻¹ = c.Z x / c.B := inv_div ..

private theorem S_bound (t t') : c.S t' ≤ max (c.S t) ‖t' - t‖ := by
  refine max_le ?_ ((c.base_le_S t).trans (le_max_left ..))
  exact um_stay ((c.norm_le_S t).trans (le_max_left ..)) (le_max_right ..)

omit [Scale] in
private theorem stable_aux {u v d : ℝ} (hu : u ≤ max v d) (hv : v ≤ max u d)
    (hd : d < u) : v = u := by
  rw [max_eq_left hd.le] at hv
  exact le_antisymm hv ((le_max_iff.mp hu).resolve_right hd.not_ge)

theorem S_stable (h : ‖t' - t‖ < c.S t) : c.S t' = c.S t :=
  stable_aux (norm_sub_rev t t' ▸ c.S_bound t' t) (c.S_bound t t') h

theorem bar_bound (z z') : ‖c.bar z'‖ ≤ max ‖c.bar z‖ ‖z'-z‖ := by
  simpa [bar] using (norm_cbar_add_le c.per z (z'-z)).trans
    (max_le_max le_rfl (norm_cbar_le _ _))

theorem Z_bound (hs : c.S x'.1 ≤ c.S x.1) :
    c.Z x' ≤ max (c.Z x) ‖x'.2 - x.2‖ := by
  unfold Z
  rw [max_assoc]
  refine max_le_max hs ?_
  cases c.mode with
  | none =>
    dsimp
    rw [max_min_distrib_right]
    exact min_le_min (le_max_left ..) (c.bar_bound ..)
  | some _ =>
    exact (min_le_min (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) le_rfl).trans
      (le_max_left ..)

theorem Z_stable (ht : ‖x'.1 - x.1‖ < c.S x.1) (hz : ‖x'.2 - x.2‖ < c.Z x) :
    c.Z x' = c.Z x := by
  have hs := c.S_stable ht
  exact stable_aux (norm_sub_rev x.2 x'.2 ▸ c.Z_bound hs.ge) (c.Z_bound hs.le) hz

theorem inv_τ_lt (t) : (c.τ t)⁻¹ < c.S t := by
  rw [inv_τ]
  exact div_lt_self (c.S_pos t) c.one_lt_B

theorem inv_ζ_lt (x) : (c.ζ x)⁻¹ < c.Z x := by
  rw [inv_ζ]
  exact div_lt_self (c.Z_pos x) c.one_lt_B

theorem τ_stable (ht : ‖t'-t‖ ≤ (c.τ t)⁻¹) : c.τ t' = c.τ t := by
  unfold τ
  rw [c.S_stable (ht.trans_lt (c.inv_τ_lt t))]

theorem ζ_stable (ht : ‖x'.1 - x.1‖ ≤ (c.τ x.1)⁻¹) (hz : ‖x'.2 - x.2‖ ≤ (c.ζ x)⁻¹) :
    c.ζ x' = c.ζ x := by
  unfold ζ
  rw [c.Z_stable (ht.trans_lt (c.inv_τ_lt _)) (hz.trans_lt (c.inv_ζ_lt _))]

/-! ## Horizontal rectangles and slab cap -/

theorem inv_B_le : c.B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ c.B_one

theorem inv_τ_le (t) : (c.τ t)⁻¹ ≤ c.S t := (c.inv_τ_lt t).le

theorem dir_zero (x) : 0 ∈ c.dir x := by simp [dir, (c.τ_pos _).le, (c.ζ_pos _).le]

theorem square (b : Tile TZ) (x) :
    b.square (fun y => c.τ y.1) c.ζ x = c.dir x := by
  rw [Tile.square_base]
  rfl

theorem cap_dir (w : Span) (x) : w.slab.cap ⊆ c.dir x := by
  intro v hv
  change ‖v.1‖ ≤ ‖K‖⁻¹ ∧ ‖v.2‖ ≤ ‖K‖⁻¹ at hv
  have cap_le_one : ‖K‖⁻¹ ≤ 1 := by tfast
  constructor
  · exact le_trans (hv.1.trans cap_le_one) ((one_le_inv₀ (c.τ_pos _)).mpr (c.τ_lt_one _).le)
  · exact le_trans (hv.2.trans cap_le_one) ((one_le_inv₀ (c.ζ_pos _)).mpr (c.ζ_lt_one _).le)

private theorem cap_shift (w : Span) (x : TZ) {v} (hv : v ∈ w.slab.cap)
    {a : 𝓡} (ha : ‖a‖ < 1) :
    ‖(x + a • v).1 - x.1‖ ≤ (c.τ x.1)⁻¹ ∧ ‖(x + a • v).2 - x.2‖ ≤ (c.ζ x)⁻¹ := by
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, Prod.smul_fst,
    Prod.smul_snd]
  obtain ⟨ht, hz⟩ := c.cap_dir w x hv
  exact ⟨um_smul_left ha.le ht, um_smul_left ha.le hz⟩

theorem squareOK (w : Span)
    (h : ∀ t ∈ w.tile.dom, c.S t ≤ ‖w.hi - w.lo‖) :
    w.slab.SquareOK (fun x => c.τ x.1) c.ζ where
  t := {
    pos := fun _ _ => c.τ_pos _
    stable := fun x _ _ hv _ ha => (c.τ_stable (c.cap_shift w x hv ha).1).le
    step := by
      intro x hx
      obtain ⟨s, hs, hstep⟩ := col_inward w.ordConnected w.lo_mem w.hi_mem
        (inv_pos.mpr (c.τ_pos x.1)) ((c.inv_τ_le _).trans (h _ hx.1)) hx.1
      refine ⟨s, hs, fun a ha => ⟨?_, (c.τ_stable ?_).le⟩⟩
      · simpa [w.slab_mem, et_base] using hstep a ha
      · simpa [et_base, hs] using mul_le_of_le_one_left (norm_nonneg s)
          (show ‖a‖ ≤ 1 by simpa using norm_mono ha.1 ha.2)
  }
  z := {
    pos := fun _ _ => c.ζ_pos _
    stable := fun x _ _ hv _ ha => (c.ζ_stable (c.cap_shift w x hv ha).1
      (c.cap_shift w x hv ha).2).le
    step := by
      intro x hx
      obtain ⟨s, hs⟩ := exists_norm_col_eq (inv_pos.mpr (c.ζ_pos x))
      refine ⟨s, hs, fun a ha => ⟨?_, (c.ζ_stable ?_ ?_).le⟩⟩
      · simpa [ez_base, w.slab_mem] using hx
      · simp [ez_base, (c.τ_pos _).le]
      · simpa [ez_base, hs] using mul_le_of_le_one_left (norm_nonneg s)
          (show ‖a‖ ≤ 1 by simpa using norm_mono ha.1 ha.2)
  }
  stable _ _ _ _ ht hz := ⟨c.τ_stable ht.le, c.ζ_stable ht.le hz.le⟩

theorem squareY (b : Tile TZ) (d : Tile 𝓡) (hy : d.cap = {v | ‖v‖ ≤ c.y}) (x) :
    (b.prod d).square (fun y => c.τ y.1.1) (fun y => c.ζ y.1) x = c.dirY x := by
  change (b.prod d).square ((fun y => c.τ y.1) ∘ Prod.fst) (c.ζ ∘ Prod.fst) x = _
  rw [Tile.square_prod, c.square, hy]
  rfl

/-- Horizontal rates are exactly a uniform plain bound on a suitable slab
(apart from reality). For the local version see `Packet.Horizontal.promote`. -/
theorem horizontal_iff {b : Tile TZ} (ok : b.SquareOK (fun x => c.τ x.1) c.ζ) (f : Packet b) :
    Packet.Horizontal (fun x => c.τ x.1) c.ζ f ↔
      star f = f ∧ ∃ a, ∀ x ∈ b.dom, Packet.Pays (c.box x) f a := by
  simp_rw [Packet.horizontal_iff_pays ok, c.square]

end Chart

/-! ## Width, branch, stripe, mode -/
section
open Analysis.AsymptoticField Filter Set Topology

variable [Scale] (c : Chart) (a : Atlas)

namespace Atlas

lemma one_le_norm_μ : 1 ≤ ‖a.μ‖ := by rcases a.slope with h | h <;> rw [h]; tfast

lemma norm_μ_pos : 0 < ‖a.μ‖ := zero_lt_one.trans_le a.one_le_norm_μ

lemma norm_μ_le : ‖a.μ‖ ≤ ‖P‖ := by rcases a.slope with h | h <;> rw [h]; tfast

/-- Affine speed; agrees with `v` near each stripe point. -/
@[expose] def lin (p : 𝓡) := a.μ * p + a.offset

lemma norm_lin {p : 𝓡} (hp : p ∈ qBand.dom) : ‖a.lin p‖ ≤ ‖a.μ‖ :=
  um_add (um_mul_right le_rfl (norm_of_mem_qBand hp).le) a.offset_le

lemma v_stripe {q : 𝓡} (hq : q ∈ a.stripe) : ‖a.v q‖ ≤ ‖a.μ‖ := by
  rw [(a.affine _ hq).self_of_nhds]
  exact a.norm_lin (a.stripe_dom hq)

end Atlas

namespace Chart

lemma y_pos : 0 < c.y := yBand.radius_pos.trans_le c.cap_y

lemma dirY_zero (x) : 0 ∈ c.dirY x :=
  ⟨c.dir_zero _, norm_zero.trans_le c.y_pos.le⟩

lemma dirQ_zero (x) : 0 ∈ c.dirQ x :=
  ⟨c.dirY_zero _, norm_zero.trans_le (inv_nonneg.mpr c.B_pos.le)⟩

lemma le_length : ‖a.μ‖ * c.base ≤ c.length a := by
  unfold length
  split
  · exact le_rfl
  · split
    · rename_i h; rw [h, one_mul]; exact le_max_left ..
    · exact le_rfl

lemma base_le_length : c.base ≤ c.length a :=
  (le_mul_of_one_le_left c.base_pos.le a.one_le_norm_μ).trans (c.le_length a)

lemma length_pos : 0 < c.length a := c.base_pos.trans_le (c.base_le_length a)

lemma length_le_width (x) : c.length a ≤ c.width a x := le_max_left ..

lemma le_width (x) : ‖a.μ‖ * ‖emissionTimescale‖ ≤ c.width a x :=
  (mul_le_mul_of_nonneg_left c.base_big a.norm_μ_pos.le).trans
    ((c.le_length a).trans (c.length_le_width a x))

lemma emissionTimescale_le_width (x) : ‖emissionTimescale‖ ≤ c.width a x :=
  c.base_big.trans ((c.base_le_length a).trans (c.length_le_width a x))

lemma width_pos (x) : 0 < c.width a x :=
  (c.length_pos a).trans_le (c.length_le_width a x)

@[simp] lemma branch_self (x) : c.branch a x x = c.b a x := by
  rw [branch, b, add_sub_cancel]

namespace Good
variable {c} {t : 𝓡}

lemma neg (h : c.Good t) (hm : c.mode = none) : t < 0 :=
  (h.2 hm).trans_lt (neg_neg_of_pos (mul_pos (by norm_num) (cpowN_pos _)))

lemma emissionTimescale_le (h : c.Good t) (hm : c.mode = none) : ‖emissionTimescale‖ ≤ ‖t‖ := by
  rw [← norm_neg t]
  exact norm_mono (cpowN_pos _).le
    ((le_mul_of_one_le_left (cpowN_pos _).le (by norm_num : (1:𝓡) ≤ 10000)).trans
      (le_neg.mp (h.2 hm)))

lemma S_eq (h : c.Good t) (hm : c.mode = none) : c.S t = ‖t‖ := by
  rw [S, c.base_eq hm, max_eq_left (h.emissionTimescale_le hm)]

lemma earlier (h : c.Good t) {s : 𝓡} (hst : s ≤ t) : c.S t ≤ c.S s := by
  refine max_le ?_ (c.base_le_S _)
  rcases lt_or_ge 0 t with ht | ht
  · exact (h.1 ht).trans (c.base_le_S s)
  · have h' := norm_mono (neg_nonneg.mpr ht) (neg_le_neg hst)
    rw [norm_neg, norm_neg] at h'
    exact h'.trans (c.norm_le_S s)

end Good

namespace Hot
variable {c a} {x : TZYQ}

lemma mode (h : c.Hot a x) : c.mode = none := h.1

lemma heat (h : c.Hot a x) : a.heat x.2 (c.b a x) := h.2

lemma stripe (h : c.Hot a x) : x.2 ∈ a.stripe := (a.heated h.2).1

lemma μ (h : c.Hot a x) : a.μ = 1 := (a.heated h.2).2.1

lemma abs_b (h : c.Hot a x) : |c.b a x| ≤ 100*emissionTimescale := (a.heated h.2).2.2

lemma dom (h : c.Hot a x) : x.2 ∈ qBand.dom := a.stripe_dom h.stripe

lemma norm_b (h : c.Hot a x) : ‖c.b a x‖ ≤ ‖emissionTimescale‖ := by
  have h' := norm_mono (abs_nonneg _) h.abs_b
  rwa [norm_abs_eq_norm, norm_mul, norm_ofNat_col, one_mul] at h'

lemma bar_A (h : c.Hot a x) : ‖c.bar (a.A x)‖ ≤ ‖emissionTimescale‖ := by
  simpa only [b, norm_div, norm_of_mem_qBand h.dom, div_one] using h.norm_b

lemma speed (h : c.Hot a x) : ‖a.v x.2‖ ≤ 1 := by
  simpa [h.μ] using a.v_stripe h.stripe

end Hot

@[simp] lemma key_x (x) : (c.key a x).x = x := rfl

lemma weight_low (x) (i : Label) (hi : Label.low i) : (c.key a x).weight.w i = 1 := by
  simp only [key]
  split
  · rename_i h; exact a.low _ _ i h.2 hi
  · simp only [LWeight.low, ite_eq_left hi]

lemma weight_hot {x} (h : c.Hot a x) :
    (c.key a x).weight = a.weight x.2 (c.b a x) := by simp [key, h]

lemma phase_hot {x} (h : c.Hot a x) :
    (c.key a x).phase = c.branch a x := by simp [key, h]

lemma weight_cool {x} (h : ¬ c.Hot a x) :
    (c.key a x).weight = LWeight.low := by simp [key, h]

lemma phase_cool {x} (h : ¬ c.Hot a x) :
    (c.key a x).phase = fun _ => 0 := by simp [key, h]

lemma dem_cool {x} (h : ¬ c.Hot a x) (i : Label) (f : TZYQ → 𝓒) :
    (c.key a x).dem i f = f := by
  funext y
  simp [Key.dem, c.phase_cool _ h]

/-! ## Towards cases when the memory constraint is redundant -/

lemma S_le_travel (c : Chart) (a : Atlas) (t : 𝓡) :
    c.S t ≤ ‖a.μ‖ * c.S t :=
  le_mul_of_one_le_left (c.S_pos _).le a.one_le_norm_μ

variable {x : TZYQ}

private lemma axial :
    ‖c.bar x.1.1.2‖ ≤ max ‖c.bar (a.A x)‖ (‖a.v x.2‖ * c.S x.1.1.1) := by
  refine (c.bar_bound ..).trans (max_le_max le_rfl ?_)
  rw [Atlas.A, sub_sub_cancel, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (c.norm_le_S _) (norm_nonneg _)

lemma afar (hq : x.2 ∈ qBand.dom)
    (hz : ‖P‖ * c.S x.1.1.1 < ‖c.bar x.1.1.2‖) :
    ‖c.bar x.1.1.2‖ ≤ ‖c.bar (a.A x)‖ :=
  (le_max_iff.mp (c.axial a)).resolve_right
    ((mul_le_mul_of_nonneg_right (a.speed _ hq) (c.S_pos _).le).trans_lt hz).not_ge

variable {c a}

lemma Hot.bar_z (h : c.Hot a x) : ‖c.bar x.1.1.2‖ ≤ c.S x.1.1.1 :=
  (c.axial a).trans (max_le (h.bar_A.trans (c.emissionTimescale_le_S _))
    (mul_le_of_le_one_left (c.S_pos _).le h.speed))

/-- Off the active region, axial probe rate covers memory probe rate. -/
lemma width_Z (hs : x.2 ∈ a.stripe) :
    c.Z x.1.1 ≤ max (‖a.μ‖ * c.S x.1.1.1) (c.width a x) := by
  refine max_le ((c.S_le_travel a _).trans (le_max_left ..)) ?_
  cases hm : c.mode with
  | none =>
    rw [max_comm]
    exact (min_le_right ..).trans ((c.axial a).trans (max_le_max (le_max_right ..)
      (mul_le_mul_of_nonneg_right (a.v_stripe hs) (c.S_pos _).le)))
  | some ℓ =>
    rcases a.slope with h | h
    · have hl : ℓ ≤ c.length a := by simp [length, hm, h]
      exact (min_le_right ..).trans (hl.trans ((c.length_le_width ..).trans (le_max_right ..)))
    · rw [h]
      exact (min_le_left ..).trans (le_max_left ..)

end Chart
end
end Memory
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
