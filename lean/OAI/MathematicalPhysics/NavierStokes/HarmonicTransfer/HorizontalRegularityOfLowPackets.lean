module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction

/-!
# Horizontal regularity of low packets

A structural condition used before the final firing (II.A13, A14).
Combines directional symbol rates with label support and reality.
Amplitudes need not be included: suitable rate profiles `SquareOK` admit
joint interpolation on the natural horizontal rectangles.

Main estimate: `Packet.Horizontal.jet` turns a value bound near a given
horizontal location into a joint jet bound in the two rate scales and
the cap scales in the remaining variables.

The proof mechanism `TrigonometricField.SafeDir` records that taking another derivative
in a given direction preserves bounds on a region, even when starting with
an already differentiated field. These directions are closed under sums by
ultrametricity. This gives us rectangular interpolation in great generality
(even for oblique directions).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField HarmonicTransfer.Frame Set
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {ρ τ ζ : X → ℝ} {x v w : X} {a : ℝ} {s : 𝓡}

/-! ## Interpolating in multiple directions -/

namespace TrigonometricField

variable {f : TrigonometricField b}

/-- A direction in which differentiation is harmless on this region. -/
def SafeDir (S : Set X) (f : TrigonometricField b) (v : X) : Prop :=
  ∀ vs a, (∀ x ∈ S, ‖pds vs f x‖ ≤ a) → ∀ x ∈ S, ‖pd v (pds vs f) x‖ ≤ a

namespace SafeDir

variable {S : Set X}

theorem jet {P : Set X} (h : ∀ v ∈ P, SafeDir S f v) (hf : ∀ x ∈ S, ‖f x‖ ≤ a)
    (hx : x ∈ b.dom) (hs : x ∈ S) :
    JetBound P f x a := by
  refine ⟨(f.jet hx).reg, fun vs hv => ?_⟩
  rw [← pds_apply _ _ hx]
  suffices hvs : ∀ y ∈ S, ‖pds vs f y‖ ≤ a from hvs _ hs
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    simp only [List.forall_mem_cons] at hv
    exact h v hv.1 vs a (ih hv.2)

theorem add (hv : SafeDir S f v) (hw : SafeDir S f w) :
    SafeDir S f (v + w) := by
  intro vs a h x hx
  rw [pd_add_dir, add_apply]
  exact um_add (hv vs a h x hx) (hw vs a h x hx)

theorem rate (ok : b.RateOK v ρ) (hf : Rate v ρ f)
    (hs : S ⊆ b.dom) (hv : ∀ x ∈ S, ‖s‖ ≤ (ρ x)⁻¹)
    (step : ∀ x ∈ S, ∀ t : 𝓡, ‖t‖ < (ρ x)⁻¹ → x + t • v ∈ b.dom → x + t • v ∈ S) :
    SafeDir S f (s • v) := by
  intro vs a h x hx
  have hv' : ‖s‖ * ρ x ≤ 1 := (le_div_iff₀ (ok.pos _ (hs hx))).mp (by simpa using hv x hx)
  have hg := (hf.pds ok vs).promote ok (hs hx)
    (fun t ht hd => h _ (step x hx t ht hd))
  have hg' := (hg.smul_dir s).pd.val
  exact hg'.trans (mul_le_of_le_one_right hg.nonneg hv')

theorem cap (hs : S ⊆ b.dom) (hv : v ∈ b.cap)
    (step : ∀ x ∈ S, ∀ t : 𝓡, ‖t‖ < 1 → x + t • v ∈ b.dom → x + t • v ∈ S) :
    SafeDir S f v := by
  rw [← one_smul 𝓡 v]
  exact rate (.of_cap hv) (.of_cap hv f) hs (by simp) (by simpa)

end SafeDir
end TrigonometricField

variable [Frame X]

/-! ## Bernstein estimate in the axial direction -/

namespace TrigonometricField

variable {M : ℝ} {f : TrigonometricField b} [FrameCap b]

theorem dz_point (hx : x ∈ b.dom)
    (h : ∀ z' : 𝓡, ‖z' - z x‖ < ‖K‖⁻¹ → setZ x z' ∈ b.dom → ‖f (setZ x z')‖ ≤ M) :
    ‖dz f x‖ ≤ ‖K‖ * M := by
  refine pd_point hx (cpowN_pos _).ne' (FrameCap.ez_cap (norm_inv K).le) ?_
  intro s hs
  simpa only [setZ, add_sub_cancel_left] using h (z x + s) (by simpa only [add_sub_cancel_left])

end TrigonometricField

/-! ## Rectangular interpolation -/

namespace Tile

/-- Directions fitting the two rates and the cap in the remaining variables. -/
def square (b : Tile X) (τ ζ : X → ℝ) (x : X) : Set X :=
  {v | ‖t v‖ ≤ (τ x)⁻¹ ∧ ‖z v‖ ≤ (ζ x)⁻¹ ∧ setZ (setT v 0) 0 ∈ b.cap}

structure SquareOK (b : Tile X) (τ ζ : X → ℝ) : Prop where
  t : b.RateOK et τ
  z : b.RateOK ez ζ
  stable : ∀ x ∈ b.dom, ∀ y ∈ b.dom,
    ‖Frame.t y - Frame.t x‖ < (τ x)⁻¹ → ‖Frame.z y - Frame.z x‖ < (ζ x)⁻¹ →
    τ y = τ x ∧ ζ y = ζ x

section

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem SquareOK.prod (ok : b.SquareOK τ ζ) (c : Tile Y) :
    (b.prod c).SquareOK (τ ∘ Prod.fst) (ζ ∘ Prod.fst) where
  t := ok.t.left
  z := ok.z.left
  stable _ hx _ hy := ok.stable _ hx.1 _ hy.1

theorem square_prod (b : Tile X) (c : Tile Y) (τ ζ : X → ℝ) (p : X × Y) :
    (b.prod c).square (τ ∘ Prod.fst) (ζ ∘ Prod.fst) p =
      b.square τ ζ p.1 ×ˢ c.cap := by
  ext v
  simp [square, t_prod, z_prod, setT_prod, setZ_prod, and_assoc]

end

theorem square_base (b : Tile (𝓡 × 𝓡)) (τ ζ : 𝓡 × 𝓡 → ℝ) (p : 𝓡 × 𝓡) :
    b.square τ ζ p = {v | ‖v.1‖ ≤ (τ p)⁻¹ ∧ ‖v.2‖ ≤ (ζ p)⁻¹} := by
  ext v
  have h : (0, 0) ∈ b.cap := b.zero_mem_cap
  simp [square, t_base, z_base, setT_base, setZ_base, h]

theorem SquareOK.et_mem (ok : b.SquareOK τ ζ) (hx : x ∈ b.dom) (hs : ‖s‖ ≤ (τ x)⁻¹) :
    s • et ∈ b.square τ ζ x := by
  simp [square, setT, setZ, hs, (ok.z.pos _ hx).le, b.zero_mem_cap]

theorem SquareOK.ez_mem (ok : b.SquareOK τ ζ) (hx : x ∈ b.dom) (hs : ‖s‖ ≤ (ζ x)⁻¹) :
    s • ez ∈ b.square τ ζ x := by
  simp [square, setT, setZ, hs, (ok.t.pos _ hx).le, b.zero_mem_cap]

theorem SquareOK.zero_mem (ok : b.SquareOK τ ζ) (hx : x ∈ b.dom) : 0 ∈ b.square τ ζ x := by
  simpa using ok.et_mem (s := 0) hx (by simp [(ok.t.pos _ hx).le])

/-- Region on which to interpolate the horizontal rates. -/
def patch (b : Tile X) (τ ζ : X → ℝ) (x : X) : Set X :=
  {y | y ∈ b.dom ∧ ‖t y - t x‖ < (τ x)⁻¹ ∧ ‖z y - z x‖ < (ζ x)⁻¹}

theorem SquareOK.patch_mem (ok : b.SquareOK τ ζ) (hx : x ∈ b.dom) :
    x ∈ b.patch τ ζ x := by
  simp [patch, hx, ok.t.pos x hx, ok.z.pos x hx]

end Tile

namespace TrigonometricField

variable {f : TrigonometricField b}

theorem SafeDir.square (ok : b.SquareOK τ ζ) (hx : x ∈ b.dom)
    (ht : Rate et τ f) (hz : Rate ez ζ f) (hv : v ∈ b.square τ ζ x) :
    SafeDir (b.patch τ ζ x) f v := by
  let S := b.patch τ ζ x
  have sub : S ⊆ b.dom := fun _ h => h.1
  have stable (y) (hy : y ∈ S) := ok.stable x hx y hy.1 hy.2.1 hy.2.2
  have tv : SafeDir S f (t v • et) := by
    refine rate ok.t ht sub (fun y hy => (stable y hy).1.symm ▸ hv.1) ?_
    intro y hy d hd h
    rw [(stable y hy).1] at hd
    refine ⟨h, ?_, by simpa using hy.2.2⟩
    rw [map_add, map_smul, t_et, smul_eq_mul, mul_one, add_sub_right_comm]
    exact um_add_lt hy.2.1 hd
  have zv : SafeDir S f (z v • ez) := by
    refine rate ok.z hz sub (fun y hy => (stable y hy).2.symm ▸ hv.2.1) ?_
    intro y hy d hd h
    rw [(stable y hy).2] at hd
    refine ⟨h, by simpa using hy.2.1, ?_⟩
    rw [map_add, map_smul, z_ez, smul_eq_mul, mul_one, add_sub_right_comm]
    exact um_add_lt hy.2.2 hd
  have cv : SafeDir S f (setZ (setT v 0) 0) :=
    cap sub hv.2.2 (fun y hy d _ h => ⟨h, by simpa using hy.2.1, by simpa using hy.2.2⟩)
  simpa [setZ, setT] using (cv.add zv).add tv

theorem promote_square (ok : b.SquareOK τ ζ) (ht : Rate et τ f) (hz : Rate ez ζ f)
    (hx : x ∈ b.dom)
    (h : ∀ y ∈ b.dom, ‖t y - t x‖ < (τ x)⁻¹ → ‖z y - z x‖ < (ζ x)⁻¹ → ‖f y‖ ≤ a) :
    JetBound (b.square τ ζ x) f x a :=
  SafeDir.jet (fun _ => SafeDir.square ok hx ht hz)
    (fun y hy => h y hy.1 hy.2.1 hy.2.2) hx (ok.patch_mem hx)

end TrigonometricField

/-! ## Horizontal packets -/

/-- Reality, low support, and directional rates in time and axial position. -/
structure Packet.Horizontal (τ ζ : X → ℝ) {b : Tile X} (f : Packet b) : Prop where
  real : star f = f
  low : ∀ i, ¬Label.low i → f i = 0
  t : ∀ i, TrigonometricField.Rate et τ (f i)
  z : ∀ i, TrigonometricField.Rate ez ζ (f i)

namespace Packet

variable {f g : Packet b}

theorem horizontal_iff : Horizontal τ ζ f ↔
    star f = f ∧ (∀ i, ¬Label.low i → f i = 0) ∧
      (∀ i, TrigonometricField.Rate et τ (f i)) ∧ (∀ i, TrigonometricField.Rate ez ζ (f i)) :=
  ⟨fun h => ⟨h.real, h.low, h.t, h.z⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem isClosed_horizontal (ok : b.SquareOK τ ζ) :
    IsClosed {f : Packet b | Horizontal τ ζ f} := by
  simp_rw [horizontal_iff, ofPred_and]
  refine (isClosed_eq continuous_star continuous_id).inter (.inter ?_ (.inter ?_ ?_))
  · apply Pack.isClosed_coeff (fun i c => ¬Label.low i → c = 0)
    intro i
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_singleton
  · exact Pack.isClosed_coeff (fun _ => TrigonometricField.Rate et τ)
      (fun _ => TrigonometricField.isClosed_rate ok.t)
  · exact Pack.isClosed_coeff (fun _ => TrigonometricField.Rate ez ζ)
      (fun _ => TrigonometricField.isClosed_rate ok.z)

namespace Horizontal

theorem jet (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ) (hx : x ∈ b.dom)
    (h : ∀ y ∈ b.dom, ‖Frame.t y - Frame.t x‖ < (τ x)⁻¹ →
      ‖Frame.z y - Frame.z x‖ < (ζ x)⁻¹ → ‖ev y f‖ ≤ a)
    (i : Label) : JetBound (b.square τ ζ x) (f i) x a :=
  TrigonometricField.promote_square ok (hf.t i) (hf.z i) hx fun y hy ht hz =>
    ((ev y f).norm_apply_le i).trans (h y hy ht hz)

theorem of_jet (ok : b.SquareOK τ ζ)
    (hr : star f = f) (hl : ∀ i, ¬Label.low i → f i = 0)
    (h : ∀ x ∈ b.dom, ∀ i, JetBound (b.square τ ζ x) (f i) x a) :
    Horizontal τ ζ f where
  real := hr
  low := hl
  t i := ⟨a, fun x hx => TrigonometricField.rateAt_of_jet hx (ok.t.pos x hx)
    (h x hx i) (fun _ => ok.et_mem hx)⟩
  z i := ⟨a, fun x hx => TrigonometricField.rateAt_of_jet hx (ok.z.pos x hx)
    (h x hx i) (fun _ => ok.ez_mem hx)⟩

theorem mono (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ) {τ' ζ'}
    (ht : ∀ x ∈ b.dom, τ x ≤ τ' x) (hz : ∀ x ∈ b.dom, ζ x ≤ ζ' x) :
    Horizontal τ' ζ' f :=
  ⟨hf.real, hf.low,
    fun i => (hf.t i).mono (fun _ hx => (ok.t.pos _ hx).le) ht,
    fun i => (hf.z i).mono (fun _ hx => (ok.z.pos _ hx).le) hz⟩

/-! ## Operations -/

theorem zero : Horizontal τ ζ (0 : Packet b) :=
  ⟨by simp, fun _ _ => rfl, fun _ => .zero, fun _ => .zero⟩

theorem add (hf : Horizontal τ ζ f) (hg : Horizontal τ ζ g) : Horizontal τ ζ (f + g) :=
  ⟨by rw [star_add, hf.real, hg.real],
    fun i hi => by rw [Pack.add_apply, hf.low i hi, hg.low i hi, zero_add],
    fun i => (hf.t i).add (hg.t i), fun i => (hf.z i).add (hg.z i)⟩

theorem pd (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ) (v : X) :
    Horizontal τ ζ (pd v f) :=
  ⟨by rw [← pd_star, hf.real],
    fun i hi => by rw [pd_apply, hf.low i hi, map_zero],
    fun i => (hf.t i).pd ok.t v, fun i => (hf.z i).pd ok.z v⟩

theorem dt (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ) :
    Horizontal τ ζ (dt f) := hf.pd ok _

theorem dz (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ) :
    Horizontal τ ζ (dz f) := hf.pd ok _

theorem coeff (hf : Horizontal τ ζ f) (hr : star g = g)
    (h : ∀ i, ∃ c : 𝓒, g i = c • f i) : Horizontal τ ζ g where
  real := hr
  low i hi := by obtain ⟨_, hc⟩ := h i; rw [hc, hf.low i hi, smul_zero]
  t i := by obtain ⟨_, hc⟩ := h i; rw [hc]; exact (hf.t i).smul _
  z i := by obtain ⟨_, hc⟩ := h i; rw [hc]; exact (hf.z i).smul _

theorem da (hf : Horizontal τ ζ f) : Horizontal τ ζ (da f) :=
  hf.coeff (by rw [← da_star, hf.real]) (fun _ => ⟨_, rfl⟩)

theorem smul (hf : Horizontal τ ζ f) (c : 𝓡) : Horizontal τ ζ (c • f) :=
  hf.coeff (by rw [star_smul, hf.real, star_trivial])
    fun i => ⟨_, (algebraMap_smul 𝓒 c (f i)).symm⟩

theorem neg (hf : Horizontal τ ζ f) : Horizontal τ ζ (-f) := by simpa using hf.smul (-1)

theorem sub (hf : Horizontal τ ζ f) (hg : Horizontal τ ζ g) : Horizontal τ ζ (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem part (hf : Horizontal τ ζ f) {p : Label → Prop}
    (hp : ∀ i, p (-i) ↔ p i) : Horizontal τ ζ (f.part p) :=
  hf.coeff (by rw [star_part _ hp, hf.real]) (part_coeff _ _)

theorem mean (hf : Horizontal τ ζ f) : Horizontal τ ζ (mean f) :=
  hf.part (p := fun i => Label.m i = 0) (by simp)

theorem pane (hf : Horizontal τ ζ f) : Horizontal τ ζ (pane f) :=
  hf.part (p := fun i => Label.m i ≠ 0) (by simp)

theorem single_zero {u : TrigonometricField b}
    (ht : TrigonometricField.Rate et τ u) (hz : TrigonometricField.Rate ez ζ u)
    (hr : star u = u) : Horizontal τ ζ (Pack.single 0 u) where
  real := by rw [Pack.star_single, neg_zero, hr]
  low i hi := Pack.single_of_ne (fun h : i = 0 => hi (h.symm ▸ Label.low_zero)) _
  t := Pack.single_coeff (fun _ => TrigonometricField.Rate et τ) (fun _ => .zero) ht
  z := Pack.single_coeff (fun _ => TrigonometricField.Rate ez ζ) (fun _ => .zero) hz

theorem sum {ι : Type*} {f : ι → Packet b} {s : Finset ι}
    (hf : ∀ i ∈ s, Horizontal τ ζ (f i)) : Horizontal τ ζ (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

theorem one (ok : b.SquareOK τ ζ) : Horizontal τ ζ (1 : Packet b) :=
  single_zero (.one fun _ hx => (ok.t.pos _ hx).le) (.one fun _ hx => (ok.z.pos _ hx).le)
    (star_one _)

theorem tsum (ok : b.SquareOK τ ζ) {ι : Type*} {f : ι → Packet b}
    (hf : ∀ i, Horizontal τ ζ (f i)) : Horizontal τ ζ (∑' i, f i) :=
  tsum_induction zero (fun _ _ => add) (isClosed_horizontal ok) hf

omit [Frame X] in
private theorem mul_rate (ok : b.RateOK v ρ)
    (hf : ∀ i, TrigonometricField.Rate v ρ (f i)) (hg : ∀ i, TrigonometricField.Rate v ρ (g i)) (i) :
    TrigonometricField.Rate v ρ ((f * g) i) :=
  Pack.mul_apply_mem .zero (fun _ _ => TrigonometricField.Rate.add)
    (TrigonometricField.isClosed_rate ok)
    (fun j k _ => (hf j).mul (hg k))

theorem mul (hf : Horizontal τ ζ f) (hg : Horizontal τ ζ g) (ok : b.SquareOK τ ζ) :
    Horizontal τ ζ (f * g) where
  real := by rw [star_mul', hf.real, hg.real]
  low i hi := by
    apply Pack.mul_apply_eq_zero
    rintro j k rfl
    by_cases h : Label.low j
    · rw [hg.low _ (fun hk => hi (h.add hk)), mul_zero]
    · rw [hf.low _ h, zero_mul]
  t := mul_rate ok.t hf.t hg.t
  z := mul_rate ok.z hf.z hg.z

theorem pow (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ) (n : ℕ) :
    Horizontal τ ζ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one ok
  | succ _ ih => rw [pow_succ]; exact ih.mul hf ok

theorem red_eq (hf : Horizontal τ ζ f) :
    red f = Packet.dz (Packet.mean f) + Packet.pane f := by
  rw [Packet.red_eq, add_left_inj]
  refine Pack.ext fun i => ?_
  change (Label.cr i)⁻¹ • TrigonometricField.dz
    (Packet.mean f i) = TrigonometricField.dz (Packet.mean f i)
  by_cases hi : Label.low i
  · rw [hi.cr_eq, inv_one, one_smul]
  · rw [hf.mean.low i hi, map_zero, smul_zero]

theorem gz_eq (hf : Horizontal τ ζ f) :
    gz f = Packet.mean f + Packet.dz (Packet.pane f) := by
  rw [Packet.gz_eq, add_left_inj]
  refine Pack.ext fun i => ?_
  change Label.cr i • (Packet.mean f i) = Packet.mean f i
  by_cases hi : Label.low i
  · rw [hi.cr_eq, one_smul]
  · rw [hf.mean.low i hi, smul_zero]

theorem red (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ) :
    Horizontal τ ζ (red f) := by
  rw [hf.red_eq]; exact (hf.mean.dz ok).add hf.pane

theorem gz (hf : Horizontal τ ζ f) (ok : b.SquareOK τ ζ) :
    Horizontal τ ζ (gz f) := by
  rw [hf.gz_eq]; exact hf.mean.add (hf.pane.dz ok)

end Horizontal
end Packet

/-! ## Vertical operations -/

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Frame Y] {c : Tile Y}
open Packet

theorem Vert.horizontal {u : Packet b → Packet c} (hu : Vert u) (τ ζ : 𝓡 × 𝓡 → ℝ)
    {f : Packet b} (hf : Horizontal (fun x => τ (t x, z x)) (fun x => ζ (t x, z x)) f) :
    Horizontal (fun y => τ (t y, z y)) (fun y => ζ (t y, z y)) (u f) := by
  refine ⟨by rw [← hu.star, hf.real], fun i hi => ?_, fun i => ?_, fun i => ?_⟩
  all_goals obtain ⟨m, hm, h⟩ := hu; rw [h]
  · rw [hf.low i hi, _root_.map_zero]
  · exact hm.rate (fun t z => τ (t, z)) hm.dt (hf.t i)
  · exact hm.rate (fun t z => ζ (t, z)) hm.dz (hf.z i)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
