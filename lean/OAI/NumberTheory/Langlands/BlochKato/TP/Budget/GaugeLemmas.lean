module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge

/-!
# Basic gauge calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {M : ℕ}

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {a b : U} {r s : ℝ}

lemma mem_ear (hc : B.Closed) {x : B.Trunc} :
    x ∈ B.ear a ↔ x.val ∈ B.family .unit (fun r => r • a) := by
  rw [ear, (Shape.flat_regular hc).mem_sensor, Shape.cone, Shape.flat_family]

lemma quiet_le_ear (hc : B.Closed) (a : U) : B.quiet ≤ B.ear a :=
  (Shape.flat_regular hc).quiet_le_sensor ..

lemma ear_mono (hc : B.Closed) (hab : a ≤ b) : B.ear a ≤ B.ear b :=
  Shape.sensor_le ((Shape.flat_regular hc).cone_mono le_rfl hab le_rfl)

namespace Bounded

variable {x y : Pulse B (ZMod M)}

lemma larger (h : B.Bounded a r x) (hc : B.Closed) (hab : a ≤ b) : B.Bounded b r x :=
  Color.Bounded.larger h (ear_mono hc hab)

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

lemma mem (h : B.Bounded a r x) : x ∈ B.pulse (ZMod M) a :=
  Color.Bounded.mem h

lemma zero (hr : 0 ≤ r) : B.Bounded (M := M) a r 0 :=
  Color.Bounded.zero hr

lemma mono (h : B.Bounded a r x) (hrs : r ≤ s) : B.Bounded a s x :=
  Color.Bounded.mono h hrs

lemma neg (h : B.Bounded a r x) : B.Bounded a r (-x) :=
  Color.Bounded.neg h

lemma add (h : B.Bounded a r x) (k : B.Bounded a s y) : B.Bounded a (r + s) (x + y) :=
  Color.Bounded.add h k

lemma zsmul (h : B.Bounded a r x) (n : ℤ) : B.Bounded a (|(n : ℝ)| * r) (n • x) :=
  Color.Bounded.zsmul h n

lemma cover (h : x ∈ B.pulse (ZMod M) a) {n : ℕ} (hn : 0 < n) :
    ∃ y ∈ B.pulse (ZMod M) a, B.Bounded a n (x - n • y) :=
  Color.Bounded.cover h hn

lemma detect {n : ℕ} (h : B.Bounded a r (n • y)) (hd : n ∣ M) (hr : r + r < n) : n • y = 0 :=
  Color.Bounded.detect h hd hr

lemma all [NeZero M] (h : x ∈ B.pulse (ZMod M) a) : B.Bounded a M x :=
  Color.Bounded.all h

end Bounded

variable [Algebra K0 R]

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [Module ℝ U] in
lemma scalar_quiet (B : Budget R U) [B.Scalar] (x : K0) : algebraMap K0 B.Trunc x ∈ B.quiet := by
  rw [mem_quiet, B.val_scalar]
  exact ⟨B.scalar_mem x, fun _ hb => (B.scalar_static x).below hb⟩

lemma scalar_ear [B.Scalar] (hc : B.Closed) (a : U) (x : K0) :
    algebraMap K0 B.Trunc x ∈ B.ear a :=
  quiet_le_ear hc _ (B.scalar_quiet _)

lemma cost_low [B.Scalar] (hc : B.Closed) (a : U) : Cost (B.low a) :=
  Cost.inf (Cost.const _ (scalar_ear hc _) (fun _ _ hx hy => (B.ear a).mul_mem hx hy))
    (B.onTrunc.cost_short B.scalar_static_trunc)

lemma low_larger (hc : B.Closed) (hab : a ≤ b) (d : ℝ) : B.low a d ≤ B.low b d :=
  inf_le_inf (ear_mono hc hab) le_rfl

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
lemma mem_low {d : ℝ} (hd : 0 < d) {x : B.Trunc} :
    x ∈ B.low a d ↔ x ∈ B.ear a ∧ B.Below d x.val := by
  rw [low, AddSubgroup.mem_inf, B.onTrunc.mem_short hd, Spectrum.Below, Spectrum.Below,
    ← B.val_cut, Spectrum.Trunc.val_injective.eq_iff]
  rfl

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
lemma low_full (B : Budget R U) (a : U) :
    (B.ear a).toAddSubgroup ≤ B.low a 1 :=
  fun x hx => (mem_low one_pos).mpr ⟨hx, x.below⟩

lemma quiet_le_low (hc : B.Closed) (a : U) {d : ℝ} (hd : 0 < d) :
    B.quiet.toAddSubgroup ≤ B.low a d :=
  fun _ hx => (mem_low hd).mpr ⟨quiet_le_ear hc _ hx, (mem_quiet.mp hx).2 _ hd⟩

lemma ready_low [B.Scalar] (hc : B.Closed) (a : U) :
    Color.Ready B.quiet (B.ear a) (B.low a) where
  toCost := cost_low hc a
  noise hd := quiet_le_low hc a hd
  full := B.low_full a

variable [Quartic] [Package]

namespace Gauge

variable {x y : Pulse B (J M)}

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
lemma nonneg (h : B.Gauge a r x) : 0 ≤ r := h.1

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
lemma mem (h : B.Gauge a r x) : x ∈ B.pulse (J M) a := h.2.1

lemma larger (h : B.Gauge a r x) (hc : B.Closed) (hab : a ≤ b) : B.Gauge b r x :=
  Color.Gauge.larger h (ear_mono hc hab) (fun _ _ => low_larger hc hab _)

variable [B.Scalar]

lemma mono (h : B.Gauge a r x) (hc : B.Closed) (hrs : r ≤ s) : B.Gauge a s x :=
  Color.Gauge.mono h (cost_low hc _) hrs

lemma zero (hc : B.Closed) (hr : 0 ≤ r) : B.Gauge (M := M) a r 0 :=
  Color.Gauge.zero (cost_low hc _) hr

lemma add (h : B.Gauge a r x) (k : B.Gauge a r y) (hc : B.Closed) :
    B.Gauge a (4 * r) (x + y) :=
  Color.Gauge.add h k (cost_low hc _)

lemma zsmul (h : B.Gauge a r x) (hc : B.Closed) (n : ℤ) :
    B.Gauge a (2*|(n : ℝ)| * r) (n • x) :=
  Color.Gauge.zsmul h (cost_low hc _) n

lemma neg (h : B.Gauge a r x) (hc : B.Closed) : B.Gauge a (2 * r) (-x) := by
  simpa using h.zsmul hc (-1)

lemma sub (h : B.Gauge a r x) (k : B.Gauge a r y) (hc : B.Closed) :
    B.Gauge a (8 * r) (x - y) := by
  rw [sub_eq_add_neg, show (8:ℝ) * r = 4 * (2 * r) by ring]
  exact (h.mono hc (by linarith [h.nonneg])).add (k.neg hc) hc

variable [NeZero M]

lemma all (hc : B.Closed) (hx : x ∈ B.pulse (J M) a) : B.Gauge a M x :=
  Color.Gauge.all (ready_low hc a) hx

lemma under (h : B.Gauge a r x) (hc : B.Closed) (hr : 0 < r)
    (ℓ : Label B.Trunc (J M)) (hℓ : Color.of B.quiet ℓ = x) :
    Under (B.low a (10 * (r / M) ^ 2)) (J.tor M _ ℓ) :=
  Color.Gauge.under h (ready_low hc a) hr ℓ hℓ

end Gauge
end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
