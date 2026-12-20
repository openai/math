module
public import OAI.NumberTheory.HeckeWeil.G.Clock
public import OAI.NumberTheory.HeckeWeil.G.Fee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Bound calculus -/

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {s : Finset P}
variable {A B : S.F} {x : S.X A} {y : S.X B} {a b : ℝ}

namespace FeeBound

lemma mono (h : FeeBound T s x a) (hab : a ≤ b) : FeeBound T s x b :=
  fun _ _ hm => (h hm).trans hab

lemma restrict {t} (h : FeeBound T s x a) (ht : T.must ⊆ t) (hst : t ⊆ s) :
    FeeBound T t x a :=
  fun _ _ hm => (T.fee_mono hm x ht hst).trans (h hm)

lemma nonneg (h : FeeBound T s x a) : 0 ≤ a :=
  (S.fee_ref_zero s x).symm.le.trans (h (T.zero A))

lemma zero : FeeBound T s (S.X.o A) 0 :=
  fun _ _ _ => (S.fee_zero ..).le

lemma act (h : FeeBound T s x a) (g : A ⟶ᵍ B) : FeeBound T s (g ▷ᵍ x) a := by
  intro m z hm
  rw [← S.fee_act s g⁻¹ᵍ, Web.inv_act]
  exact h (T.act _ hm)

lemma mix (I : Slots) {x : S.X (S.F.copy I ▣ A)}
    (h : FeeBound T s x a) (g : I.GLQ) : FeeBound T s (mix I g x) a := by
  intro m z hm
  rw [← S.fee_mix s I g.symm, mix_symm]
  exact h (T.mix I _ hm)

lemma shift (h : FeeBound T s x a) (r : ℝ) : FeeBound T s (shift x r) a :=
  fun _ _ hm => (S.fee_shift s x r (T.length hm)).le.trans (h hm)

lemma anchor (r : ℝ) : FeeBound T s (anchor r : S.X A) 0 := zero.shift r

lemma dil (h : FeeBound T s x a) {r : ℝ} (hr : 0 ≤ r) : FeeBound T s (dil r x) (r * a) :=
  fun _ _ hm => (S.fee_dil s hr ..).le.trans (mul_le_mul_of_nonneg_left (h hm) hr)

lemma residual (h : FeeBound T s (x ⊗ᵍ y) a) {m z} (hm : T.test m z) :
    FeeBound T s x (a - S.fee s y m z) :=
  fun _ _ hn => le_sub_iff_add_le.mpr ((S.fee_ten s x y (T.length hn) (T.length hm)).symm.le.trans
    (h (T.ten hn hm)))

lemma left (h : FeeBound T s (x ⊗ᵍ y) a) : FeeBound T s x a := by
  simpa [S.fee_ref_zero] using h.residual (T.zero B)

lemma swap (h : FeeBound T s (x ⊗ᵍ y) a) : FeeBound T s (y ⊗ᵍ x) a := by
  simpa using h.act (S.F.swap A B)

lemma right (h : FeeBound T s (x ⊗ᵍ y) a) : FeeBound T s y a := h.swap.left

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → S.X A} {b : ι → ℝ}
    (hx : Tendsto u l (𝓝 x)) (ha : Tendsto b l (𝓝 a))
    (h : ∀ᶠ i in l, FeeBound T s (u i) (b i)) :
    FeeBound T s x a :=
  fun _ _ hm => le_of_tendsto_of_tendsto
    (S.tendsto_fee s hx tendsto_const_nhds (fun _ => tendsto_const_nhds))
    ha (h.mono fun _ hi => hi hm)

end FeeBound

namespace ChargeBound

lemma fee (h : ChargeBound T s x a) : FeeBound T s x a := (h .two).right

lemma mono (h : ChargeBound T s x a) (hab : a ≤ b) : ChargeBound T s x b :=
  fun I => (h I).mono hab

lemma restrict {t} (h : ChargeBound T s x a) (ht : T.must ⊆ t) (hst : t ⊆ s) :
    ChargeBound T t x a :=
  fun I => (h I).restrict ht hst

lemma nonneg (h : ChargeBound T s x a) : 0 ≤ a := h.fee.nonneg

lemma zero : ChargeBound T s (S.X.o A) 0 :=
  fun _ => by rw [Web.ten_zero]; exact .zero

lemma act (h : ChargeBound T s x a) (g : A ⟶ᵍ B) : ChargeBound T s (g ▷ᵍ x) a :=
  fun I => by simpa using (h I).act (S.F.id _ ⊠ᵍ g)

lemma mix (I : Slots) {x : S.X (S.F.copy I ▣ A)}
    (h : ChargeBound T s x a) (g : I.GLQ) : ChargeBound T s (mix I g x) a := by
  intro J
  have p := ((h J).swap.act (S.F.assoc ..)).mix I g
  rw [Blocks.mix_ten] at p
  have p' := p.act (S.F.assoc ..)⁻¹ᵍ
  rw [Web.inv_act] at p'
  exact p'.swap

lemma shift (h : ChargeBound T s x a) (r : ℝ) : ChargeBound T s (shift x r) a :=
  fun I => by rw [ten_shift]; exact (h I).shift r

lemma anchor (r : ℝ) : ChargeBound T s (anchor r : S.X A) 0 := zero.shift r

lemma dil (h : ChargeBound T s x a) {r : ℝ} (hr : 0 ≤ r) :
    ChargeBound T s (dil r x) (r * a) :=
  fun I => by simpa [← ten_dil] using (h I).dil hr

lemma residual (h : ChargeBound T s (x ⊗ᵍ y) a) {m z} (hm : T.test m z) :
    ChargeBound T s x (a - S.fee s y m z) := by
  intro I
  have p := (h I).act (S.F.assoc ..)⁻¹ᵍ
  rw [Web.inv_assoc_act] at p
  exact p.residual hm

lemma left (h : ChargeBound T s (x ⊗ᵍ y) a) : ChargeBound T s x a := by
  simpa [S.fee_ref_zero] using h.residual (T.zero B)

lemma swap (h : ChargeBound T s (x ⊗ᵍ y) a) : ChargeBound T s (y ⊗ᵍ x) a := by
  simpa using h.act (S.F.swap A B)

lemma right (h : ChargeBound T s (x ⊗ᵍ y) a) : ChargeBound T s y a := h.swap.left

lemma addClock (h : ChargeBound T s x a) (I : Slots) :
    ChargeBound T s (S.X.o (S.F.copy I) ⊗ᵍ x) a := by
  intro J
  have p := (h (J.prod I)).act ((S.F.fuse J I)⁻¹ᵍ ⊠ᵍ S.F.id A)
  rw [Web.act_par, Web.act_zero, Web.act_id, ← S.X.ten_zero] at p
  simpa only [Web.act_assoc] using p.act (S.F.assoc ..)

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → S.X A} {b : ι → ℝ}
    (hx : Tendsto u l (𝓝 x)) (ha : Tendsto b l (𝓝 a))
    (h : ∀ᶠ i in l, ChargeBound T s (u i) (b i)) :
    ChargeBound T s x a :=
  fun I => FeeBound.limit (tendsto_const_nhds.gten hx) ha (h.mono fun _ hi => hi I)

lemma degen [ClockAPI] (h : ChargeBound T s x a) {y D : S.X A}
    (hc : Clocked D y) (ht : Touch D x y) :
    ChargeBound T s y a :=
  (ClockAPI.degen hc ht (h.addClock .two)).right

end ChargeBound

end OAI.NumberTheory.HeckeWeil.G
