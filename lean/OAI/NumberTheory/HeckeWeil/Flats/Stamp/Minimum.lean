module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Bundle

/-!
# Optimal quotation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Schanuel TensorPrice
open scoped Classical

namespace Market

variable (M : Market) {D : Type} [Fintype D]

/-- Caps off marked edges. -/
def Capped (p : Price ℚ M.S) : Prop :=
  ∀ a, 0 < M.cost a → distOn p (M.edge a) ≤ M.cost a

/-- Caps on marked edges. -/
def Cents (p : Price ℚ M.S) (y : ℝ) : Prop :=
  ∀ a, M.cost a = 0 → distOn p (M.edge a) ≤ y

lemma quote (r : Request M.S D) (z) : Quote M r z ↔
    0 ≤ z ∧ ∀ p y, 0 ≤ y → M.Capped p → M.Cents p y →
      tariff p r.edge r.width ≤ z + r.mark * y := Iff.rfl

/-- Minimum quote. -/
def minimum (r : Request M.S D) : ℝ := sInf {z | Quote M r z}

lemma minimum_le {r : Request M.S D} {z} (h : Quote M r z) : M.minimum r ≤ z :=
  csInf_le (s := {z | Quote M r z}) ⟨0, fun _ hz => hz.1⟩ h

/-- Diameter bound. -/
def Limit (d : ℕ) : Prop :=
  ∀ p, M.Capped p → ∀ s t, p.d s t ≤ d

variable {M} {d : ℕ}

namespace Limit

lemma cents (h : M.Limit d) {p} (hp : M.Capped p) :
    M.Cents p d := fun _ _ => h p hp _ _

lemma quote_bound (h : M.Limit d) (r : Request M.S D) :
    Quote M r (r.mass * (d : ℝ)) := by
  refine ⟨by positivity, fun p y hy hp _ =>
    le_add_of_le_of_nonneg ?_ (by positivity)⟩
  exact (tariff_bound r.edge r.width p (fun _ => h p hp _ _)).trans
    (by gcongr; exact r.qty_le)

lemma quotes (h : M.Limit d) (r : Request M.S D) : Quote M r (M.minimum r) := by
  have ne : {z | Quote M r z}.Nonempty := ⟨_, h.quote_bound r⟩
  exact ⟨le_csInf ne (fun _ hz => hz.1), fun p y hy hp g =>
    sub_le_iff_le_add.mp (le_csInf ne fun _ hz =>
      sub_le_iff_le_add.mpr (hz.2 p y hy hp g))⟩

/-- If n copies of base fit in r and the unused mark allowance is
at most n, their quote does not exceed the overall quote by more
than n diameters. -/
lemma copies (h : M.Limit d) {r b : Request M.S D} {n : ℕ}
    (he : b.edge = r.edge) (hw : ∀ i, n * b.width i ≤ r.width i)
    (hm : r.mark ≤ n * b.mark + n) :
    n * M.minimum b ≤ M.minimum r + n * d := by
  have hr := h.quotes r
  have nn := hr.1
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simpa
  rw [mul_comm (n : ℝ), ← le_div_iff₀ (by positivity)]
  apply minimum_le
  refine ⟨by positivity, fun p y hy hp g => ?_⟩
  let z := min y (d : ℝ)
  have hz : 0 ≤ z := le_min hy (by positivity)
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity), mul_comm _ (n : ℝ), mul_sub,
    sub_le_iff_le_add]
  change n * tariff p b.edge b.width ≤ _
  rw [he]
  refine (tariff_many _ _ p hw).trans ?_
  refine (hr.2 p z hz hp (fun a ha => le_min (g a ha) (h p hp _ _))).trans ?_
  rify at hm
  rw [add_assoc]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hm hz).trans ?_)
  rw [add_mul, add_comm, mul_assoc]
  gcongr
  · exact min_le_right ..
  · exact min_le_left ..

lemma zero (h : M.Limit d) (p : Price ℚ M.S)
    (hp : ∀ a, M.Live a → distOn p (M.edge a) ≤ 0)
    (s t) : p.d s t ≤ 0 := by
  by_contra! pos
  let c := (d + 1 : ℝ) / p.d s t
  have hc : 0 ≤ c := by unfold c; positivity
  have g : c * p.d s t ≤ d := h (p.scale c hc)
    (fun a ha => (mul_nonpos_of_nonneg_of_nonpos hc (hp a ha)).trans (M.costs_nn _)) s t
  rw [div_mul_cancel₀ _ pos.ne'] at g
  linarith

end Limit

variable (M)

lemma limit_exists [Laws] : ∃ d, M.Limit d := by
  have wl (p : Price ℚ M.S) := (Laws.wirelaws (algebraMap ℚ ℂ) p).toIsPseudo
  let r (s t) := ∃ d : ℝ, ∀ p, M.Capped p → p.d s t ≤ d
  have all (s t) : r s t := by
    refine M.connected (r s) (fun a ha => ?_) s t ⟨0, fun p _ => ((wl p).self _).le⟩
    constructor <;> rintro ⟨d, g⟩
    · exact ⟨_, fun p hp => ((wl p).triangle ..).trans
        (add_le_add (g p hp) (hp a ha))⟩
    · exact ⟨_, fun p hp => ((wl p).triangle ..).trans
        (add_le_add (g p hp) (((wl p).comm ..).le.trans (hp a ha)))⟩
  choose c hc using fun i : M.S × M.S => all i.1 i.2
  obtain ⟨d, g⟩ := (Set.finite_range c).bddAbove
  exact ⟨⌈d⌉₊, fun p hp s t => (hc (s, t) p hp).trans
    ((g (Set.mem_range_self _)).trans (Nat.le_ceil d))⟩

end Market

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
