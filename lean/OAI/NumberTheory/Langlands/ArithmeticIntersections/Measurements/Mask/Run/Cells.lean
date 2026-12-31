module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Fetch

/-!
Entry matching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

variable (φ : I → ℕ → ℝ) (u : L → ℝ)
variable (d : Panel I J W) (b : Caps)
local notation "D" => x.layout d b

open MvPolynomial

variable (l : L) (v : (x.layout d b).Key L) (k : c.s.ι)
variable (y : c.frame.Indices x.air.dom b.2 k) (z : c.frame.Indices x.air.dom b.1 k)
local notation "Y" => Iso.row (x.outIso φ u d b) k y
local notation "Zin" => Iso.row (x.inIso φ u d b) k z
local notation "pw" => Layout.powers D c.frame (step m) (Prod.snd (Prod.snd v)) k Y Zin

open Classical in
private lemma pack_test :
    (x.pack φ d u).val l v k =
    if (D).agrees l v then (x.chips φ d).val l v.2.2 k else 0 := by
  let stamp := (batch fun w => Stamp.record (s := c.s) (p := p)
    (a.site (r.w w)) (id : L → L))
  change C (if l = v.1 then 1 else 0) *
    (stamp.val l v.2.1 k * (x.chips φ d).val l v.2.2 k) = _
  have e : stamp.val l v.2.1 k = if ∀ w, v.2.1 w = l then 1 else 0 := by
    simp only [stamp,id_eq,Finset.prod_apply]
    split
    · next h => simp [h]
    · next h =>
      obtain ⟨w,g⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [ite_eq_right (Ne.symm g),map_zero])
  rw [e,Layout.agrees]
  by_cases h : v.1 = l
  · simp [h]
  · simp [h,Ne.symm h]

set_option backward.isDefEq.respectTransparency.types false in
private lemma entries_chips :
    (x.chips φ d).val l v.2.2 k = ∏ h, x.tone h l ^ (pw).ask h := by
  simp [power, Layout.powers,pow_mul,layout_step, Finset.prod_apply]

lemma cell :
    c.frame.entries₀ x.air b (x.pack φ d u) l v k y z =
    (D).matrix c.frame (step m) t l v k Y Zin := by
  erw [Frame.entries₀, x.pack_test φ u d b, Layout.matrix]
  split
  · rw [x.entries_chips φ u d b l v k y z]
    exact x.kernel_fetch l _ b k y z (fun _ => rfl) (fun _ => rfl)
  · exact map_zero _

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
