module
public import OAI.NumberTheory.HeckeWeil.T.Bridge.Packet

/-!
# Translation array
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {H : ExactPrice Site K} {t : ℝ} {ht : 0 < t}

open Gen

namespace Shuttle

variable {S : Finset (Place K)} {d : ℝ}

variable {Z I : Type}

/-- Two fields of bits. -/
def Bits (f g : I → Z → Bool) (a b : I → Site) (V : View Site Z) : Prop :=
  ∀ z x y, V.rel z x y ↔
    ((∀ i, z = a i → f i x = f i y) ∧ (∀ i, z = b i → g i x = g i y))

namespace Arrays

section
variable {M G : Type}

/-- Pad unmatched slots with zeros. -/
def send (e : I × G ↪ M) (f : I → Z → Bool) (x : G → Z) : M → Bool :=
  Function.extend e (fun p => f p.1 (x p.2)) (fun _ => false)

lemma send_rel {e : I × G ↪ M} {a : I → Site} {p : G → Site} {l : M → Site}
    (h : ∀ i k, l (e (i, k)) = a i + p k) (f : I → Z → Bool) (z : Site) (x y : G → Z) :
    (∀ m, z = l m → send e f x m = send e f y m) ↔
      (∀ k i, z - p k = a i → f i (x k) = f i (y k)) := by
  constructor
  · intro H k i o
    simpa [send, e.injective.extend_apply] using H (e (i, k)) (by rw [h, ← o, sub_add_cancel])
  · intro H m o
    by_cases b : ∃ q, e q = m
    · obtain ⟨⟨i, k⟩, rfl⟩ := b
      simpa [send, e.injective.extend_apply] using H k i (by rw [o, h, add_sub_cancel_right])
    · simp [send, Function.extend, b]

/-- Pack both fields into a packet. -/
def mail (e e' : I × G ↪ M) (f g : I → Z → Bool) (x : G → Z) (m : M) : X :=
  (send e f x m, send e' g x m)

lemma mail_rel [Finite M] [Finite G] {V : View Site Z} {f g : I → Z → Bool}
    {a b : I → Site} {p : G → Site} {e e' : I × G ↪ M} {l r : M → Site}
    (h : Bits f g a b V)
    (hl : ∀ i k, l (e (i, k)) = a i + p k)
    (hr : ∀ i k, r (e' (i, k)) = b i + p k)
    (x y : G → Z) (z : Site) :
    (View.pi (fun k => V.map (· + p k))).rel z x y ↔
      (pairs l r).view.rel z (mail e e' f g x) (mail e e' f g y) := by
  change (∀ k u, u + p k = z → V.rel u (x k) (y k)) ↔
      (∀ m, (z = l m → send e f x m = send e f y m) ∧
        (z = r m → send e' g x m = send e' g y m))
  rw [forall_and, send_rel hl, send_rel hr]
  unfold Bits at h
  simp only [← eq_sub_iff_add_eq, forall_eq, h, forall_and]

end

/-- Box for translated copies. -/
abbrev Grid (I : Type) (n : ℕ) := I → Fin n

variable [Fintype I] {n : ℕ}

/-- Embed into bigger box. -/
def pad : I × Grid I n ↪ I × Grid I (n + 1) where
  toFun p := (p.1, fun j => (p.2 j).castSucc)
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨rfl, e⟩ := Prod.mk.inj h
    exact Prod.ext rfl (funext fun k => Fin.castSucc_injective _ (congrFun e k))

/-- Embed into bigger box with one increment. -/
def up : I × Grid I n ↪ I × Grid I (n + 1) where
  toFun p := (p.1, fun j => if j = p.1 then (p.2 j).succ else (p.2 j).castSucc)
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨rfl, e⟩ := Prod.mk.inj h
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases b : k = i <;> simpa [b] using congrFun e k

/-- Translation vector attached to a copy. -/
def pos (w : I → Site) (x : Grid I n) := ∑ j, (x j).val • w j

lemma pos_up (w : I → Site) (i : I) (x : Grid I n) :
    pos w (up (i, x)).2 = pos w x + w i := by
  unfold pos
  calc
    _ = ∑ j, ((x j).val • w j + if j = i then w j else 0) :=
      Finset.sum_congr rfl (fun j _ => by by_cases h : j = i <;> simp [up, h, add_smul])
    _ = _ := by simp [Finset.sum_add_distrib]

end Arrays

open Arrays

variable [Fintype I] [Finite Z] {V W : View Site Z} {T : Z → K}
variable {f g : I → Z → Bool} {a b : I → Site} {δ : Site}

/-- Pack the left bit of copy k in slot k+eᵢ, aligned with the right bit
of copy k+eᵢ. Charge padded slots too. -/
lemma array (τ : Thermal H big ht) (hS : Admissible S) (h : Sound S T) (hd : 0 < d)
    (hδ : ‖δ‖ = d)
    (hv : V.Separates) (hw : W.Separates) (bv : Bits f g a b V)
    (bw : Bits f g (fun i => a i + δ + δ) b W) (n : ℕ) :
    (n : ℝ) ^ Fintype.card I * τ.debt S V W T ≤
      fare S d t * ((Fintype.card I * (n + 1 : ℝ) ^ Fintype.card I) * Real.log 2) := by
  let v (i : I) := a i + δ - b i
  let r (m : I × Grid I (n + 1)) := b m.1 + pos v m.2
  let l m := r m - δ
  have dist (m) : dist (l m) (r m) = d := by simp [l, hδ]
  have hl (i) (k : Grid I n) : l (up (i, k)) = a i + pos v k := by
    unfold l r; rw [pos_up]; change b i + (_ + (a i + δ - b i)) - δ = _; abel
  have hr (i) (k : Grid I n) : r (pad (i, k)) = b i + pos v k := rfl
  have hl' (i) (k : Grid I n) : r (up (i, k)) = a i + δ + δ + (pos v k - δ) := by
    rw [← sub_add_cancel (r _) δ]
    change l _ + δ = _
    rw [hl]; abel
  have hr' (i) (k : Grid I n) : l (pad (i, k)) = b i + (pos v k - δ) := by unfold l; rw [hr]; abel
  let G := Grid I n
  let D (k : G) := V.map (· + pos v k)
  have hdD (k) : (D k).Separates := hv.map _
  have inj : Function.Injective (mail (up (n := n)) pad f g) := by
    intro x y e
    refine View.separates_pi hdD (fun z => (mail_rel bv hl hr x y z).mpr ?_)
    rw [e]
  have p := packet τ hS ((h.pi G).push inj) hd dist
  rw [← τ.debt_push _ (mail_rel bv hl hr) (mail_rel (p := fun k => pos v k - δ) bw hl' hr'),
    τ.debt_pi hdD (fun _ => hw.map _) h.nz] at p
  simpa [D, τ.debt_translate hv hw, G, Grid] using p

lemma bits (τ : Thermal H big ht) (hS : Admissible S) (h : Sound S T) (hd : 0 < d)
    (hδ : ‖δ‖ = d) (hv : V.Separates) (hw : W.Separates)
    (bv : Bits f g a b V) (bw : Bits f g (fun i => a i + δ + δ) b W) :
    τ.debt S V W T ≤ fare S d t * (Fintype.card I * Real.log 2) := by
  have p : Tendsto (fun n : ℕ => (n + 1 : ℝ) / n) atTop (𝓝 (1 : ℝ)) := by
    have p := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    rw [add_zero] at p
    refine p.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div, div_self (by positivity)]
  have t := (p.pow (Fintype.card I)).const_mul (fare S d t * (Fintype.card I * Real.log 2))
  rw [one_pow, mul_one] at t
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_pow, ← mul_div_assoc, le_div_iff₀' (by positivity)]
  refine (array τ hS h hd hδ hv hw bv bw n).trans (le_of_eq ?_)
  ring

end Shuttle

end OAI.NumberTheory.HeckeWeil.T
