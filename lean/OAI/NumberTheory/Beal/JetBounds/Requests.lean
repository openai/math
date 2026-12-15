module

public import OAI.NumberTheory.Beal.JetBounds.Bridge
public import OAI.NumberTheory.Beal.JetBounds.MarkerReadings

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {q t l u : ℝ} {D : Band} {a : Angle}

namespace Strip

section
variable {p : Nat.Primes} {b : Budget p} {g f f' : Strip b}

/-- Jet profile on a band through height t (at the given
relative-to-absolute frequency conversion factor). -/
def Wants (g : Strip b) (q : ℝ) (D : Band) (t : ℝ) : Prop :=
  g.Ceil t ∧ ∀ r, 0 < r → q*r ∉ D → g r = 0

theorem Wants.le (h : g.Wants q D t) (r : ℝ) (hr : 0 < r) : g r ≤ D.up 0 t (q*r) := by
  by_cases hd : q*r ∈ D
  · rw [D.up_of_mem _ _ hd]
    exact (h.1 r hr).trans (le_max_right ..)
  · rw [h.2 r hr hd, D.up_of_notMem _ _ hd]

/-- Maximal leaf request, clipped to the budget. -/
def leaf (b : Budget p) (hq : 0 < q) (a : Angle) (D : Band) (t : ℝ) : Strip b :=
  clip b _ (((a.leaf D).window_up 0 t).dilate hq)

theorem leaf_le (hq : 0 < q) (r : ℝ) (hr : 0 < r) :
    leaf b hq a D t r ≤ (a.leaf D).up 0 t (q*r) := by
  rw [leaf, clip_apply hr]
  exact min_le_left ..

theorem ratio_pos (a : Angle) : 0 < (1-a.η)/2 := by linarith [a.small]

def Lit (a : Angle) (f : Strip b) (q : ℝ) (D : Band) (t : ℝ) : Prop :=
  ∀ {r r' : ℝ}, 0 < r → q*r ∈ D →
    r' ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    min (r * ((1-a.η)/2*t)) b.energy ≤ r' * f r'

theorem lit_bot : Lit a (⊥ : Strip b) q D 0 := by
  intro r r' _ _ _
  rw [bot_apply, mul_zero, mul_zero, mul_zero]
  exact min_le_left ..

theorem lit_leaf (hq : 0 < q) (ht : 0 ≤ t) :
    Lit a (leaf b hq a D t) q D t := by
  intro r r' hr hd h
  have hr' := (mul_pos (ratio_pos a) hr).trans_le h.1
  have hleaf : q*r' ∈ a.leaf D := by
    constructor
    · rw [Angle.leaf_lo]
      exact (mul_le_mul_of_nonneg_left hd.1 (ratio_pos a).le).trans
        ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left h.1 hq.le))
    · rw [Angle.leaf_hi]
      refine (mul_le_mul_of_nonneg_left h.2 hq.le).trans_lt ?_
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hd.2 (by linarith [a.pos])
  rw [leaf, clip_apply hr', (a.leaf D).up_of_mem _ _ hleaf, max_eq_right ht,
    mul_min_of_nonneg _ _ hr'.le, mul_div_cancel₀ _ hr'.ne',
    mul_left_comm r, ← mul_assoc]
  exact min_le_min (mul_le_mul_of_nonneg_right h.1 ht) le_rfl

theorem Wants.gate (hg : g.Wants q D t) (ht : t ≤ (1-a.η)/2 * (l+u))
    (hl : Lit a f q D l) (hu : Lit a f' q D u) :
    Gate a f f' g := by
  intro r₁ r₂ r hr _ h₁ h₂
  have n₁ : 0 ≤ r₁ * f r₁ :=
    mul_nonneg ((mul_pos (ratio_pos a) hr).trans_le h₁.1).le (f.nonneg _)
  have n₂ : 0 ≤ r₂ * f' r₂ :=
    mul_nonneg ((mul_pos (ratio_pos a) hr).trans_le h₂.1).le (f'.nonneg _)
  by_cases hd : q*r ∈ D
  · rcases min_le_iff.mp (hl hr hd h₁) with h | h
    · rcases min_le_iff.mp (hu hr hd h₂) with h' | h'
      · refine le_trans ?_ (add_le_add h h')
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((hg.1 r hr).trans ht) hr.le
      · exact (g.low hr).trans (h'.trans (le_add_of_nonneg_left n₁))
    · exact (g.low hr).trans (h.trans (le_add_of_nonneg_right n₂))
  · rw [hg.2 r hr hd, mul_zero]
    exact add_nonneg n₁ n₂

end
end Strip

namespace Ready

variable [Profiles] (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b}

include h

theorem leaf {I : Sector} (hm : m ≤ b.shifts)
    (hx : L.RealizesProfile W (.full I) ((a.leaf D).up 0 t) (τ⁻¹ • x)) :
    W.Has (T.jet I (m,emb v τ) 1
      (Strip.leaf b (freq_pos (v := v) (m := m) h.pos) a D t)).raw (T.push W x) :=
  World.supplies_full.mp (h.of_realizesProfile hm hx ((a.leaf D).window_up ..) (Strip.leaf_le _))

section
variable (hm : m ≤ b.shifts)
variable (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
variable (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 u) (τ⁻¹ • y))
variable (hl : 0 ≤ l) (hu : 0 ≤ u) (hg : g.Wants (freq v κ m) D t)
include hm hx hy hl hu hg

theorem mul_one (ht : t ≤ (1-a.η)/2 * (l+u)) :
    W.Supplies a.cut (T.jet a.mid (m,emb v τ) 1 g) (T.push W (x*y)) := by
  rw [map_mul]
  refine T.gate_one (s := (m,_)) hm ?_ (h.leaf hm hx) (h.leaf hm hy)
  exact hg.gate ht (Strip.lit_leaf _ hl) (Strip.lit_leaf _ hu)

theorem mul_two (ht : t ≤ (1-a.η)/2 * min l u) :
    W.Supplies a.cut (T.jet a.mid (m,emb v τ) 2 g) (T.push W (x*y)) := by
  rw [map_mul]
  rw [mul_min_of_nonneg _ _ (Strip.ratio_pos a).le, le_min_iff] at ht
  refine T.gate_two (s := (m,_)) hm ?_ ?_ (h.leaf hm hx) (h.leaf hm hy)
  · refine hg.gate ?_ (Strip.lit_leaf _ hl) Strip.lit_bot
    simpa using ht.1
  · refine hg.gate ?_ Strip.lit_bot (Strip.lit_leaf _ hu)
    simpa using ht.2

end

theorem feeds (hm : m ≤ b.shifts) {c : Cut} {s : OAI.NumberTheory.Beal.Slot K}
    (hx : L.Feeds W c s t x) (hg : g.Wants (freq v κ m) s.band t) :
    W.Supplies c (T.jet c.J (m,emb v s.σ) 2 g) (T.push W x) := by
  induction hx with
  | exact hx => exact Frame.supply_exact (T.ceil_jet _ _ _ hg.1) hx
  | add _ _ ih jh => rw [map_add]; exact (ih hg).add (jh hg)
  | smul _ z ih => exact Frame.supply_smul (T.stable_jet _ _ _ _) (ih hg) z
  | @mul a s t u x y ht hx hy =>
    have hu : 0 ≤ u := le_trans (mul_nonneg (by norm_num) hg.1.nonneg) ht
    apply h.mul_two hm hx hy hu hu hg
    rw [min_self]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (by linarith [a.small] : (1:ℝ)/4 ≤ _) hu)
    linarith

end Ready
end OAI.NumberTheory.Beal.Jets
