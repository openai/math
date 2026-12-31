module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ByReading
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Digit.QuickDigit
import OAI.NumberTheory.Langlands.StrongStencil
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-! # Funding both meter families -/



noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Jensen Filter Topology
universe u

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

variable {J : Type u} {C : J → Ac.{0}} [∀ j, Tensor (C j)] [∀ j, Rows (C j)]
  {F : Filter J} {T : ∀ j, LMS (C j)} {g : ∀ j, Rack.Gens (T j) (Tilt p (Cp p))}
  {A : ∀ j, Row (C j)} {x : ∀ j, Tilt p (Cp p) → T j (A j)}
  {t w : J → ℝ}

private theorem of_free (h : Spry F V x) (k : ∀ᶠ j in F, DebtOn (T j) V (g j) (x j) 0 0) :
    Funded F T V g x :=
  ⟨h,0,0,0,k,Spry.const (fun _ => 0),harmOn_const 0,fun _ _ => tendsto_const_nhds⟩


public theorem widenShowsWith {D : ALab finiteKit} {U : Gr → DShell p D} {a b e B}
    (h : ShowsWith S V U a b e B) {a' b'} (ha : a' ≤ a) (hb : b ≤ b') :
    ShowsWith S V U a' b' e B := by
  cases h with
  | fst _ _ k m n r s => exact .fst _ _ k (m.mono ha hb) n r s
  | snd _ _ k m n r s => exact .snd _ _ k (m.mono ha hb) n r s

variable [API]

private theorem physical_case [PosMotionAPI] (ho : IsOpen V) (hs : V ⊆ S.region)
    (D : ALab finiteKit) [PPower p D] {U} (hU : MovesOn S V U)
    (ht : Tendsto t F atTop) (hw : ∃ B, ∀ᶠ j in F, w j ≤ B)
    (hx : ∀ᶠ j in F, ByReading (T j) S V (g j) D U (t j) (w j) (x j)) :
    Funded F T V g x := by
  obtain ⟨a,b,k⟩ := hU.presented
  apply of_free
  · refine Quick.spry (.of_sq ?_) ho
    apply ((hU.presented.quick ho hs F).mul (hx.mono fun _ h => h.nonneg) hw).mono
    filter_upwards [ht.eventually (eventually_ge_atTop (-a)),hx] with j ht hx z hz y hy
    exact (hx.dist_sq k ht hy hz).le
  · filter_upwards [ht.eventually (eventually_gt_atTop (max b 0 - 2*min a 0)),hx] with j ht hx
    exact hx.free ho hs (k.weaken (min_le_left ..) (le_max_left ..)) (min_le_right ..)
      (le_max_right ..) hU.harm ht

section Ordinary

variable {D : ℕ → ALab finiteKit} [∀ i, PPower p (D i)] {s : Scale}
  [s.Rate (fun i => D i)] {U : Tilt p (Cp p) → OShell p (fun i => D i)}
  {i : J → ℕ} {w' : ℝ}
  (ho : IsOpen V) (hs : V ⊆ S.region) (hi : Tendsto i F s.l)
  (ht : Tendsto (fun j => t j / (s.n (i j) : ℝ)) F atTop)
  (hw : Tendsto (fun j => w j * s.den3 (i j)) F (𝓝 w'))
  (hx : ∀ᶠ j in F, ByReading (T j) S V (g j) (D (i j)) (fun z => U z (i j)) (t j) (w j) (x j))

local notation "n" j:max => (s.n (i j) : ℝ)

include ho hi ht hw hx

private theorem spry (hU : WideMovesOn s S V U) : Spry F V x := by
  refine Quick.spry (.of_sq ?_) ho
  refine ((hU.quick.comp hi).mul_lim ?_ hw).mono ?_
  · filter_upwards [hx,hi.eventually s.pos_den3] with j h d using mul_nonneg h.nonneg d.le
  obtain ⟨a,b,k⟩ := hU.shows
  filter_upwards [hx,ht.eventually (eventually_ge_atTop (-a)),
    hi.eventually k,hi.eventually s.pos_n,hi.eventually s.pos_den3] with j h ht k hn d z hz y hy
  rw [h.dist_sq k (by linarith [(le_div_iff₀ hn).mp ht]) hy hz, mul_assoc, mul_div_cancel₀ _ d.ne']

include hs

private theorem legacy [PosMotionAPI] (hU : OMovesOn s S V U) : Funded F T V g x := by
  apply of_free (spry ho hi ht hw hx (.inl hU))
  obtain ⟨a,b,k⟩ := hU.shows
  filter_upwards [hx,ht.eventually (eventually_gt_atTop (max b 0 - 2*min a 0)),
    hi.eventually k,hi.eventually s.pos_n,hi.eventually hU.harm] with j h ht k hn hh
  exact h.free ho hs (k.weaken
    (mul_le_mul_of_nonneg_left (min_le_left _ 0) hn.le)
    (mul_le_mul_of_nonneg_left (le_max_left _ 0) hn.le))
    (mul_nonpos_of_nonneg_of_nonpos hn.le (min_le_right ..))
    (mul_nonneg hn.le (le_max_right ..)) hh (by linarith [(lt_div_iff₀ hn).mp ht])



private theorem branch [GraphDebt] (hU : BranchMovesOn s S V U) : Funded F T V g x := by
  obtain ⟨a,b,e,B,k⟩ := hU.shows
  let r := max b 0 - min a 0 + 1
  let c j := e.sign * (w j * s.den3 (i j)) * r
  have hc : Tendsto c F (𝓝 (e.sign * w' * r)) := (hw.const_mul _).mul_const _
  refine ⟨spry ho hi ht hw hx (.inr hU), w'*B+1,
    (fun j z => c j * ((physical p (D (i j))).cost (U z (i j)) / s.den (i j))),
    _, ?_, ?_, hU.harm.const_mul (e.sign * w' * r), ?_⟩
  · have bound : ∀ᶠ j in F, w j * s.den3 (i j) * B ≤ w'*B+1 :=
      (hw.mul_const B) (ge_mem_nhds (by linarith))
    filter_upwards [hx,ht.eventually (eventually_gt_atTop (r - min a 0)),
      hi.eventually k,hi.eventually s.pos_n,hi.eventually s.pos,bound] with j h ht k hn hm hj
    have dx := h.debt ho hs (widenShowsWith (D := D (i j)) k
      (mul_le_mul_of_nonneg_left (min_le_left _ 0) hn.le)
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) hn.le))
      (mul_nonpos_of_nonneg_of_nonpos hn.le (min_le_right ..))
      (mul_nonneg hn.le (le_max_right ..)) (n j * r) (by unfold r; linarith)
      (by linarith [(lt_div_iff₀ hn).mp ht])
    convert dx.le (show _ ≤ w' * B + 1 from by rwa [← mul_assoc]) using 1
    ext
    unfold c Scale.den Scale.den3
    field_simp
  · apply Quick.spry _ ho
    apply ((hU.quick_cost.comp hi).mul_lim (.of_forall fun _ => abs_nonneg _) hc.abs).mono
    exact .of_forall fun _ _ _ _ _ => by rw [Real.dist_eq, ← mul_sub, abs_mul, Real.dist_eq]
  · intro z hz
    exact hc.mul ((Scale.tendsto_cost (WideMovesOn.valid (.inr hU) hz)).comp hi)

end Ordinary

public theorem meterMotion [PosMotionAPI] [GraphDebt] : MeterMotion.{u} where
  funded_physical ho hs _ _ _ _ _ _ _ _ _ D _ _ h _ _ ht hw hx := physical_case ho hs D h ht hw hx
  funded_ordinary ho hs _ _ _ _ _ _ _ _ _ _ _ _ _ h rate _ hi _ _ ht _ hw hx := by
    have := Scale.Rate.mk rate
    rcases h with h|h
    · exact legacy ho hs hi ht hw hx h
    · exact branch ho hs hi ht hw hx h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
