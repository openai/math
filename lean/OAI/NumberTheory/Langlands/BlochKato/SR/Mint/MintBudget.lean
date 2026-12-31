module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint
import OAI.NumberTheory.Langlands.BlochKato.SR.Pool.PoolLaws
import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.Jensen
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.NumberTheory.Langlands.Concave.Moreau
import Mathlib.Tactic.LinearCombination

/-!
# The mint budget

Before recovery, a budget for a finite number of tickets on disjoint
profiles. Simple induction: charge an auxiliary surplus for each
ticket (recover one copy at the end). This gives a net value additive
under combination. Closing one ticket uses Jensen vertically
and Cauchy–Schwarz with the whole-profile weight.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open _root_.MeasureTheory Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]
  {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}
  {B : Mint M μ lab} {f g : Age G}

namespace Mint

/-- Station at a mint. -/
structure Booth (B : Mint M μ lab) where
  a : ℝ
  b : ℝ
  x : B.X
  ha : 0 < a
  hb : 0 < b

namespace Booth

variable (j k : B.Booth) (vertical : Bool)

def z := HS.joint B.d j.a j.b j.x
def p := B.d.h.prox j.a j.x
def q := B.d.v.prox j.b j.x

def S := B.d.surplus j.a j.b j.x / (j.a * j.b)

def vgap :=
  j.b * (B.d.v.M j.b j.x - B.d.v j.z) + halfDist j.x j.z - halfDist j.q j.z

def test (f : Age G) (m : B.Edit) (i : Ω) : ℝ :=
  let qterm :=
    if vertical then B.η f m j.q i ^ 2 / 2 - halfDist j.q j.z
    else B.γ f m j.q i - B.γ f m j.z i - halfDist j.q j.z
  j.a * (B.γ f m j.p i - B.γ f m j.z i - halfDist j.p j.z) +
    j.b * Age.u (lab i) * qterm

def bar (i : Ω) : ℝ := j.a + j.b * Age.u (lab i)

def quad (F f : Age G) (m : B.Edit) (i : Ω) : ℝ :=
  (j.a * Age.H F + j.b * Age.V F) * j.bar i * (B.η f m j.z i ^ 2 / 2)

/-- Single-ticket fee with total profile F and toll `t`. -/
def fee (F f : Age G) (m : B.Edit) (t : Ω → ℝ) (i : Ω) : ℝ :=
  j.test vertical f m i + j.quad F f m i +
    j.a * j.b * (t i + 2 * M.r (F-f) (lab i) * B.γ f m k.z i
      - M.r F (lab i) * B.γ f m j.z i)

/-- Net value, with auxiliary surplus charge. -/
private def net (F f : Age G) (m : B.Edit) (r : ℝ) : ℝ :=
  j.a * j.b * (r - k.S) - B.pay f (j.fee k vertical F f m 0)

private theorem net_eq (F f) (m) (r) (t : Ω → ℝ) :
    j.net k vertical F f m r =
      j.a * j.b * (r + B.pay f t - k.S) - B.pay f (j.fee k vertical F f m t) := by
  have h : B.pay f (j.fee k vertical F f m t) =
      B.pay f (j.fee k vertical F f m 0) + j.a * j.b * B.pay f t := by
    gather_meter
    congr 1
    funext i
    simp only [fee, Pi.zero_apply]
    ring
  rw [net, h]
  ring

/-- Restrict a combined fee to one side. -/
private theorem restrict_fee (hs : M.Sound) {F : Age G}
    (hF : M.Test F) (hf : M.Test f) (hg : M.Test g) {m n : B.Edit}
    (h : ∀ i, f (lab i) ≠ 0 → g (lab i) = 0 ∧ n i = m i) :
    B.pay f (j.fee k vertical F (f+g) n 0) =
      B.pay f (j.fee k vertical F f m 0) - 2 * j.a * j.b * B.charge f m k.z g := by
  have hr : M.r (F-f) = M.r (F-(f+g)) + M.r g := by
    rw [← (hF.sub (hf.add hg)).r_add hg hs]
    congr 1
    abel
  unfold charge
  gather_meter
  refine B.pay_congr f fun i hi => ?_
  obtain ⟨p,q⟩ := h i hi
  simp only [fee, test, quad, γ, η, Age.add_apply, q, p, add_zero, hr, Pi.add_apply]
  ring

private theorem net_paste (hs : M.Sound) {F : Age G}
    (hF : M.Test F) (hf : M.Test f) (hg : M.Test g)
    (hd : ∀ z, f z = 0 ∨ g z = 0) (m n : B.Edit) (r s) :
    j.net k vertical F (f+g) (B.paste f m n)
        (r+s - k.S - 2 * (B.charge f m k.z g + B.charge g n k.z f)) =
      j.net k vertical F f m r + j.net k vertical F g n s := by
  unfold net
  rw [B.pay_add]
  rw [j.restrict_fee k vertical hs hF hf hg (m := m), add_comm f g,
      j.restrict_fee k vertical hs hF hg hf (m := n)]
  · ring
  · intro i hi
    have hi' := (hd _).resolve_right hi
    exact ⟨hi', by simp [paste, hi']⟩
  · exact fun _ hi => ⟨(hd _).resolve_left hi, by simp [paste, hi]⟩

theorem z_mem : j.z ∈ B.d.dom :=
  (B.d.mix j.a j.b).prox_mem zero_lt_one j.x

theorem surplus_eq : j.a * j.b * j.S = B.d.surplus j.a j.b j.x :=
  mul_div_cancel₀ _ (mul_pos j.ha j.hb).ne'

private theorem self_fee (hs : M.Sound) (f : Age G) (m) :
    B.pay f (j.fee k vertical f f m 0) =
      B.pay f (j.test vertical f m) + B.pay f (j.quad f f m) -
        j.a * j.b * B.charge f m j.z f := by
  have hz : M.r 0 = 0 := by
    simpa using (Age.Score.Test.zero (M := M)).r_smul hs 0
  unfold charge
  gather_meter
  congr 1
  funext i
  simp [fee, hz, sub_eq_add_neg]

end Booth

namespace Law

variable (h : B.Law) (j k : B.Booth) (vertical : Bool)
include h

private theorem swing_le (hf : Paper M f) {m : B.Edit} (gm : B.Backed f m) :
    B.swing f m j.a j.b j.z ^ 2 / 2 ≤ B.pay f (j.quad f f m) := by
  have a := h.toKeeps
  let t := a.meter hf
  have g : Guarded (B.here f) j.bar :=
    (Guarded.const _).add ((hf.guard (B.pos f) Age.continuous_u).const_mul _)
  have e := a.guard_η gm j.z
  let Q := B.pay f (fun i => j.bar i * B.η f m j.z i ^ 2)
  have p : B.swing f m j.a j.b j.z ^ 2 ≤ B.pay f j.bar * Q := by
    refine (t.read g).cauchy_of_nonneg (t.read (g.mul e.sq))
      (t.read (g.mul e)) fun c => .of_forall fun i => ?_
    have hi : 0 ≤ j.bar i := add_nonneg j.ha.le (mul_nonneg j.hb.le (Age.u_pos _).le)
    change 0 ≤ j.bar i * (c*c) + 2 * (j.bar i * B.η f m j.z i) * c +
      j.bar i * B.η f m j.z i ^ 2
    linear_combination j.bar i * sq_nonneg (c + B.η f m j.z i)
  refine (div_le_div_of_nonneg_right p (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [show B.pay f j.bar = _ from a.pay_affine f j.a j.b]
  unfold Q
  gather_meter
  congr 1
  funext i
  unfold Booth.quad
  ring

private theorem test_le (hf : Paper M f) {m} (gm : B.Backed f m) :
    B.tests f m j.a j.b j.z j.p j.q ≤
      B.pay f (j.test vertical f m) + (if vertical then j.vgap else 0) := by
  cases vertical
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact le_rfl
  rw [ite_eq_left rfl]
  have v : j.b * B.pay f (fun i => Age.u (lab i) *
      (halfDist j.q j.z - B.γ f (B.solar f j.q) j.z i)) ≤ j.vgap :=
    h.vertical hf j.hb j.x j.z_mem.2
  let d := halfDist j.q j.z
  let w (i : Ω) :=
    j.b * Age.u (lab i) * (d + B.η f m j.q i ^ 2 / 2 - B.γ f (B.solar f j.q) j.z i -
      (B.γ f m j.q i - B.γ f m j.z i))
  have e : B.tests f m j.a j.b j.z j.p j.q + B.pay f w =
      B.pay f (j.test true f m) + j.b * B.pay f (fun i => Age.u (lab i) *
        (halfDist j.q j.z - B.γ f (B.solar f j.q) j.z i)) := by
    unfold tests
    gather_meter
    congr 1
    funext i
    simp only [w, d, Booth.test, ↓reduceIte]
    ring
  refine (le_add_of_nonneg_right ?_).trans (e.trans_le (add_le_add le_rfl v))
  have a := h.toKeeps
  apply a.pay_nonneg hf
  · have gu := (hf.guard (B.pos f) Age.continuous_u).const_mul j.b
    have gb := (a.guard_γ gm j.q).sub (a.guard_γ gm j.z)
    have gs := a.guard_γ (a.solar_backed hf j.q) j.z
    have gr := (Guarded.const d).add ((a.guard_η gm j.q).sq.div_const 2)
    exact gu.mul ((gr.sub gs).sub gb)
  filter_upwards [B.pos f] with i hi
  refine mul_nonneg (mul_nonneg j.hb.le (Age.u_pos _).le) ?_
  have k := (a.pool i).Γ_mixed hi (m i) ((B.P i).S (f (lab i)) j.q) j.z j.q
  rw [(a.pool i).Γ_self hi, dist_comm j.z j.q] at k
  unfold d halfDist γ Mint.solar η Pool.η
  linear_combination k + sq_nonneg
    (dist (m i) ((B.P i).S (f (lab i)) j.q) / f (lab i) - dist j.q j.z) / 2

variable (hs : M.Sound)
include hs

private theorem one (hf : Paper M f) {m r} (he : B.Earn f m r) :
    j.net k vertical f f m r ≤
      j.a * j.b * (j.S - k.S + B.fare f j.z) + (if vertical then j.vgap else 0) := by
  rw [Booth.net, Booth.self_fee _ _ _ hs]
  have e : j.a * j.b * (r - B.fare f j.z) ≤
      B.d.surplus j.a j.b j.x + B.swing f m j.a j.b j.z ^ 2 / 2 -
        j.a * j.b * B.charge f m j.z f +
        B.tests f m j.a j.b j.z j.p j.q :=
    h.upper hf he _ _ j.ha j.hb j.x
  rw [← j.surplus_eq] at e
  have gm := h.backed hf he
  linear_combination e + h.swing_le j hf gm + h.test_le j vertical hf gm

variable {J : Type} {u : J → Age G} {m : J → B.Edit} {r : J → ℝ}
variable (hu : ∀ i, Paper M (u i))
  (hd : ∀ i j, i ≠ j → ∀ z, u i z = 0 ∨ u j z = 0)
  (he : ∀ i, B.Earn (u i) (m i) (r i))

include hu hd he

private theorem together {F : Age G} (hF : Paper M F) {s : Finset J} (hne : s.Nonempty) :
    ∃ n t, B.Earn (∑ i ∈ s, u i) n t ∧
      j.net k vertical F (∑ i ∈ s, u i) n t =
        ∑ i ∈ s, j.net k vertical F (u i) (m i) (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · simp only [Finset.sum_empty, add_zero]
      exact ⟨_, _, he i, rfl⟩
    obtain ⟨n,t,p,hp⟩ := ih hs'
    have hu' : Paper M (∑ k ∈ s, u k) := Paper.sum fun i _ => hu i
    have hd' (z) : u i z = 0 ∨ (∑ k ∈ s, u k) z = 0 := by
      refine or_iff_not_imp_left.mpr fun h => ?_
      -- evaluate pointwise
      rw [Age.sum_apply]
      exact Finset.sum_eq_zero fun k hk => (hd i k (by rintro rfl; contradiction) z).resolve_left h
    rw [← hp, ← j.net_paste k vertical hs hF.test (hu i).test hu'.test hd']
    exact ⟨_, _, h.combine (hu i) hu' hd' (he i) p _ _ k.ha k.hb k.x, rfl⟩

/-- Budget with local tolls. -/
theorem budget [Fintype J] [Nonempty J] (t : J → Ω → ℝ) {F : Age G}
    (hF : F = ∑ i, u i) :
    j.a * j.b * ((∑ i, (r i + B.pay (u i) (t i))) - B.fare F j.z) ≤
      j.a * j.b * (j.S + (Fintype.card J - 1) * k.S) +
      (if vertical then j.vgap else 0) +
      ∑ i, B.pay (u i) (j.fee k vertical F (u i) (m i) (t i)) := by
  have hP : Paper M F := hF.symm ▸ Paper.sum fun i _ => hu i
  obtain ⟨n,x,p,hp⟩ := h.together j k vertical hs hu hd he hP Finset.univ_nonempty
  rw [← hF] at p hp
  have b := h.one j k vertical hs hP p
  rw [hp, Finset.sum_congr rfl
    (fun i _ => j.net_eq k vertical F (u i) (m i) (r i) (t i)),
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  linear_combination b

end Law
end Mint
end OAI.NumberTheory.Langlands.BlochKato.SR
