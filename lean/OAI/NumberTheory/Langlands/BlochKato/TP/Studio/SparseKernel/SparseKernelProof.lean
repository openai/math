module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SparseKernel
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Multiplier.PoleKernel
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lane.Lanes
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Template

/-!
# Building packet spaces from sparse kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace SparseKernel

variable {N : Submodule ℝ (Seam G)}

private theorem screen (h : SparseKernel N) (B : ℝ) (hb : 4 ≤ B) :
    ∃ p ∈ N, 0 < p ∧ p.Level (coarse G) ∧ p.flip = p ∧
      (∀ j, ∃ C, Across (cone B) j p.bal C) ∧
      ∀ z, exp (-cone B z.1.toAdd) ≤ p.bal z := by
  obtain ⟨X,hX,mem⟩ := h (coarse G)
  obtain ⟨f,rf,hf,lo,kill⟩ := hX.template (by linarith : 0 < B)
  let g (z : TimeGroup G) := f z.1.toAdd
  have fac : Factors g (coarse G) := fun _ _ _ _ => rfl
  let p := Seam.ofBal g ⟨_, fac⟩ (fun j => ⟨_, fun _ =>
    (rf.bound j).relax (cone_mono hb)⟩)
  have hp : p.Level (coarse G) := fac.unbal
  have e : p.bal = g := Seam.bal_ofBal ..
  have pos (z) : 0 < p z := by
    rw [p.via_bal,e]
    exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le (lo _))
  refine ⟨p, mem p hp _ kill (by rw [e]; intros; rfl),
    ⟨fun z => (pos z).le, fun h => (pos 1).not_ge (h 1)⟩, hp,
    Seam.bal_injective ?_, ?_⟩
  · rw [Seam.bal_flip,e]
    exact funext fun _ => hf _
  rw [e]
  exact ⟨fun j => ⟨_, fun _ => rf.bound j⟩, fun _ => lo _⟩

theorem build : Theorem := by
  have simple : Masks.Simple := fun _ p h => Multiplier.simplePole p h
  intro G _ _ N h flip tr
  obtain ⟨s,hs,-,lev,-,-,lo⟩ := screen h 4 le_rfl
  refine ⟨⟨N, flip _, tr _, ⟨s,hs,lev,lo⟩, ?_⟩, rfl,
    fun B hb => (screen h B hb).imp (fun _ e => ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1⟩)⟩
  intro K
  obtain ⟨X,hX,mem⟩ := h K
  obtain ⟨A,k,hA,steps⟩ := Lane.steps hX simple
  refine ⟨Lane.lane,k,Lane.pool A k,Lane.safe,Lane.apart,Lane.pool_nn hA k,fun i p hp => ?_⟩
  have ha : (1:ℝ)/4 ≤ 4 := by norm_num
  let b := p.size (1/4)
  have hb : Lane.Good b := ⟨p.size_nonneg ha, fun _ _ => p.size_mono le_rfl ha⟩
  obtain ⟨d,hd,solve⟩ := (steps i).interpolate hA hb
  choose v here eq using solve
  let good (g : G) : Lane.Holds (traceAt g p.bal) b := fun j => p.size_bound ha j g
  let f (z : TimeGroup G) := v _ (good z.2) z.1.toAdd
  have fac : Factors f K := by
    intro t g k hk
    have same : traceAt (g*k) p.bal = traceAt g p.bal :=
      funext fun _ => hp.bal _ g k hk
    exact congrArg (fun x : {x // Lane.Holds x b} => v x.val x.property t.toAdd)
      (Subtype.ext same : (⟨_,good _⟩ : {x // Lane.Holds x b}) = ⟨_,good _⟩)
  have bd (j) : Across (cone 4) j f (Lane.pool A k j * b (j+k)) :=
    fun g => (here _ (good g)).2.2 j
  let q := Seam.ofBal f ⟨_, fac⟩ (fun j => ⟨_, bd j⟩)
  have hq : q.Level K := fac.unbal
  have e : q.bal = f := Seam.bal_ofBal ..
  refine ⟨q, (Seam.bal_le_bal ..).mp ?_, hq, mem _ (hq.sub hp) _ hd ?_, ?_,
    fun j => Seam.weight_le (by rw [e]; exact bd j)⟩
  · rw [map_zero,e]
    exact fun z => (here _ (good z.2)).1 _
  · intro g t ht
    rw [map_sub,map_sub,(q.rapid g).pick_sub (p.rapid g) (by norm_num), e]
    exact (sub_eq_iff_eq_add'.mpr (eq _ (good g) t ht))
  · intro z hz
    rw [q.via_bal,e] at hz
    exact (here _ (good z.2)).2.1 _ (right_ne_zero_of_mul hz)

end SparseKernel

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
