module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Booth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Gamma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable [Shifts A] (T : Tape A)

namespace Booth

variable (i : Booth A F)

/-- Image of sections on the quotient (preimage coordinates). -/
def act (x : Cut X) : T.ChoirLine X := fun a => T.Γ a x ⊔ i.base T X a

structure OnStage (x : Cut X) (U : T.ChoirLine X) : Prop where
  clear {a} (ha : i.d.cost ≤ a) : Clear (U a)
  core {a} (ha : i.d.cost ≤ a) : i.act T x a ≤ U a
  move {p} (hp : i.Allowed p) {a b} (ha : i.d.cost ≤ a) (h : a ≤ b) :
    pullCut (T.noiseRadix X p a b) (U b) = U a
  error : Tendsto (fun a => dirDist (U a) (i.act T x a)) atTop (𝓝 0)

variable [H.Good A] {T} [T.Good] [Neutral X] {x : Cut X}

lemma clear_act (c : T.Core F x) (a) : Clear (i.act T x a) :=
  (c.clear_Γ a).sup ((T.clear_mute _ i.hs a).tensor (clear_top X))

variable [T.Detection]

private lemma act_le (c : T.Core F x) {p} (hp : i.Allowed p) {a b} (h : a ≤ b) :
    i.act T x a ≤ pullCut (T.noiseRadix X p a b) (i.act T x b) := by
  refine sup_le ?_ ?_
  · rw [← c.pull_radix_Γ p h]
    exact pullCut_mono _ le_sup_left
  rw [← i.slides hp h]
  exact pullCut_mono _ le_sup_right

lemma curtain (c : T.Core F x) : ∃ U, i.OnStage T x U := by
  obtain ⟨r,hr⟩ := i.allowed.exists
  let carry a b := pullCut (T.noiseRadix X r a b) (i.act T x b)
  let U a := ⨆ b, carry a (max a b)
  have tend (a) : Tendsto (carry a) atTop (𝓝 (U a)) := by
    apply Tendsto.congr' _ (tendsto_atTop_iSup _)
    · filter_upwards [eventually_ge_atTop a] with b hb
      rw [max_eq_right hb]
    · intro d b e
      have t := pullCut_mono (T.noiseRadix X r a (max a d))
        (i.act_le c hr (max_le_max le_rfl e))
      rwa [← pullCut_comp, T.noise_comp X r (le_max_left ..) (max_le_max le_rfl e)] at t
  have core a := ge_of_tendsto (tend a)
    ((eventually_ge_atTop a).mono fun _ hb => i.act_le c hr hb)
  have codim {a} (ha : i.d.cost ≤ a) :
      Tendsto (fun b => dirDist ⊤ (i.act T x b)) atTop (𝓝 (dirDist ⊤ (U a))) := by
    refine ((continuous_dirDist.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (tend a))).congr' ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    exact i.codim_move ha hab hr le_sup_right
  refine ⟨U, fun {a} _ => (isClosed_clear _).mem_of_tendsto (tend a)
    (Eventually.of_forall fun b => (i.clear_act c b).pull _), fun _ => core _, ?_, ?_⟩
  · intro p hp a b ha h
    have e := i.codim_move ha h hp (le_sup_right.trans (core b))
    rw [tendsto_nhds_unique (codim (ha.trans h)) (codim ha)] at e
    simp only [dirDist_top_left, sub_right_inj] at e
    symm
    refine eq_of_le_of_size_eq (le_of_tendsto (tend a) ?_) e.symm
    filter_upwards [eventually_ge_atTop a] with d had
    have bd : b ≤ d + b - a := by linarith
    have le : carry b (d+b-a) ≤ U b := by
      exact (max_eq_right bd) ▸ le_iSup (fun t => carry b (max b t)) (d+b-a)
    refine le_trans ?_ (pullCut_mono _ le)
    unfold carry
    rw [← pullCut_comp, T.noise_comm X p r h bd (d := d) (by linarith), pullCut_comp]
    exact pullCut_mono _ (i.act_le c hp (by linarith))
  · have z := (codim le_rfl).sub_const (dirDist ⊤ (U i.d.cost))
    rw [sub_self] at z
    refine z.congr' ?_
    filter_upwards [eventually_ge_atTop i.d.cost] with a ha
    rw [tendsto_nhds_unique (codim le_rfl) (codim ha),
      ← dirDist_add_dirDist le_top (core a), add_sub_cancel_left]

end Booth

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
