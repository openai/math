module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryTwist
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.Valid.FoundryUpper
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Quadratic accounting at model level
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}

/-- Pairwise quadratic term. -/
def through (S : Foundry F L) (f g : Age G) (M N : F.Model) :=
  S.mint.torque f g (S.spot M) (S.spot N)

lemma through_self (S : Foundry F L) (f g : Age G) (M : F.Model) :
    S.through f g M M = 0 :=
  S.mint.torque_self ..

lemma through_comm (S : Foundry F L) (f g : Age G) (M N : F.Model) :
    S.through f g M N = S.through f g N M :=
  S.mint.torque_comm ..

lemma through_pay (S : Foundry F L) (f g : Age G) (M N : F.Model) :
    S.through f g M N = S.mint.pay f (fun z =>
      B.score.r g z * (dist (S.loc M z) (S.loc N z) ^ 2 / 2 / f z ^ 2)) := rfl

namespace Valid

variable [F.Sound] [OrdinaryAPI] [Scope.RoomAPI]
  (h : S.Valid)
include h

lemma through_sort (f g M N) :
    S.through f g (M ⊔ N) (M ⊓ N) = S.through f g M N := by
  rw [through_pay,through_pay]
  refine S.mint.pay_congr f fun z _ => ?_
  rw [h.loc_sup,h.loc_inf,BTMetric.dist_sup_inf]

lemma through_inf (f g M N) :
    S.through f g M N = S.through f g (M ⊓ N) M + S.through f g (M ⊓ N) N := by
  rw [through_pay,through_pay,through_pay,Gather.add]
  refine S.mint.pay_congr f fun z _ => ?_
  rw [h.loc_inf]
  simp only [dist_eq_d₂]
  rw [d₂_sq,d₂_inf_sq,inf_comm,d₂_inf_sq]
  ring

variable [PaintAPI]

lemma reading_sub_pay (hm : On f M) (hn : On f N) (g) :
    S.reading g M - S.reading g N = S.mint.pay f (fun z =>
      B.score.r g z * ((rk (S.loc M z) - rk (S.loc N z)) / f z)) := by
  rw [Mint.pay_def, reading, reading]
  gather_meter
  apply S.mint.bill.congr
  filter_upwards [(h.localEdit hm).off,(h.localEdit hn).off] with z em en
  by_cases e : f z = 0
  · have eq : S.loc M z = S.loc N z := (em e).trans (en e).symm
    rw [eq,sub_self]
    simp
  simp only [id]
  field_simp

variable [Scope.SunAPI]

lemma through_twist (hf : Paper B.score f) (hg : Paper B.score g)
    (hm : On f M) (hn : On f N) (a : ℝ) :
    S.through f g (twist (a • B.rel f) M) N =
      S.through f g M N + a * (S.reading g M - S.reading g N) +
        a^2 / 2 * B.score.I f g := by
  rw [h.reading_sub_pay hm hn, ← h.keeps.pay_r hf hg, through_pay, through_pay]
  gather_meter
  apply S.mint.pay_ae
  filter_upwards [h.loc_twist M (a • B.rel f)] with z e hz
  change f z ≠ 0 at hz
  rw [e,map_smul,Surface.age_rel,Age.smul_apply, BTMetric.dist_shift_left_sq,h.bt_mass]
  simp only [id]
  field_simp

lemma through_split (hf : Paper B.score f) (hg : Paper B.score g)
    (hm : On f M) (hn : On f N) (a : ℝ) :
    let T := twist (a • B.rel f) M ⊓ N
    S.through f g M N = S.through f g M T + S.through f g T N +
      a * (S.reading g N - S.reading g T) := by
  intro T
  have ht : On f T := h.inf (h.twist_on hm a) hn
  have e := h.through_inf f g (twist (a • B.rel f) M) N
  change _ = S.through f g T _ + S.through f g T _ at e
  rw [h.through_twist hf hg hm hn, S.through_comm f g T,
    h.through_twist hf hg hm ht] at e
  linear_combination e

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
