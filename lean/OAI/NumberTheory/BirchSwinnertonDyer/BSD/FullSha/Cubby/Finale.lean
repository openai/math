module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.Split
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Pair speed and wrap-up

For a two-branch link, the required intersection of tails in
its link component equals an image of a tape-level intersection.
Prove by modularity plus kernel control after coprime shifting.
Then the two-branch tile estimate (`two_belt`) descends to the
component.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open P2 P2.H SharedCat
open Classical

variable {k : Knob} {s : Stage k} {K₀ K L : Level}
variable {h : K₀ ≤ K} {h' : K ≤ L}
variable {A : Arith} [Shifts A]


namespace Cubby

open Subobject

omit [Shifts A] in
/-- Push of a cross: allowed a harmless shift for kernel control. -/
private lemma cross {X Y : A.C} (f : X ⟶ Y) (U V Z : Subobject X)
    (d : Depth A) (hd : ∀ S : Subobject Y, d.onSub S = S)
    (hz : Z ≤ U) (hf : Z ≤ kernelSubobject f)
    (hk : d.onSub (kernelSubobject f) ≤ V ⊔ Z) :
    U.push f ⊓ V.push f = (U ⊓ V).push f := by
  apply le_antisymm _ (le_inf (push_mono _ inf_le_left) (push_mono _ inf_le_right))
  have leak :
      d.onSub (U ⊓ (kernelSubobject f ⊔ V)) ≤ U ⊓ V ⊔ Z := by
    rw [inf_sup_assoc_of_le _ hz]
    refine le_inf ((d.onSub_le _).trans inf_le_left)
      ((d.onSub_mono inf_le_right).trans ?_)
    rw [Depth.onSub_sup]
    exact sup_le hk (le_sup_of_le_left (d.onSub_le _))
  rw [← hd (_ ⊓ _), ← push_inf_pull, pull_push, Depth.onSub_push]
  refine (push_mono f leak).trans ?_
  rw [push_sup,push_eq_bot_iff.mpr hf,sup_bot_eq]

namespace Slots

variable {c : Cubby s h} {T : Tape A} (q : Slots c T h') (l : Link h h')
variable (σ τ : Branch h)

private def spur : c.branch T σ ⟶ q.obj l :=
  (c.part T).ι σ ≫ c.vent T ≫ q.part.π l

private def peg : T.obj c.w ⟶ q.obj l :=
  c.z T σ ≫ q.part.π l

private lemma peg_spur : q.peg l σ = c.fork T σ ≫ q.spur l σ := by simp [peg,z,spur]

private lemma spur_off (hn : σ ∉ l.cell) : q.spur l σ = 0 := by
  rw [← cancel_epi (c.fork T σ), ← peg_spur, comp_zero]
  exact q.off l σ hn

private lemma opposite [T.Base] (hne : σ ≠ τ) (hp : l.cell = {σ,τ}) :
    q.peg l τ = -q.peg l σ := by
  have hz : ∑ i ∈ l.cell, q.peg l i = 0 := by
    rw [Finset.sum_subset (f := q.peg l) (Finset.subset_univ _) (fun i _ h => q.off l i h)]
    simp [peg,← Preadditive.sum_comp,z_sum]
  rw [hp,Finset.sum_insert (by simpa),Finset.sum_singleton] at hz
  exact eq_neg_of_add_eq_zero_right hz

/-- Reserve shift (the budget at all posts other than l's)
is harmless on l. -/
private lemma no_op (S : Subobject (q.obj l)) :
    (s.reserve A l.1).onSub S = S := by
  have hz := (Depth.kills_iff_down _).mp (q.kill l)
  have h : (s.charge A l.1).onSub S = ⊥ :=
    le_bot_iff.mp ((Depth.onSub_le_down _ _).trans_eq hz)
  simpa only [h,bot_sup_eq] using (s.reserve_coprime A l.1).onSub_sup S

/-- Reserve-shifted kernel of peg is killed by the full generator z.
Test by all links. -/
private lemma catches (hs : σ ∈ l.cell) :
    (s.reserve A l.1).onSub (kernelSubobject (q.peg l σ)) ≤
      kernelSubobject (c.z T σ) := by
  rw [le_kernel_iff]
  refine q.part.π_ext (fun m => ?_)
  rw [zero_comp,Category.assoc]
  by_cases ht : σ ∈ m.cell
  · rw [← peg, ← le_kernel_iff]
    by_cases he : l.1 = m.1
    · obtain rfl := l.eq m (congrArg Subtype.val he) hs ht
      exact Depth.onSub_le _ _
    rw [← push_eq_bot_iff, ← Depth.onSub_push]
    exact le_bot_iff.mp (((Depth.onSub_le_down _ _).trans
      (Depth.down_mono (s.charge_le_reserve A _ _ he) _)).trans_eq
      ((Depth.kills_iff_down _).mp (q.kill m)))
  · rw [q.off m σ ht, comp_zero]

private lemma tails [T.Base] (hne : σ ≠ τ) (hp : l.cell = {σ,τ})
    (i j : unitInterval) :
    c.tailIn T (q.spur l σ) i ⊓ c.tailIn T (q.spur l τ) j =
      (c.belt T σ i ⊓ c.belt T τ j).push (q.peg l σ) := by
  have hz (a : Branch h) (i : unitInterval) :
      kernelSubobject (c.fork T a) ≤ c.belt T a i := by
    rw [← belt_one]
    exact c.belt_anti T a (show i ≤ 1 from i.property.2)
  rw [tailIn_eq,tailIn_eq,← peg_spur,← peg_spur,q.opposite l σ τ hne hp,push_neg]
  refine cross _ _ _ _ _ (q.no_op l) (hz σ i) ?_ ?_
  · rw [peg_spur,kernel_comp]
    exact kernel_le_pull ..
  · rw [sup_comm]
    exact ((q.catches l σ (by simp [hp])).trans (c.z_detect T σ τ hne)).trans
      (sup_le_sup le_rfl (hz τ j))

private lemma speed [H.Good A] [T.Good] [T.Detection]
    (hne : σ ≠ τ) (hp : l.cell = {σ,τ}) :
    c.PairSpeed T (l.shift A) (l.dur s) (q.spur l σ) (q.spur l τ) := by
  intro δ i j i' j' hi hj hi' hj'
  let d := l.shift A (δ.val * l.dur s)
  have hstep (S : Subobject (q.obj l)) : d.onSub S ≤ (s.ask A σ τ δ).onSub S := by
    have hle : s.ask A σ τ δ ≤ s.reserve A l.1 + d :=
      s.ask_le A l.1 σ τ δ h'
    simpa only [Depth.add_onSub, q.no_op] using Depth.onSub_anti hle S
  refine (hstep _).trans ?_
  simp only [q.tails l σ τ hne hp]
  rw [Depth.onSub_push,← push_sup]
  exact push_mono _ (c.two_belt T σ τ i j hne δ i' j' hi hj hi' hj')

end Slots

theorem links_impl [H.Good A] (c : Cubby s h) (T : Tape A)
    [T.Good] [T.Detection] (h' : K ≤ L) :
    Nonempty (c.Links T h') := by
  obtain ⟨q⟩ := c.split_total T h'
  exact ⟨⟨q.obj,q.part,q.kill,q.spur_off,fun l σ τ hn => q.speed l σ τ hn⟩⟩

end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
