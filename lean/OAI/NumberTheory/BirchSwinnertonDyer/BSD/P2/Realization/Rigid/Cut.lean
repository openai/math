module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Channel

/-!
## Rounding and the associated cut on discrete labels

Accepted integer labels form a privacy between quiet and the reference rectangle.
Moreover, integer points at any radius <1 from Z are automatically in Z.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Probe Stone RAb P3.Mask P3.Vol

variable {R : Realization} {U V : R.sat.C}

variable (Z : R.W.arch.Space)

def channel : R.B.up.Channel where
  rel u v := ∀ x, Reads Z x → x u = x v
  fwd a _ _ h x hx := h _ (hx.pull a)
  eq_quiet h u v e := by
    by_contra ne
    obtain ⟨f,hf,hg,_⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr ne)
    have he := e f (Reads.quiet (R.q.up.RRead_quiet h f))
    rw [hf rfl,hg rfl] at he
    exact zero_ne_one he

abbrev screen := (channel Z).privacy

variable {Z} (hr : PathStable Z)

theorem Reads.screen {x : R.B.up.L U ℤ} (hx : Reads Z (R.B.up.toRL x)) :
    (screen Z).read x :=
  Channel.respects.read (fun _ _ h => by simpa using h _ hx)

private theorem privacy_le {p q : R.B.up.Privacy}
    (h : ∀ ⦃U⦄ (x : R.B.up.L U ℤ), p.read x → q.read x) : p ≤ q := by
  rw [Privacy.le_iff]
  intro U x hx
  let f : Bool ↪ ℤ := ⟨fun b => if b then 1 else 0, by rintro (_|_) (_|_) <;> simp⟩
  rw [← Privacy.read_map_iff f.injective]
  exact h _ (hx.map _)

theorem quiet_le (Z : R.W.arch.Space) : R.q.up ≤ screen Z :=
  privacy_le (fun _ _ h => Reads.screen (.quiet ((R.q.up.RRead_toRL _).mpr h)))

include hr

theorem reads_of_const {x : R.B.up.RL U}
    (hx : ∀ u v, (channel Z).rel u v → x u = x v) : Reads Z x := by
  let A : Subalgebra ℝ (R.B.up.RL U) :=
    { carrier := {x | Reads Z x}
      add_mem' := Reads.add
      mul_mem' := product hr
      algebraMap_mem' := Reads.const }
  exact Reads.isClosed.closure_subset (relative_approx A x hx)

theorem screen_iff (x : R.B.up.L U ℤ) :
    (screen Z).read x ↔ Reads Z (R.B.up.toRL x) := by
  refine ⟨fun h => .of_loc (((channel Z).read_iff x).mp h |>.mono ?_), Reads.screen⟩
  intro V a ha
  change Reads Z (R.B.up.toRL (R.B.up.pull a x))
  exact reads_of_const hr fun u v e => by simpa using ha u v e

theorem screen_le : screen Z ≤ R.field .base := by
  refine privacy_le fun U x h => ?_
  rw [← Privacy.cls_group_iff (R.q_le_field _),← Privacy.Wι_RGroup (R.q_le_field _)]
  obtain ⟨z,_,e⟩ := Reads.iff_exists.mp ((screen_iff hr x).mp h)
  rw [Part.preimage_apply,Privacy.Wι_cls,←e]
  exact Subobject.arrow_part ..

theorem rounding_rep (x : R.B.up.L U ℤ) {r : ℝ} (h : r < 1)
    (y : R.B.up.RL U) (hy : ∀ u, y u ∈ Set.Icc 0 r)
    (hx : Reads Z (R.B.up.toRL x - y)) : Reads Z (R.B.up.toRL x) := by
  refine reads_of_const hr fun u v e => ?_
  have he := e _ hx
  simp only [ContinuousMap.sub_apply,toRL_apply] at he ⊢
  rcases lt_trichotomy (x u) (x v) with g|g|g
  · have g' : (x u : ℝ) + 1 ≤ x v := by exact_mod_cast g
    linarith [(hy u).1,(hy v).2]
  · rw [g]
  · have g' : (x v : ℝ) + 1 ≤ x u := by exact_mod_cast g
    linarith [(hy v).1,(hy u).2]

theorem ambient_round {r : ℝ} (hr' : r < 1) :
    (ambient Z + R.q.up.Rball r).preimage R.q.up.Wι =
      ((screen Z).group R.q.up ℤ).part := by
  suffices h : ∀ ⦃U⦄ (x : R.B.up.L U ℤ),
      (ambient Z + R.q.up.Rball r).has (R.q.up.Rcls (R.B.up.toRL x)) ↔
        Reads Z (R.B.up.toRL x) by
    apply le_antisymm <;> apply Privacy.part_le_of_cls <;> intro U x <;>
      rw [Part.preimage_apply,Privacy.Wι_cls,Privacy.cls_group_iff (quiet_le _),screen_iff hr,h]
      <;> exact id
  intro U x
  refine ⟨fun he => Reads.of_loc ?_, fun h => Part.le_add_l _ _ h⟩
  rw [Part.add_apply] at he
  refine he.bind ?_
  rintro V a ⟨z,w,hz,hw,e⟩
  rw [Privacy.Rball_apply] at hw
  refine hw.mono ?_
  rintro W b ⟨y,hy,ey⟩
  refine rounding_rep hr (R.B.up.pull (b ≫ a) x) (max_lt hr' zero_lt_one) y hy ?_
  rw [Reads,map_sub,ey]
  change (ambient Z).has (R.q.up.Rcls (R.B.up.Rpull (b ≫ a) (R.B.up.toRL x)) - _)
  rw [← Privacy.res_Rcls,Pre.res_comp,←e,PreAb.res_add,add_sub_cancel_right]
  exact (ambient Z).res b hz

theorem round {r : ℝ} (hr' : r < 1) :
    (Z.part + R.W.arch.ball r).preimage R.W.incl ≤
      ((screen Z).group R.q.up ℤ).part.preimage (R.embed .base (.of ℤ ℤ)) := by
  rw [←ambient_round hr hr', ← Part.preimage_comp,← R.incl_archEmbed,
      Part.preimage_comp]
  apply Part.preimage_mono
  rw [← Part.image_le_iff_le_preimage, Part.image_add]
  apply add_le_add le_rfl
  exact Part.image_le_iff_le_preimage.mpr (R.V_ball _ r).le

theorem integers :
    Z.part.preimage R.W.incl =
      ((screen Z).group R.q.up ℤ).part.preimage (R.embed .base (.of ℤ ℤ)) := by
  rw [←ambient_round hr zero_lt_one, ← Part.preimage_comp, ← R.incl_archEmbed,
    Part.preimage_comp, Privacy.Rball_zero, Part.add_bot, ambient]
  exact congrArg (Part.preimage · R.W.incl) (Part.preimage_image_of_mono ..).symm

theorem round_eq {r : ℝ} (hr' : r < 1) :
    (Z.part + R.W.arch.ball r).preimage R.W.incl = Z.part.preimage R.W.incl :=
  le_antisymm ((round hr hr').trans_eq (integers hr).symm)
    (Part.preimage_mono _ (Part.le_add_l ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
