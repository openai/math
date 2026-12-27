module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismCore

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand

/-!
# Palette support via global points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon


open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic G Rays Log


variable {X Y Z : Ribbon} {s t : Times} (hx : X.Valid C) (hy : Y.Valid C)
variable {R S : Raw C.R.A}

open Topology Filter

namespace Valid

/-- Global points supported on the axes. -/
def shield (R : Raw C.R.A) : AddSubgroup (hx.atl.G R) :=
  (AddSubgroup.closure
    {x | ∃ (a : Pole (Place ℚ)) (ha : (X.wide C).High a) (w : R ⟶ (X.wide C).E a),
      w.over (C.inBlock (X.axes C)) ∧ plant hx.atl ha w = x}).topologicalClosure

lemma shield_closed (R) : IsClosed (hx.shield R : Set (hx.atl.G R)) :=
  AddSubgroup.isClosed_topologicalClosure _

lemma shield_plant {a} (ha) {w : R ⟶ (X.wide C).E a}
    (h : w.over (C.inBlock (X.axes C))) :
    plant hx.atl ha w ∈ hx.shield R :=
  AddSubgroup.le_topologicalClosure _
    (AddSubgroup.subset_closure ⟨_,ha,w,h,rfl⟩)

lemma shield_induction {x : hx.atl.G R} (h : x ∈ hx.shield R)
    (U : AddSubgroup (hx.atl.G R)) (c : IsClosed (U : Set (hx.atl.G R)))
    (e : ∀ {a} ha (w : R ⟶ (X.wide C).E a),
      w.over (C.inBlock (X.axes C)) → plant hx.atl ha w ∈ U) : x ∈ U := by
  refine AddSubgroup.topologicalClosure_minimal _
    ((AddSubgroup.closure_le _).mpr ?_) c h
  rintro _ ⟨a,ha,w,p,rfl⟩
  exact e _ _ p

lemma shield_pre {x : hx.atl.G R} (h : x ∈ hx.shield R) {w : S ⟶ R}
    (o : w.over (C.inBlock (X.axes C))) : pre w x ∈ hx.shield S :=
  hx.shield_induction h ((hx.shield S).comap (pre w))
    ((hx.shield_closed S).preimage (continuous_pre _)) (fun _ v p => by
      rw [AddSubgroup.mem_comap,pre_plant]
      exact hx.shield_plant _ (o.comp p))

/-- The rule preserves palette. -/
def Protected (r : Rule hx.atl hx.atl) : Prop :=
  ∀ ⦃a⦄ ha, r.put (a:=a) ha ∈ hx.shield _

/-- Respects palette on all global points. -/
def Guarded (f : hx.atl ⟶ hx.atl) : Prop :=
  ∀ ⦃R⦄ ⦃x : hx.atl.G R⦄, x ∈ hx.shield R → act f x ∈ hx.shield R

lemma guarded_iff (f) : hx.Guarded f ↔ hx.Protected (rule f) := by
  refine ⟨fun h a ha => by rw [rule_put]; exact h (hx.shield_plant _ (hx.wide_over.E ha).id),
    fun h R x p => hx.shield_induction p ((hx.shield R).comap (act f))
      ((hx.shield_closed R).preimage (continuous_act _)) ?_⟩
  intro a ha w o
  have e := hx.shield_pre (h ha) o
  rw [rule_put,pre_act,pre_plant,Category.comp_id] at e
  exact e

namespace Guarded

lemma id : hx.Guarded (𝟙 _) := fun _ _ p => by rwa [act_id]

lemma zero : hx.Guarded 0 := fun _ _ _ => by rw [act_zero]; exact AddSubgroup.zero_mem _

variable {hx} {f g : hx.atl ⟶ hx.atl}

lemma comp (a : hx.Guarded f) (b : hx.Guarded g) : hx.Guarded (f ≫ g) :=
  fun _ _ p => by rw [act_comp]; exact b (a p)

lemma sub (a : hx.Guarded f) (b : hx.Guarded g) : hx.Guarded (f-g) :=
  fun _ _ p => by rw [act_sub]; exact AddSubgroup.sub_mem _ (a p) (b p)

end Guarded

local notation "Core" => RCat.core C.tame Regime.L

private def cores (S : Raw C.R.A) : AddSubgroup (R ⟶ S) where
  carrier := {f | f.over (C.inBlock (X.axes C))}
  zero_mem' := .zero
  add_mem' := fun h k => .add h k
  neg_mem' := fun h => .neg h

private def lit : (R ⟶ S) →+ Point R ((Core).obj S) where
  toFun f := Point.of ((Core).map f)
  map_zero' := by rw [Functor.map_zero,map_zero]
  map_add' _ _ := by rw [Functor.map_add,map_add]

private def port (X : Ribbon) (S : Raw C.R.A) : AddSubgroup (Point R ((Core).obj S)) :=
  ((cores (X:=X) S).map lit).topologicalClosure

private lemma lit_mem {f : R ⟶ S} : Point.of ((Core).map f) ∈ port X S ↔
    f.over (C.inBlock (X.axes C)) := by
  refine ⟨fun m => ?_, fun h => AddSubgroup.le_topologicalClosure _ ⟨_,h,rfl⟩⟩
  obtain ⟨u,hu,t⟩ := mem_closure_iff_seq_limit.mp m
  choose g p e using hu
  have a : C.R.rankA.TendsRaw g atTop f := by
    have z := ((Point.continuous_total
      ⟨1,fun _ => Int.zero_lt_one⟩).tendsto 0).comp
      (tendsto_sub_nhds_zero_iff.mpr t)
    rw [Point.total_zero] at z
    refine z.congr (fun i => ?_)
    change Point.total (u i - Point.of _) = _
    rw [← e i]
    change Point.total (Point.of _ - Point.of _) = _
    rw [← map_sub, ← Functor.map_sub, Point.total_of_core]
    exact (C.R.rankA_raw _).symm
  exact a.over (C.R.palette_closed _) p

private lemma tones :
    Frame.Tame (Raw.supportSys (C.inBlock (X.axes C))) Place.sizeR (0 : Unit → ℝ)
      (fun _ => hx.atl.frame) :=
  hx.frame_over.tame

variable (v : Place ℚ)

private lemma row {x : hx.atl.G R} (h : x ∈ hx.shield R) (j : ℤ) :
    Point.post ((hx.atl.LA v).πCore j) (localAt v x) ∈ port X _ := by
  refine hx.shield_induction h ((port X _).comap ((Point.post _).comp (localAt v)))
    (AddSubgroup.isClosed_topologicalClosure _ |>.preimage
      ((Point.continuous_post _).comp (continuous_localAt _))) ?_
  intro a ha w o
  rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,localAt_plant,Point.post_of,
    Category.assoc,core_output,← Functor.map_comp,lit_mem]
  exact o.comp (hx.tones.coords.expand_entry (v:=fun _ => v)
    (.const ..) (.const ..) (fun _ => ha) (fun _ => j) (.const ..) ())

private lemma approach (i l : ℤ) :
    ∃ x ∈ hx.shield _,
      Point.rate l (localAt v x - Point.of ((hx.atl.LA v).ιCore i)) = 0 := by
  let t := LiftBump.build hx.atl.wide.ceil v i l
  have s : LiftBump.Small Place.sizeR (0 : Unit → ℝ) (fun _ => t) :=
    .build (.const ..) (.const ..) (.const ..) (.const ..)
  refine ⟨_, hx.shield_plant _ ?_,
    hx.atl.rate_pin v i l t.hb t.kl.le (t.split hx.atl.frame le_rfl).right⟩
  have b := hx.tones.coords.band (v:=fun _ => v) (.const ..)
  exact .comp
    ((b.proj (k:=fun _ => i) (l:=fun _ => l) (.const ..) (.const ..)).get
      (fun _ => ()) (fun _ => i) (.const ..) (.const ..) ())
    ((s.split hx.tones (fun _ => le_rfl)).s ())

variable {hx}

lemma Guarded.entry {f : hx.atl ⟶ hx.atl} (g : hx.Guarded f) (j i : ℤ) :
    (f.localMap v j i).over (C.inBlock (X.axes C)) := by
  rw [← lit_mem, ← sandwich, ← Point.post_of,Point.post_comp]
  choose x h z using hx.approach v i
  have t : Tendsto (fun l => localAt v (x l)) atTop (𝓝 (Point.of ((hx.atl.LA v).ιCore i))) := by
    rw [← tendsto_sub_nhds_zero_iff,Point.tendsto_zero]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with l e
    exact (Point.rate_nonneg ..).antisymm ((Point.rate_mono _ e).trans (z l).le)
  exact (AddSubgroup.isClosed_topologicalClosure _).mem_of_tendsto
    (((Point.continuous_post _).tendsto _).comp (((Point.continuous_post _).tendsto _).comp t))
    (.of_forall fun l => by
      simp only [Function.comp_apply, ← localAt_act]; exact hx.row v (g (h l)) j)

lemma Guarded.band {f : hx.atl ⟶ hx.atl} (g : hx.Guarded f)
    (hv : v ≠ .infinite ()) {d : ℝ} (hd : (f.localMap v).mat.Drop d) :
    (f.finiteMap v hv).Over (C.inBlock (X.axes C)) := by
  have b := hx.tones.coords.band (v:=fun _ => v) (.const ..)
  have h := (hx.frame_over.band v).tame (u:=(0 : Unit → ℝ))
  refine .of_test (Band.MapTest.of_laurent ⟨b.LA, b.LA, fun e => ?_, ?_⟩ b.here b.here h h)
  · have k := g.entry v e.y e.x
    rw [f.match_local v hv] at k
    exact k
  · rw [f.match_local v hv] at hd
    exact .of_drop (.const ..) (fun _ => hd)

lemma Guarded.strict {f : hx.atl ⟶ hx.atl} (g : hx.Guarded f)
    (hv : v ≠ .infinite ()) (h : (f.finiteMap v hv).Fits 1) :
    (f.finiteMap v hv).Over (C.inBlock (X.axes C)) :=
  g.band v hv (d:=0) (by rw [f.match_local v hv]; exact h.laurent_drop ..)

end Valid
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
