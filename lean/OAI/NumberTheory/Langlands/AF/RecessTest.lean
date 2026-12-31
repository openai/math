module

public import OAI.NumberTheory.Langlands.Length.WindowRank
public import OAI.NumberTheory.Langlands.LocalGeneric
import OAI.NumberTheory.Langlands.Divisible
import OAI.NumberTheory.Langlands.LocalOp
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.AF.LiftsBoth.RoofImage
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# Obtaining the generic fiber from an auxiliary recession category

As in calculus:generic we use an auxiliary exact realization at recession,
though simpler here (ranked abelian; no depth, evaluations or tensors needed).
Gray box: an additive functor passing just one family of rank tests.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac Topology
open Filter

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  {A B X : FB C}

variable {D : Ac.{u}} [Abel D] [Measured D] {F : AF (FB C) D}

/-- The auxiliary realization sees ranks on very long windows. -/
@[expose] public def AF.RecessTest (F : AF (FB C) D) : Prop :=
  ∀ {A B} (f : Mor A B), (len D).rk (F.map f) = (len C).winTop f

namespace AF.RecessTest

variable (h : F.RecessTest)
include h

theorem tends (f : Mor A B) :
    Tendsto ((len C).wr f) atTop (𝓝 ((len D).rk (F.map f))) := by
  rw [h f]
  exact (len C).tendsto_winTop _

theorem const (f : Mor A B) (X : FB C)
    (e : ∀ d, (len C).rk ((win d).map f) = len C (win d X)) :
    (len D).rk (F.map f) = len C (win 1 X) := by
  refine tendsto_nhds_unique (h.tends f) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [Length.wr,e,(len C).win_eq X d,max_eq_left hd.le,mul_div_cancel_left₀ _ hd.ne']

theorem len_map (X : FB C) : len D (F X) = len C (win 1 X) := by
  simpa using h.const (aid X) X (by simp)

theorem mono {f : Mor A B} (hf : f.StrictMono) : (F.map f).Monic :=
  (len_faithful D).monic_of_rk
    ((h.const f A fun d => (len C).rk_monic (hf d)).trans (h.len_map _).symm)

theorem epi {f : Mor A B} (hf : f.StrictEpi) : (F.map f).Epic :=
  (len_faithful D).epic_of_rk
    ((h.const f B fun d => (len C).rk_epic (hf d)).trans (h.len_map _).symm)

theorem short {f : Mor A B} {g : Mor B X} (s : StrictShort f g) :
    ShortExactA (F.map f) (F.map g) := by
  have hm := h.mono (fun d => (s d).monic)
  have he := h.epi (fun d => (s d).epic)
  refine ⟨hm,(len_faithful D).exact_of_rk_add ?_ ?_,he⟩
  · rw [← F.map_seq]
    have ez : f ≫ₐ g = 0 := FB.ext fun d => by
      rw [map_seq,map_zero]
      exact (s d).exact.seq_eq_zero
    rw [ez,map_zero]
  rw [(len D).rk_monic hm,(len D).rk_epic he,h.len_map,h.len_map,h.len_map]
  exact ((len C).add (s 1)).symm

theorem faithful : F.Faithful := by
  intro A B f g e
  rw [← sub_eq_zero]
  have he := h.tends (f-g)
  rw [map_sub,e,sub_self,Length.rk_zero] at he
  refine FB.ext fun d => ?_
  rw [map_zero]
  refine (len_faithful C).rk_eq_zero.mp ?_
  rcases le_or_gt d 0 with hd|hd
  · exact (len C).rk_win_nonpos _ hd
  have hz := ge_of_tendsto he ((eventually_ge_atTop d).mono fun _ h' => (len C).mono_wr _ h')
  rw [Length.wr, div_le_iff₀ hd,zero_mul] at hz
  exact hz.antisymm ((len C).rk_nonneg _)

variable [LengthComplete C]

omit h in
private theorem ker_aux (f : Mor A B) : ∃ (S : ∀ d, Sb (win d A)), Saturated S ∧
    (∀ d, S d ≤ ((win d).map f).ker) ∧
    rk (S 1) + (len C).winTop f = len C (win 1 A) := by
  let P : RaySub A := ⟨_,pull_up_ker f⟩
  refine ⟨_, P.saturated, P.divisible_le,
    tendsto_nhds_unique (P.tendsto_normalized.add ((len C).tendsto_winTop f))
      (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [← add_div,Sb.rk_eq]
  rw [show P.sub d = _ from rfl,(len C).ker_add_rk,
    (len C).win_eq A d,max_eq_left hd.le,mul_div_cancel_left₀ _ hd.ne']

theorem ker_lift (f : Mor A B) :
    ∃ (K : FB C) (i : Mor K A), (F.map i).Monic ∧ ExactA (F.map i) (F.map f) := by
  obtain ⟨S,H,e,k⟩ := ker_aux f
  have hm := h.mono (fun d => (H.short d).monic)
  refine ⟨_,_,hm,(len_faithful D).exact_of_rk_add ?_ ?_⟩
  · have ez : H.incl ≫ₐ f = 0 := FB.ext fun d => by
      rw [map_seq,map_zero,H.win_incl]
      exact Mor.ext fun x => by
        rw [Mor.seq_apply,Mor.zero_apply]
        exact e d ((S d).incl_mem _)
    rw [← map_seq,ez,map_zero]
  rw [(len D).rk_monic hm,h.len_map,h.len_map,h f]
  exact k

omit h in
-- Nested opposite objects
set_option backward.isDefEq.respectTransparency false in
private theorem range_aux (f : Mor A B) : ∃ (S : ∀ d, Sb (win d B)), Saturated S ∧
    (∀ d, ((win d).map f).range ≤ S d) ∧
    (len C).winTop f + len C (S 1).quot = len C (win 1 B) := by
  let g := FB.onOp.map f.op
  obtain ⟨T,H,e,w⟩ := ker_aux g
  let S : ∀ d, Sb (win d B) := fun d => (T d).unop
  have hS d : (S d).op = T d := Sb.op_unop _
  refine ⟨S, ⟨?_,?_⟩,?_,?_⟩
  · intro d m k
    rw [← Sb.op_inj,Sb.op_pull,hS,hS]
    exact H.push_down _
  · intro d m k
    rw [← Sb.op_inj,Sb.op_push,hS,hS,← up_onOp]
    exact H.pull_up _
  · intro d
    rw [← Sb.op_le_op,hS,Sb.op_range]
    exact e d
  · have hg : (len C.op).winTop g = (len C).winTop f := by
      unfold Length.winTop
      exact iSup_congr fun d => congrArg (· / d) (len_rk_op _)
    rw [add_comm, ← (len C).sb_op_eq,hS,← hg]
    exact w

theorem range_lift (f : Mor A B) :
    ∃ (L Q : FB C) (i : Mor L B) (p : Mor B Q),
      StrictShort i p ∧ ExactA (F.map f) (F.map p) := by
  obtain ⟨S,H,e,w⟩ := range_aux f
  refine ⟨_,_,_,_,H.short,(len_faithful D).exact_of_rk_add ?_ ?_⟩
  · have ez : f ≫ₐ H.proj = 0 := FB.ext fun d => by
      rw [map_seq,map_zero,H.win_proj]
      exact Mor.ext fun x => by
        rw [Mor.seq_apply,Mor.zero_apply,Sb.proj_eq_zero]
        exact e d ⟨_,rfl⟩
    rw [← map_seq,ez,map_zero]
  rw [(len D).rk_epic (h.epi (fun d => (H.short d).epic)),h.len_map,h.len_map,h f]
  exact w

theorem liftsBoth : F.LiftsBoth where
  ker := h.ker_lift
  coker f := by
    obtain ⟨_,_,_,_,s,e⟩ := h.range_lift f
    exact ⟨_,_,h.epi (fun d => (s d).epic),e⟩

omit h [Measured D] [Measured C] [LengthComplete C] in
private theorem range_cut (k : F.LiftsBoth) (S : Sb (k.data.F B)) :
    ∃ (W : FB C) (f : Mor W B), (k.data.F.map f).range = S := by
  obtain ⟨W,s,f,hs,e⟩ := k.incl_roof S.incl
  refine ⟨W,f,?_⟩
  have eqn : k.data.F.map s ≫ₐ S.incl = k.data.F.map f := by
    apply k.incl_faithful
    erw [map_seq]
    exact e
  have ep : (k.data.F.map s).Epic := hs.epic
  erw [← eqn,ep.range_seq]
  exact S.range_incl

public theorem nonempty_seed : Nonempty (GenericSeedData C) := by
  let k := h.liftsBoth
  let : Measured k.data.cat := {
    len := (len D).precomp k.incl_exact
    faithful := by
      intro Y hy
      apply k.incl_faithful
      rw [map_aid,map_zero]
      exact len_faithful D _ hy }
  have r : k.data.F.RecessTest := by
    intro A B f
    exact ((len D).precomp_rk k.incl_exact _).trans (h f)
  refine ⟨{ d := k.data
            faithful := fun h => r.faithful h
            strict_short := r.short
            strict_mono := r.mono
            strict_epi := r.epi
            lift_cut := ?_
            len_obj := r.len_map
            tends := r.tends }⟩
  intro B S
  obtain ⟨W,f,hf⟩ := range_cut k S
  obtain ⟨L,Q,i,p,s,e⟩ := r.range_lift f
  exact ⟨L,Q,i,p,s,by rw [(r.short s).exact.range,← e.range,hf]⟩

end AF.RecessTest
end OAI.NumberTheory.Langlands
