module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.WinMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LatPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.PlacePair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor

/-!
# Specialization through passage: existence proofs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


variable [GoodModelAPI] {v : ∀ i, (R i).Place}

namespace PlaceBridge

/-- Strip specializations are paired. -/
private theorem strip {w : S.Place} {br : PlaceBridge p v w} {z t}
    (e : br.Spec z t)
    {q : Bridge p A B} {X Y} (h : q.Cut X Y) (a b) :
    br.LatPair q (fun i => (z i).strip a b (A i) (X i)) (t.strip a b B Y) := by
  unfold Specialization.strip
  rw [← e q h]
  exact br.grow ..

variable {l : ALim U R s} {w : T.Place} (br : PlaceBridge l.pass v w)
  (z : ∀ i, Specialization (v i)) [∀ i, (z i).Good]
  {B D : T.Bundle} {C : ∀ i, (R i).Bundle}
  {q : Bridge l.pass A B} {r : Bridge l.pass C D} {a b : ℝ}

private def winSp (a b) (q : Bridge l.pass A B) (X : ∀ i, (A i).Cut) :=
  br.win q a b (fun i => (z i).sp a b (A i) (X i))

private theorem winSp_len {X Y} (h : q.Cut X Y) (a b) :
    w.len (br.winSp z a b q X).obj = width a b * T.rank Y.obj := by
  refine tendsto_nhds_unique (br.tendsto_len_win ..) ?_
  simp only [Specialization.len_sp]
  exact h.tendsto_rk.const_mul _


private theorem winSp_eq {C} {r : Bridge l.pass C B}
    {X Y Z} (h : q.Cut X Y) (k : r.Cut Z Y)
    (le : br.winSp z a b q X ≤ br.winSp z a b r Z) :
    br.winSp z a b q X = br.winSp z a b r Z :=
  eq_of_le_of_rk_ge le (div_le_div_iff_of_pos_right w.weight_pos |>.mp
    ((br.winSp_len z k a b).le.trans (br.winSp_len z h a b).ge))

private theorem winSp_push_aux {X Y Z P} (h : q.Cut X Y) (k : r.Cut Z P)
    (f : ∀ i, Mor (A i).obj (C i).obj) (hf : (B.map D (q.mor r f)).push Y ≤ P) (a b) :
    ((w.reduce a b).map (q.mor r f)).push (br.winSp z a b q X) ≤ br.winSp z a b r Z := by
  have k' := ((q.GenMor_mor r f).push h).sup k
  rw [sup_eq_right.mpr hf] at k'
  rw [br.winSp_eq z k k' (br.win_mono r (.of_forall fun i =>
    (z i).sp_mono _ _ _ le_sup_right)), ← br.mor_reduce, winSp, ← br.win_push]
  exact br.win_mono r (.of_forall fun i => (z i).push_sp_le _ _ _ _ _ le_sup_left)

private theorem winSp_push {X Y Z P} (h : q.Cut X Y) (k : r.Cut Z P)
    (f : Mor B.obj D.obj) (hf : (B.map D f).push Y ≤ P) (a b) :
    ((w.reduce a b).map f).push (br.winSp z a b q X) ≤ br.winSp z a b r Z := by
  obtain ⟨E,t,g,g',hg,rfl⟩ := q.lift_mor r f
  obtain ⟨Z',h'⟩ := t.exists_Cut Y
  have e := br.winSp_push_aux z h' h g (by simp [hg]) a b
  rw [hg, AF.map_aid, Mor.aid_push] at e
  rw [← br.winSp_eq z h' h e]
  exact br.winSp_push_aux z h' k g' hf ..

private theorem choose_sp : ∃ t : Specialization w, br.Spec z t := by
  choose A w using l.exists_bridge
  let q B := (w B).some
  choose X h using fun B Y => (q B).exists_Cut Y
  refine ⟨⟨fun a b B Y => br.winSp z a b (q B) (X B Y)⟩, ?_⟩
  intro C D r Z P k a b
  refine br.winSp_eq z k (h D P) ?_
  simpa using br.winSp_push z k (h D P) (aid _) (by simp) a b

open Place

theorem exists_spec : ∃ t : Specialization w, t.Good ∧ br.Spec z t := by
  obtain ⟨t,e⟩ := br.choose_sp z
  refine ⟨t, ⟨?_, ?_, ?_, ?_, ?_⟩, e⟩
  · intro a b B Y
    obtain ⟨A,⟨q⟩⟩ := l.exists_bridge B
    obtain ⟨X,h⟩ := q.exists_Cut Y
    rw [← e q h]
    exact br.winSp_len z h a b
  · intro a b B D Y P f hf
    obtain ⟨A,⟨q⟩⟩ := l.exists_bridge B
    obtain ⟨C,⟨r⟩⟩ := l.exists_bridge D
    obtain ⟨X,h⟩ := q.exists_Cut Y
    obtain ⟨Z,k⟩ := r.exists_Cut P
    rw [← e q h, ← e r k]
    exact br.winSp_push z h k f hf a b
  · intro a b c hab hbc B Y
    obtain ⟨A,⟨q⟩⟩ := l.exists_bridge B
    obtain ⟨X,h⟩ := q.exists_Cut Y
    unfold Specialization.star
    rw [← e q h, ← e q h, ← Mor.seq_pull, ← w.proj_slide le_rfl hbc, Mor.seq_pull,
      ← br.win_pull_slide]
    simp only [Specialization.slide_prefix_pull_sp _ hab hbc]
  · intro a b c hab hbc B Y
    obtain ⟨A,⟨q⟩⟩ := l.exists_bridge B
    obtain ⟨X,h⟩ := q.exists_Cut Y
    unfold Specialization.star
    rw [← e q h, ← e q h, (w.proj_exact hbc _).range, ← Mor.pull_push]
    congr 1
    rw [← w.proj_slide_suffix hab, Mor.seq_push, (w.proj_epic _ _ _).push_pull,
      ← br.win_push_slide]
    simp only [Specialization.slide_suffix_push_sp _ hab hbc]
  · intro b d h hh B D Y P i hi
    obtain ⟨A,⟨q⟩⟩ := l.exists_bridge B
    obtain ⟨C,⟨r⟩⟩ := l.exists_bridge D
    obtain ⟨X,hx⟩ := q.exists_Cut Y
    obtain ⟨Z,k⟩ := r.exists_Cut P
    have le := ((strip e hx (b-h) b).tensor (strip e k (d-h) d)).mono
      (strip e (hx.tensor k) (b+d-h) (b+d))
      (.of_forall fun j => (z j).strip_tensor_strip _ _ _ _ _ _ _)
    have h₁ := t.strip_upper (b-h) b B Y
    have h₂ := t.strip_upper (d-h) d D P
    rw [← Lat.part_le_part (Lat.tensor_upper h₁ h₂) (t.strip_upper _ _ _ _),
      Lat.part_tensor h₁ h₂ i hi] at le
    simp only [Specialization.part_strip] at le
    exact le

end PlaceBridge

namespace PlaceBridge

theorem win_sp_of_tight {w : S.Place} (br : PlaceBridge p v w)
    (z : ∀ i, Specialization (v i)) [∀ i, (z i).Good]
    (t : Specialization w) [t.Good]
    (q : Bridge p A B) {X Y} (h : q.Cut X Y) (ht : Tight U A X) (a b : ℝ) :
    br.win q a b (fun i => (z i).sp a b (A i) (X i)) = t.sp a b B Y := by
  obtain ⟨u,⟨br₀⟩⟩ := paired p.core.pass v w.weight_pos br.weight
  obtain ⟨t₀,_,ht₀⟩ := br₀.exists_spec z
  let d : Reindexing (.id U) p.core.pass p p.outMap :=
    p.core.alongMap _ p.strong p.reg
  have e := (d.place_iff br₀).mp ⟨br⟩
  let D := p.core.pass.lim q.ui
  let r : Bridge _ _ D := p.core.pass.bridge q.ui
  let i := (d.bridge r).comp q
  obtain ⟨Z,hz⟩ := r.exists_Cut_of_tight ht
  have k : ((d.bridge r).via i).Cut X (p.outMap.subCmp D B i Z) :=
    (d.cut r hz).via i
  have e' : (d.bridge r).via i = q := Bridge.via_comp _ _
  rw [e'] at k
  rw [h.unique k, p.outMap.dilates.sp_subCmp t₀ t (p.outMap.reduceAI e a b)
    D B i (hz.visible_iff.mpr ht)]
  conv => lhs; rw [← e', win_via]
  have u' := d.win br₀ br e r a b (fun i => (z i).sp a b (A i) (X i))
  rw [ht₀ r hz] at u'
  refine (congrArg _ u').trans ?_
  rw [AF.subVia, AF.subVia, IsoA.trans_hom, Mor.seq_push]

  rfl

theorem spec_of_dense [IsDense p.T] {w : S.Place} (br : PlaceBridge p v w)
    (z : ∀ i, Specialization (v i)) [∀ i, (z i).Good]
    (t : Specialization w) [t.Good] : br.Spec z t := by
  intro A B q X Y h
  exact br.win_sp_of_tight z t q h h.tight

end PlaceBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
