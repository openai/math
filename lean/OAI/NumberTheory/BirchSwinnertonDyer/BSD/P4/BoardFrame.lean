module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WBoard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Glaze

/-!
# Board slot geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat LegTwist
open scoped Classical Cut

variable {p : Nat.Primes}
variable {I : Type} {B : WBoard I} {i j r : I} {e : Cut Seam} {v : Place ℚ} {q : Cut Pole}

namespace WBoard

def assigned (B : WBoard I) : List I :=
  B.pins.map Prod.fst ++ B.edges.map Prod.fst

lemma child_mem (he : (i,r,e) ∈ B.edges) : i ∈ B.edges.map Prod.fst :=
  List.mem_map_of_mem he

lemma pin_mem_fst (hq : (r,v,q) ∈ B.pins) : r ∈ B.pins.map Prod.fst :=
  List.mem_map_of_mem hq

namespace WFAt
variable (h : B.WFAt p)
include h

lemma disj : List.Disjoint (B.pins.map Prod.fst) (B.edges.map Prod.fst) := by
  exact (List.nodup_append'.mp h.nodup).2.2

lemma spoke_unique (he : (i,r,e) ∈ B.edges) {f}
    (hf : (i,j,f) ∈ B.edges) : r = j ∧ e = f := by
  have hn := (List.nodup_append.mp h.nodup).2.1
  simpa using List.inj_on_of_nodup_map hn he hf rfl

lemma pin_unique (hq : (r,v,q) ∈ B.pins) {w q'}
    (hq' : (r,w,q') ∈ B.pins) : v = w ∧ q = q' := by
  have hn := (List.nodup_append.mp h.nodup).1
  simpa using List.inj_on_of_nodup_map hn hq hq' rfl

lemma rooted :
    LegTwist.Rooted true (fun s => P2.edge s.val) (B.scuts p) B.assigned := by
  obtain ⟨depth,hd⟩ := h.levels
  refine ⟨depth,h.nodup,?_⟩
  rw [assigned,scuts]
  apply List.rel_append
  all_goals simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same,
    Prod.forall]
  · intro r v q _
    rw [STw.ordPin_apply]
    exact .mark (.pin _)
  · intro i r e he
    exact .edge _ (hd he) (.seam _ (h.edge he))

lemma vertices {P : I → Prop}
    (free : ∀ i, i ∉ B.assigned → P i)
    (pin : ∀ i v q, (i,v,q) ∈ B.pins → P i)
    (step : ∀ i r e, (i,r,e) ∈ B.edges → P r → P i) (i : I) : P i := by
  obtain ⟨depth,hd⟩ := h.levels
  refine (measure depth).wf.induction i (fun i ih => ?_)
  by_cases hi : i ∈ B.assigned
  · rcases List.mem_append.mp hi with hp|he
    · obtain ⟨⟨_,_,_⟩,hq,rfl⟩ := List.mem_map.mp hp
      exact pin _ _ _ hq
    · obtain ⟨⟨_,_,_⟩,ha,rfl⟩ := List.mem_map.mp he
      exact step _ _ _ ha (ih _ (hd ha))
  · exact free i hi

end WFAt

end WBoard

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World]

namespace Sense
variable (S : Sense R p I) {ps : List (Cut (STw p I))}

private lemma regular_forest (h : LegTwist.Forest true (fun s => P2.edge s.val) ps) (x : Wrd I) :
    QSlot.Regular (S.X x) ps :=
  (S.isPMat x).toIsSheaf.regular ((S.flexEdge x).clean h)

lemma Impl.regular_board (h : B.WFAt p) (x : Wrd I) :
    QSlot.Regular (S.X x) (B.scuts p) :=
  regular_forest S h.rooted.forest x

lemma board_pin_killed (hq : (r,v,q) ∈ B.pins) :
    S.Killed (B.scuts p) (STw.ordPin p r q) :=
  S.killed (B.pin_mem p hq)

lemma board_edge_killed (he : (i,r,e) ∈ B.edges) :
    S.Killed (B.scuts p) (edgeCut i r e) :=
  S.killed (B.edge_mem p he)

lemma killed_pin_guard (hne : i ≠ j)
    (he : S.Killed ps (edgeCut i j e)) (hq : S.Killed ps (STw.ordPin p i q))
    {g : Cut Pole} (ht : costPin e.val q.val g.val) :
    S.Killed ps (STw.ordPin p j g) := by
  let T := (TMap.ofHom (ordinary (RefinedPole p))).cut
  have ht' : costPin e.val (T q).val (T g).val :=
    ⟨q.val,g.val,rfl,rfl,(Seam.costPin_pole ..).mp ht⟩
  rw [ordPin_base] at hq ⊢
  exact (S.killed_rule (.costPin hne ht')).res
    (S.restr_cons.mpr ⟨he, S.restr_cons.mpr ⟨hq, S.restr_nil _⟩⟩)

lemma acyclic_duration_leg (x : Wrd I) (i : I) (hv : v ≠ .finite (ratPlace p)) (s l) :
    SlotAcyclic (RΓ (S.X x)) [STw.ordPin p i (WKey.duration v s), legCut i l] := by
  rw [STw.ordPin_apply]
  refine (S.acyclic_leg_away x i l ?_).subperm (List.Perm.swap ..).subperm
  change (ordinary (RefinedPole p) (s.val • Pole.atBase v)).here = 0
  rw [RefinedPole.here_ordinary,RefinedPole.duration_smul]
  rw [← RefinedPole.duration_localPart]
  have : RefinedPole.localPart p (Pole.atBase v) = 0 := by
    ext a; rw [RefinedPole.localPart_apply]
    split
    · rename_i ha
      obtain ⟨w,hw,rfl⟩ := ha
      rw [Pole.atBase_inl,hw,ite_eq_right hv.symm,Pole.zero_apply]
    · rfl
  rw [this,map_zero,smul_zero]

private lemma slides_rule {a b c : Cut (SBase p I)}
    (x : Wrd I) (hr : FrameRule a b c)
    (ha : S.Killed ps (plainCut a)) :
    Sat.Slides (S.slot x ps) ((plainCut c).val - (plainCut b).val) (plainCut b) := by
  have hp : S.Restr [plainCut a] ps := by simpa
  have swap := List.Perm.swap (plainCut a : Cut (STw p I)) (plainCut b) []
  exact (Sat.Slides.of_killed (S.regular_rule x hr _ _ swap.subperm)
    ((S.killed_rule hr).res (S.restr swap.symm.subset) x)).descend (hp x)

lemma slides_guard (x : Wrd I) (hne : i ≠ j)
    (he : S.Killed ps (edgeCut i j e))
    {g : Cut Pole} (ht : costPin e.val q.val g.val) :
    Sat.Slides (S.slot x ps) (↑(STw.ordPin p j g) - ↑(STw.ordPin p i q)) (STw.ordPin p i q) := by
  let T := (TMap.ofHom (ordinary (RefinedPole p))).cut
  have ht' : costPin e.val (T q).val (T g).val :=
    ⟨q.val,g.val,rfl,rfl,(Seam.costPin_pole ..).mp ht⟩
  rw [ordPin_base,ordPin_base]
  exact S.slides_rule x (.costPin hne ht') he

private lemma reg_slides {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] {F : T ⥤ C} {a b : Cut T}
    (h : Sat.Slides F (↑b - ↑a) a) (hb : QSlot.Reg F b) : QSlot.Reg F a := by
  intro y
  suffices ∀ x : T, ∀ f : x ⟶ x + a, Mono (F.map f) by
    have hy := this (y - a)
    rw [sub_add_cancel] at hy
    exact hy _
  intro x f
  let g : x ⟶ x + b := homOfLE (le_add_of_nonneg_right b.2)
  have := hb.mono_map g le_rfl
  exact mono_of_mono_fac (h := F.map g) (h.factor le_rfl).symm

lemma reg_board_free_ordPin (h : B.WFAt p) (hi : i ∉ B.assigned) (x : Wrd I) (q) :
    QSlot.Reg (S.slot x (B.scuts p)) (STw.ordPin p i q) := by
  obtain ⟨_,ho⟩ := h.rooted
  rw [STw.ordPin_apply]
  exact (regular_forest S (ho.cons (.mark (.pin _)) hi).forest x).head

private lemma reg_board_fog (h : B.WFAt p) (x : Wrd I) (i : I) :
    ∀ t, QSlot.Reg (S.slot x (B.scuts p)) (STw.ordPin p i (WKey.duration (.finite (ratPlace p)) t)) := by
  revert i
  refine h.vertices ?_ ?_ ?_
  · exact fun _ hi _ => S.reg_board_free_ordPin h hi x _
  · intro i v q hq t
    obtain ⟨hv,s,hs⟩ := h.pin hq
    have ha : apart (WKey.duration v s).val (WKey.duration (.finite (ratPlace p)) t).val :=
      RefinesPole.apart_pinCut Pole hv s t
    exact S.reg_of_acyclic x (S.acyclic_ordPin_pair x i ha)
      ((S.board_pin_killed hq).mono ((STw.ordPin _ _).monotone' hs))
  · intro i r e he ih t
    obtain ⟨s,hs⟩ := RefinesPole.exists_costPin Pole _ (Seam.Capped.of_edge (h.edge he))
      (.finite (ratPlace p)) t
    exact reg_slides (S.slides_guard x (h.ne he) (S.board_edge_killed he) hs) (ih s)

omit [Finite I] [LinearOrder I] in
lemma ordPin_duration (i : I) (t : NNReal) :
    STw.ordPin p i (WKey.duration (.finite (ratPlace p)) t) = STw.width p i t := by
  apply Subtype.ext
  rw [STw.coe_width_ofTT, STw.ofTT_unary]
  rfl

lemma Impl.bright_board (h : B.WFAt p) : S.Bright (B.scuts p) := by
  intro x c hc
  induction hc with
  | zero => exact QSlot.reg_zero _
  | pin i t => exact reg_board_fog S h x i t
  | leg i l =>
    obtain ⟨t,ht⟩ := (S.moored_leg i l).exists_width
    rw [← ordPin_duration] at ht
    exact reg_slides
      ((Sat.Slides.of_killed (S.reg_leg x i l) (ht x)).qslot _)
      (reg_board_fog S h x i t)
  | add _ _ h k => exact h.add k
  | smaller _ hle h => exact h.of_le hle

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
