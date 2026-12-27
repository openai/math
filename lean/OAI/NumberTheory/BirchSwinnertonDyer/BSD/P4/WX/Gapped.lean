module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Trial.Trial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OverG

/-!
# Arithmetic separation with a positive gap

Removes both the auxiliary bead and its auxiliary support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX
open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep LegTwist

variable {C : Context} {W V : WX C}

private lemma iso_enlarge_two {R : Type*} [Ring R] {I : Type}
    {L : Plot R} {b : Budget I} {S T U : I → Subring R}
    {x y : VP L b S} (f : x ⟶ y) (ht : S ≤ T) (hu : S ≤ U)
    (e : ∀ i, T i ⊓ U i ≤ S i) (h : IsIso ((VP.enlarge ht).map f))
    (g : IsIso ((VP.enlarge hu).map f)) : IsIso f := by
  obtain ⟨⟨p,l,r⟩⟩ := h
  obtain ⟨⟨q,l',_⟩⟩ := g
  have hl i : f.raw i ≫ p.raw i = 𝟙 _ := congrArg (·.raw i) l
  have hr i : p.raw i ≫ f.raw i = 𝟙 _ := congrArg (·.raw i) r
  have hl' i : f.raw i ≫ q.raw i = 𝟙 _ := congrArg (·.raw i) l'
  refine ⟨⟨p.raw, ?_, p.good⟩, VP.Hom.ext hl, VP.Hom.ext hr⟩
  intro i
  have ht := p.over i
  have hu := q.over i
  have eq : p.raw i = q.raw i := by
    erw [← Category.comp_id (p.raw i), ← hl' i, ← Category.assoc, hr, Category.id_comp]
  change ((q.raw i : y.raw i ⟶ x.raw i).over (U i)) at hu
  rw [← eq] at hu
  exact fun a c => e i ⟨ht a c, hu a c⟩

lemma live_rat_inter (C : Context) (s t : Set ℝ) :
    (Glass.rat C.R).live (s ∩ t) = (Glass.rat C.R).live s ⊓ (Glass.rat C.R).live t := by
  change (C.R.aqSupport (physical _)).toSubring = _
  rw [physical_inter, C.R.aqSupport_inter]
  rfl

variable {w : W.α → Wrd W.I} {A B : Band W.b} {i : W.I}
variable (hw : W.Valid w) (hg : A.Gap B (mesh W.b))
include hw hg

open Trial in
private lemma small_gap (hs : ∀ j, (W.support j).Countable) :
    BandUnit W (.rat _) w i A B := by
  apply unit_high (leg_blank hw W.loose_rat _ _).pm
  refine Filter.Eventually.of_forall ?_
  intro d x y f k
  have h (P : W.α → Pool C) (hp : ∀ j, Disjoint (W.support j) (P j).supp) :
      IsIso ((widen P (.rat _)).map f) := by
    let kit := Pool.Thin.firstKit C (Bead.octave 0)
    obtain ⟨dsc⟩ := descends P hp A.light (.rat _) kit kit.armedAQ
    let s := enlarge W
    have hg' : (s.band A).Gap (s.band B) (mesh (grow W).b) := fun j => hg j.1
    exact dsc.iso _ ((trial P hp).gap_bead (s.valid hw) hg'
      (BandTicket.step hw s W.loose_rat (grow W).loose_rat k) _ _)
  choose P hp using fun j => Pool.exists_disjoint (C := C) (hs j)
  choose Q hq using fun j => Pool.exists_disjoint (C := C) ((hs j).union (P j).countable_supp)
  refine iso_enlarge_two f _ _ ?_ (h P (fun j => (hp j).symm))
    (h Q (fun j => (hq j).symm.mono_left Set.subset_union_left))
  intro j
  rw [← live_rat_inter]
  apply Support.mono
  rintro a ⟨ha,ha'|ha'⟩
  · exact ha'
  · exact (Set.disjoint_left.mp (hq j) ha' ha).elim

omit hw hg

abbrev petite (W : WX C) : WX C :=
  { W with
    B j := {
      k := W.k j
      s := ⋃ r, C.model.pool (W.k j r)
      mem r := Set.mem_iUnion.mpr ⟨r,C.model.mem_pool _⟩ }
    allows j := ⟨(W.allows j).mem, fun r => Set.subset_iUnion (fun r => C.model.pool (W.k j r)) r⟩ }

abbrev widenStep (W : WX C) : W.petite.Step W where
  r j := j
  e := .refl _
  linLe := .rfl
  sub j := ⟨Set.iUnion_subset (W.allows j).pool, fun _ => rfl⟩

lemma petite_support (W : WX C) (j) : (W.petite.support j).Countable :=
  Set.countable_iUnion fun _ => C.model.countable_pool _

include hw in
lemma petite_valid : W.petite.Valid w := ModelPlan.Valid.replace_block hw W.petite.allows

lemma widen_tm (W : WX C) : W.widenStep.tm = .id _ :=
  Step.refl_tm (W := W)

lemma widen_word (w : W.α → Wrd W.I) : W.widenStep.word w = w :=
  funext fun _ => WW.reaxis_id _

private lemma iso_square {D E : Type*} [Category* D] [Category* E]
    {F : D ⥤ E} {x y} {f : x ⟶ y} {u v} {g : u ⟶ v}
    {i : F.obj x ≅ u} {j : F.obj y ≅ v}
    (h : F.map f ≫ j.hom = i.hom ≫ g) (hf : IsIso f) : IsIso g := by
  rw [← isIso_comp_left_iff i.hom, ← h]; infer_instance

private lemma unit_widen {D : Type*} [Category* D] [Abelian D] {X : Sh W.I W.T D}
    {Y : Sh W.I W.T (Obj (W.vpG (.rat _)))}
    {p : Cut W.T} {τ : TMap W.T W.T}
    {F : D ⥤ Obj (W.vpG (.rat _))}
    (t : Txn F τ X Y) (e : τ = .id _) (hx : UnitCut X p) (hy : IsPMat W.rays Y) :
    UnitCut Y p := by
  subst τ
  refine unit_high hy (Filter.Eventually.of_forall fun d _ _ _ k => k.iso_iff.mpr ?_)
  exact iso_square (t.naturality (show d-p.val ≤ d from sub_le_self d p.property))
    ((hx.map _).inc_iso d)

include hw hg

/-- Positive-gap separation. -/
lemma gapped : BandUnit W (.rat _) w i A B := by
  have hu : BandUnit W.petite (.rat _) w i A B :=
    small_gap (petite_valid hw) hg W.petite_support
  have hb := leg_blank hw W.loose_rat i A.cut
  have t := W.widenStep.slotTxnG
    (leg_blank (petite_valid hw) W.petite.loose_rat i A.cut) hb
    ⟨widen_word w, .of_eq (congrArg (fun p => [p]) (W.widenStep.tm_band ..))⟩
  exact unit_widen t W.widen_tm hu hb.pm

omit hg

/-- Rational separation reduces to the short-span case, by trimming
each band once at mesh scale. -/
lemma rat_of_short
    (short : ∀ {A B : Band W.b}, Apart A.cut B.cut → Span (Real.log 2) A.cut B.cut →
      BandUnit W (.rat _) w i A B)
    (h : Apart A.cut B.cut) : BandUnit W (.rat _) w i A B := by
  obtain ⟨J,K,e,gk,tk,_⟩ := trim A B h (mesh _) (fun _ => (mesh_pos _).le)
  have ak := h.mono (show K.cut ≤ A.cut by rw [← e]; exact le_add_of_nonneg_left J.cut.property)
    le_rfl
  have add (p q : LC W.b) : (legCut i (p+q) : Cut W.T) = legCut i p + legCut i q :=
    Subtype.ext (map_add (oneLeg i) _ _)
  unfold BandUnit legSlot
  rw [← e, add]
  refine .slot_add (W.loose_rat.reg_leg hw _ _) (gapped hw gk) ?_
  obtain ⟨L,M,eq,gl,sp⟩ := trim_span ak tk
  have am := ak.mono le_rfl (show M.cut ≤ B.cut by rw [← eq]; exact le_add_of_nonneg_left L.cut.property)
  rw [← eq, add]
  exact UnitCut.add (gapped hw gl) (short am sp)

lemma rat_of_clear (h : BandUnit W (.clear _) w i A B) :
    BandUnit W (.rat _) w i A B :=
  unit_widen ((W.legTray w i A.cut).pushSlot (.rat _)) rfl h
    (leg_blank hw W.loose_rat _ _).pm

end BSD.P4.WX

/-! ## Repeating indices without budget change -/

namespace BSD.P4.WX
open P2 SharedCat LegTwist Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} (W : WX C) {β : Type} (r : β → W.α)


lemma spreadOut_high :
    Tendsto (W.spreadOutStep r).tm W.rays.high (W.spreadOut r).rays.high := by
  let V := W.spreadOut r
  let f : Ctrl W.b.u ℝ →+o Ctrl V.b.u ℝ :=
    Ctrl.reindexOrderHom r (Lin.refl _)
  have high : Tendsto f atTop atTop := by
    refine f.monotone'.tendsto_atTop_atTop fun b => ?_
    obtain ⟨A, hA, h⟩ := ExpLin.bound b.controlled
    have lin := ((Lin.const _ 1).add (Lin.refl W.b.u).abs).const_mul A
    exact ⟨⟨_,lin.exp⟩, fun j => (le_abs_self _).trans (h j)⟩
  let s := W.spreadOutStep r
  have hb (c : Chart W.I) (x) :
      s.tm.lin (W.rays.bump c x) = V.rays.bump c (f x) := by
    rw [RayData.bump_eq, RayData.bump_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ =>
      s.tm_unary i ((atlas (Ctrl W.b.u Pole)).ray b x)
  intro a ha
  refine W.rays.eventually_high.mpr fun d c => ?_
  refine (high.eventually (V.rays.eventually_high.mp ha (s.tm d) c)).mono fun x hx => ?_
  change s.tm (d + _) ∈ a
  rw [s.tm.add, hb]
  exact hx

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
