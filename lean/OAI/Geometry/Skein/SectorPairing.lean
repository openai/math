import Mathlib.RingTheory.Ideal.Int
import Mathlib.Topology.Homotopy.LocallyContractible
import OAI.Geometry.Skein.EnclosingCut
import OAI.Geometry.Skein.RelativeIsotopy
import OAI.Geometry.Skein.TubeEvaluation

/-!
Moving the angular cut identifies the sector pairing with the evaluation of a glued filling.
-/

namespace OAI.Geometry.Skein.Tube.SectorPairing

open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open scoped Matrix Classical ContDiff _root_.Topology _root_.Manifold
open Skein DiskReading CoreLoop BallSplitting SeparatingCut
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling Sector.Meridian
  Sector.Meridian.Arc Sector.Meridian.Transport
open EulerShift
noncomputable section

open SeparatingCut.Reparametrization CoreLoop.Localization

section Tick

private lemma exists_compression {lo hi a b l r : ℝ} (g : lo ≤ l) (k : l ≤ a)
    (q0 : r ≤ hi) (s : b ≤ r) (j : a < b)
    (t : lo = l ∨ l < a) (q : r = hi ∨ b < r) (K : Set ℝ)
    (u : IsCompact K) (f : K ⊆ Ioo lo hi) :
    ∃ u₀ v₀, ∃ (d : TimeChange u₀ v₀), (u₀ < v₀) ∧ (lo < u₀ ∧ v₀ < hi) ∧
      MapsTo d K (Icc l r) ∧ (∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, d y = y) := by

 have cover : ∃ x y : ℝ, x ∈ Ioo a b ∧ x < y ∧ y ∈ Ioo a b := by
   obtain ⟨x, n, m⟩ := exists_between j; obtain ⟨y, d, v⟩ := exists_between m; exact ⟨x, y, ⟨n, m⟩, d, d.trans' n, v⟩
 obtain ⟨x, y, tx, k', ty⟩ := cover
 rcases K.eq_empty_or_nonempty with e|e; subst K
 · exact ⟨x, y, TimeChange.refl x y, k', ⟨lt_of_le_of_lt (g.trans k) tx.1,
         lt_of_lt_of_le ty.2 (s.trans q0)⟩, mapsTo_empty _ _,
       fun _ _ => Eventually.of_forall fun _ => rfl⟩
 obtain ⟨x, S, ln⟩ := u.exists_isMinOn e continuousOn_id; obtain ⟨y, T, hn⟩ := u.exists_isMaxOn e continuousOn_id
 change ∀{z}, z ∈ K→ x ≤ z at ln
 change ∀{z}, z ∈ K→ z ≤ y at hn
 have lo_x : lo < x := (f S).1; have hi_y : y < hi := (f T).2; have lo_b := (g.trans k).trans_lt j; have a_h := j.trans_le (s.trans q0)
 obtain ⟨α, X₀, X₁⟩ := exists_between (lt_min lo_b lo_x); obtain ⟨β, Y₀, Y₁⟩ := exists_between (max_lt a_h hi_y)
 replace xh : α < x := lt_of_lt_of_le X₁ (min_le_right ..); have yh : y < β := lt_of_le_of_lt (le_max_right ..) Y₀; have hh : α < β := (xh.trans_le (ln T)).trans yh; have ah : a < β := lt_of_le_of_lt (le_max_left ..) Y₀; have bh : α < b := lt_of_lt_of_le X₁ (min_le_left ..)
 have L : ∃ d : TimeChange α β, l ≤ d x ∧ ∀ z ∈ Ici a, ∀ᶠ y in 𝓝 z, d y = y := by
   by_cases w : l ≤ x
   · exact ⟨TimeChange.refl _ _, w, fun _ _ => Eventually.of_forall fun _ => rfl⟩
   have a0 : l < a := t.resolve_left (fun p => w ((p ▸ lo_x).le))
   obtain ⟨c, m, h'⟩ :=
     TimeChange.move_one x l (show x ∈ Ioo α a from ⟨xh, (lt_of_not_ge w).trans a0⟩)
       ⟨xh.trans (lt_of_not_ge w), a0⟩
   use c.expand α β (Ioo_subset_Ioo le_rfl ah.le); exact ⟨m.ge, fun z t => c.supported z fun n => n.2.not_ge t⟩
 obtain ⟨d, L, R⟩ := L
 have P : ∃ d' : TimeChange α β, d' y ≤ r ∧ ∀ z ∈ Iic b, ∀ᶠ y in 𝓝 z, d' y = y := by
   by_cases h : y ≤ r
   · exact ⟨TimeChange.refl _ _, h, fun x _ => Eventually.of_forall fun _ => rfl⟩
   have m : b < r := q.resolve_left (fun k => h ((k.symm ▸ hi_y).le))
   obtain ⟨d, u, v⟩ :=
     TimeChange.move_one y r (show y ∈ Ioo b β from ⟨m.trans (lt_of_not_ge h), yh⟩)
       ⟨m, (lt_of_not_ge h).trans yh⟩
   exact ⟨d.expand _ _ (Ioo_subset_Ioo bh.le le_rfl), u.le,
       fun z t => d.supported z fun n => n.1.not_ge t⟩
 obtain ⟨d', B, D⟩ := P
 refine ⟨_, _, d.trans d', hh, ⟨X₀, Y₁⟩, fun z m => ⟨?_, ?_⟩, fun x i => ?_⟩

 · exact calc l ≤ d' l := (D l (k.trans (j.le))).self_of_nhds.ge
              _ ≤ d' (d z) := d'.mono.monotone (L.trans (d.mono.monotone (ln m)))
 · by_cases n : a ≤ y
   · exact calc d' (d z) ≤ d' (d y) := d'.mono.monotone (d.mono.monotone (hn m))
                _ ≤ _ := by rw [(R y n).self_of_nhds]; exact B
   exact calc d' (d z) ≤ d' (d a) := d'.mono.monotone (d.mono.monotone ((hn m).trans (le_of_not_ge n)))
              _ ≤ _ := by rw [(R a (by simp)).self_of_nhds,(D a j.le).self_of_nhds]; exact le_trans j.le s
 filter_upwards [R x i.1, D x i.2] with y v q; rw [TimeChange.trans_apply, v, q]

end Tick

variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} (h : R < 1) {U : Arc} {W : Set S.X}

abbrev arcRegion (T : FramedTube S.X) (R : ℝ) (U : Arc) (x y : ℝ) :=
  U.path T '' (Icc x y ×ˢ closedTube R)

structure Subarc (T : FramedTube S.X) (R : ℝ) (U : Arc) (B : Set S.X) where
 outerLeft : ℝ
 outerRight : ℝ
 innerLeft : ℝ
 innerRight : ℝ
 lo : U.lo ≤ outerLeft
 hi : outerRight ≤ U.hi
 left : outerLeft ≤ innerLeft
 right : innerRight ≤ outerRight
 fixed_lt : innerLeft < innerRight
 left_margin : U.lo = outerLeft ∨ outerLeft < innerLeft
 right_margin : outerRight = U.hi ∨ innerRight < outerRight
 within : arcRegion T R U outerLeft outerRight ⊆ B

namespace Subarc
variable (c : Subarc T R U W)

abbrev cover := arcRegion T R U c.outerLeft c.outerRight

abbrev fixed := arcRegion T R U c.innerLeft c.innerRight

lemma interval : Icc c.innerLeft c.innerRight ⊆ Icc c.outerLeft c.outerRight :=
  Icc_subset_Icc c.left c.right

lemma fixed_subset_cover : c.fixed ⊆ c.cover := image_mono (prod_mono c.interval Subset.rfl)

lemma subset_extent : Icc c.outerLeft c.outerRight ⊆ U.extent := Icc_subset_Icc c.lo c.hi

include h
lemma subset_chart_source : Icc c.outerLeft c.outerRight ×ˢ closedTube R ⊆ (U.path T).source :=
  (Set.prod_mono c.subset_extent Subset.rfl).trans (U.path_source T h)

lemma compact : IsCompact c.cover :=
  (isCompact_Icc.prod (compact_closedTube R)).image_of_continuousOn ((U.path T).continuousOn.mono
      (c.subset_chart_source h))

open SeparatingCut.Reparametrization CoreLoop.Localization

private theorem exists_compressing_move {K : Set S.X} (u : IsCompact K) (v : K ⊆ U.openSector T R) :
    ∃ (m : PositiveDiffeomorph S) (s t : ℝ) (d : Reparametrization.TimeChange s t)
      (f : OpenSolidTorus→ℝ) (_ : ContMDiff 𝓘(ℝ, SolidTorusModel) 𝓘(ℝ, ℝ) ∞ f),
    m.IsotopicIn (U.openSector T R) ∧ Realizes T U f d 1 m ∧ m.f '' K ⊆ c.cover ∧
    ∀ x ∈ c.fixed, (m.f : S.X→ S.X) =ᶠ[𝓝 x] _root_.id := by
  rw [AxisChart.floor_charts] at v
  let C := U.path T; let Q := C.symm '' K
  have g {x} (i : x ∈ K) : x ∈ C.target ∧ C.symm x ∈ U.interiorInterval ×ˢ openTube R := by
    obtain ⟨y, t, rfl⟩ := v i; exact ⟨C.mem_target (Localization.subset_chart_source T h U t), (C.symm_apply_apply (Localization.subset_chart_source T h U t)).symm ▸ t⟩
  have j : IsCompact Q := u.image_of_continuousOn (C.symm.continuousOn.mono fun x i => (g i).1)
  let P := Prod.fst '' Q; let E := Prod.snd '' Q
  have b : Q⊆ U.interiorInterval ×ˢ openTube R := by rintro _ ⟨x,i,rfl⟩; exact (g i).2
  have n : E⊆openTube R := by rintro _ ⟨x,i,rfl⟩; exact (b i).2
  have w : IsCompact E := j.image continuous_snd
  obtain ⟨B, o, s, r, v⟩ := exists_open_between_and_isCompact_closure w (isOpen_openTube _) n
  obtain ⟨f, m, k, l, e₁⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n:=⊤) 𝓘(ℝ, SolidTorusModel) o w.isClosed s

  obtain ⟨w1, w2, d, t, ⟨ta, tb⟩, K, L⟩ :=
    exists_compression c.lo c.left c.hi c.right c.fixed_lt c.left_margin c.right_margin P
      (j.image continuous_fst)
      (show P ⊆ U.interiorInterval from by rintro _ ⟨x, i, rfl⟩; exact (b i).1)
  let A := Icc_subset_Ioo ta tb

  let U' := closure B; let W : support f ⊆ U' := l.symm ▸ subset_closure; let M := ambientFamily T h U U' f W v r m A d
  let Y := realizes_ambientFamily T h U U' f W v r m A d 1
  refine ⟨M.step 1, w1, w2, d, f, m, supported_in_window T h U U' f W v r m A d, Y, ?_, ?_⟩
  · rintro _ ⟨p, k, rfl⟩; let p' := C.symm p; have i := g k
    rw [show p = C p' from (C.apply_symm_apply i.1).symm,
        (Y _ (show p' ∈ (U.path T).source from C.mem_source i.1)).1]
    refine mem_image_of_mem (U.path T) ⟨?_, openTube_subset_closedTube R i.2.2⟩
    change d.step (1* f p'.2) p'.1 ∈ _
    have j : p' ∈ Q := mem_image_of_mem _ k
    rw [(e₁ p'.2).mp (mem_image_of_mem _ j), one_mul, d.step_one]
    exact K (mem_image_of_mem _ j)
  rintro x ⟨v, ⟨a, b⟩, rfl⟩
  apply (C.eventually_iff_comp ((c.subset_chart_source h) ⟨c.interval a, b⟩)).mpr
  filter_upwards [C.open_source.mem_nhds ((c.subset_chart_source h) ⟨c.interval a, b⟩),
      continuousAt_fst (p := v)|>.eventually (L _ a)] with z i n
  rw [(Y z i).1, show forward d f (1, z) = z from Prod.ext (by
    change d.step (1*f z.2) z.1 = z.1; rw [TimeChange.step_val, TimeChange.interpolate, show d z.1 = z.1 from n]; ring) rfl]; rfl

variable {D : PhasedBoundaryLink R} {W₀ : Set S.X}

abbrev SupportedOnInner (F : Region.Filling (U.phasedSector T h D D)) := deviationSet F ⊆ c.fixed

lemma locked_of {F : Region.Filling (U.phasedSector T h D D)} (w : IsClosed W₀)
    (z : W₀ ∩ U.openSector T R ⊆ c.fixed)
    (d : LocalizedIn F W₀) : c.SupportedOnInner h F := by
 intro x i; have t := deviationSet_subset F i; apply z
 refine ⟨?_, t⟩
 rcases i with i|⟨e,k⟩; exact d.balls_subset i
 by_contra q
 apply k
 exact ((w.isOpen_compl.eventually_mem q).and ((U.isOpen_openSector T h).eventually_mem t)).mono
     fun y t => d.agrees_off ⟨U.openSector_subset_closedSector T t.2, t.1⟩

lemma simple_of_locked {F : Region.Filling (U.phasedSector T h D D)} (u : c.SupportedOnInner h F) :
    LocalizedIn F c.cover := by
 refine ⟨(subset_union_left.trans u).trans c.fixed_subset_cover, fun x i => ?_⟩
 exact (show F.frame=ᶠ[𝓝 x] (D.torusSheet T).frame from by
    by_contra h; exact i.2 (c.fixed_subset_cover (u (Or.inr ⟨i.1, h⟩)))) |>.self_of_nhds

lemma exists_move_simple (U₀ : Finset (Region.Filling (U.phasedSector T h D D))) :
    ∃ (m : PositiveDiffeomorph S) (s : m.IsotopicIn (U.openSector T R)),
    (∀ i ∈ U₀, Localization.LocalizedIn (i.push m s.within) c.cover) ∧ ∀ F :
      Region.Filling (U.phasedSector T h D D), c.SupportedOnInner h F→
      (F.push m s.within).Reparametrization F := by
  obtain ⟨m, a, b, d, f, v, w, r, u, k⟩ :=
    c.exists_compressing_move h (U₀.finite_toSet.isCompact_biUnion
        (fun F _ => Localization.isCompact_deviationSet F))
     (K:=⋃ F ∈ U₀, Localization.deviationSet F) (iUnion₂_subset fun F _ => Localization.deviationSet_subset F)
  let p : m.SupportedIn c.fixedᶜ := fun _ i => k _ (Classical.not_not.mp (show ¬_ from i))
  refine ⟨m, w, fun F i => ?_, fun F t => ?_⟩
  · have e := (image_mono (subset_iUnion₂_of_subset F i (Subset.refl (deviationSet F)))).trans u
    refine ⟨by erw [Filling.push_slots, push_bodies];exact (image_mono subset_union_left).trans e, ?_⟩
    intro x k; obtain ⟨x, rfl⟩ := m.f.surjective x; have j := (w.within.mem (U.openSector_subset_closedSector T)).mp k.1
    have z : F.frame x = (D.torusSheet T).frame x :=
      (Classical.byContradiction (fun y => k.2
            (e (mem_image_of_mem _ (show x ∈ deviationSet F from Or.inr ⟨j, y⟩)))) :
          F.frame =ᶠ[𝓝 x] (D.torusSheet T).frame).self_of_nhds
    exact Localization.push_agrees_with_profile T h U D f v _ _ m F w.within r j z
  constructor
  · exact Retiming.fixed_slotL m F.slots fun x b => k x (t (Or.inl b))
  intro x i
  by_cases d : x ∈ c.fixed
  · exact (p.fixed (Classical.not_not.mpr d) F.sheet).self_of_nhds
  have z(x) (j : x ∈ U.closedSector T R) (d : x ∉ c.fixed) : F.frame x = (D.torusSheet T).frame x :=
    (Classical.byContradiction (fun y => d (t (show x ∈ deviationSet F from Or.inr ⟨j, y⟩))) : F.frame=ᶠ[𝓝 x] (D.torusSheet T).frame).self_of_nhds
  obtain ⟨x, rfl⟩ := m.f.surjective x
  have j := i.1
  exact (Localization.push_agrees_with_profile T h U D f v _ _ m F w.within r
      ((w.within.mem (U.openSector_subset_closedSector T)).1 j)
      (z _ ((w.within.mem (U.openSector_subset_closedSector T)).1 j)
        ((p.mem Subset.rfl).1 d))).trans (z _ j d).symm

lemma exists_move_locked (F : Region.Filling (U.phasedSector T h D D)) :
    ∃ m : PositiveDiffeomorph S, ∃ k : m.IsotopicIn (U.openSector T R),
      c.SupportedOnInner h (F.push m k.within) := by
 obtain ⟨x, i, j⟩ := exists_between c.fixed_lt
 obtain ⟨y, k, l⟩ := exists_between j
 obtain ⟨m, v, t⟩ :=
   Localization.exists_localized_in_interval F k (Icc_subset_Ioo ((c.lo.trans c.left).trans_lt i)
       (l.trans_le (c.right.trans c.hi)))
 have n : Icc x y ⊆ Icc c.innerLeft c.innerRight := Icc_subset_Icc i.le l.le
 have y : IsClosed c.fixed :=
   ((isCompact_Icc.prod (compact_closedTube R)).image_of_continuousOn
       ((U.path T).continuousOn.mono ((Set.prod_mono c.interval Subset.rfl).trans
           (c.subset_chart_source h)))).isClosed
 exact ⟨m, v, c.locked_of h y inter_subset_left (Localization.LocalizedIn.mono _
       (image_mono (Set.prod_mono n (openTube_subset_closedTube R))) t)⟩

end Subarc

end

end OAI.Geometry.Skein.Tube.SectorPairing

namespace OAI.Geometry.Skein.Tube.SectorPairing

open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open scoped Matrix Classical ContDiff _root_.Topology _root_.Manifold
open Skein DiskReading CoreLoop BallSplitting SeparatingCut
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling Sector.Meridian
  Sector.Meridian.Arc Sector.Meridian.Transport
open EulerShift
noncomputable section

variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U : Arc} {D : PhasedBoundaryLink R}
    {X : Set S.X}
section resolve
variable (c : Subarc T R U X)
    {Q : Region S}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "Ω"=> U.phasedSector T h D D

section stat

private inductive RelationGenerator (Q : Region S) (P : Region.Filling Q → Prop) :
    Filling.Words Q →Prop where
 | mix {s t : ℂ} {F G K : Region.Filling Q} (m : LinearCombination s t F G K) (h:P F) (i:P G) (k:P K) : RelationGenerator Q P (F.letter - (s • G.letter + t • K.letter))
 | swap {F G : Region.Filling Q} (m : Swap F G) (h:P F) (i:P G) : RelationGenerator Q P (F.letter-m.sign • G.letter)
 | reco {F G : Region.Filling Q} (m : Filling.Reparametrization F G) (h:P F) (i:P G) : RelationGenerator Q P (F.letter-G.letter)
 | plug {F G : Region.Filling Q} (m : Region.Filling.Substitution F G) (h:P F) (i:P G) : RelationGenerator Q P (F.letter-G.letter)
local notation "basis" => fun P=> (@RelationGenerator S Q P)
local notation "spanB"=> fun P=> Submodule.span ℂ (Set.ofPred (basis P))
private lemma rels_eq_span : rels Q = spanB (fun _ => True) := by
 refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
 · let C := (spanB (fun _ => True)).mkQ
   let Y (F : Region.Filling Q) := C F.letter
   have a : RelativeIsotopy.LocalRelations.RespectsLocalRelations Y := by
      refine ⟨fun {F G} h => ?_, fun {F G} h => ?_, fun {F G} h => ?_⟩
      · exact sub_eq_zero.mp (( (show C (F.letter-h.sign • G.letter) =
                _ by rw [map_sub, map_smul]) ).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr
              (Submodule.subset_span (s := Set.ofPred _) (RelationGenerator.swap
                (P := fun _ => True) h trivial trivial))))
      · exact sub_eq_zero.mp ((map_sub C _ _).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr
              (Submodule.subset_span (s := Set.ofPred _) (RelationGenerator.plug
                (P := fun _ => True) h trivial trivial))))
      exact sub_eq_zero.mp ((map_sub C _ _).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr
            (Submodule.subset_span (s := Set.ofPred _) (RelationGenerator.reco
              (P := fun _ => True) h trivial trivial))))
   apply Submodule.span_le.mpr; intro x l
   change Law Q x at l; cases l with
   | move F m h=> apply (Submodule.Quotient.mk_eq_zero _).mp; change C _=0; rw [map_sub,sub_eq_zero]; exact (RelativeIsotopy.LocalRelations.Points.invariant_of_isotopy F a m h).symm
   | linearCombination v=> exact Submodule.subset_span (.mix v trivial trivial trivial)
   | swap v=> exact Submodule.subset_span (.swap v trivial trivial)
   | reparametrization v=> exact Submodule.subset_span (.reco v trivial trivial)
   | plug v=> exact Submodule.subset_span (.plug v trivial trivial)
 intro x h; change RelationGenerator _ _ x at h; cases h with
 | mix v=> exact Submodule.subset_span (Law.linearCombination v)
 | swap v=> exact Submodule.subset_span (Law.swap v)
 | reco v=> exact Submodule.subset_span (Law.reparametrization v)
 | plug v=> exact Submodule.subset_span (Law.plug v)

private abbrev finiteRelationSpan (s : Finset (Region.Filling Q)) := spanB (· ∈ s)

private lemma finite_rel (x) (v : x ∈ rels Q) :
    ∃ s : Finset (Region.Filling Q), x ∈ finiteRelationSpan s := by
 have t {V U : Region.Filling Q→Prop} (h : ∀ x, U x→ V x) : spanB U ≤ spanB V := by
    apply Submodule.span_mono; intro x g; change RelationGenerator Q U x at g
    change RelationGenerator Q V x; cases g with
    | mix p a b c=> exact .mix p (h _ a) (h _ b) (h _ c)
    | swap p a b=> exact .swap p (h _ a) (h _ b)
    | plug p a b=> exact .plug p (h _ a) (h _ b)
    | reco p a b=> exact .reco p (h _ a) (h _ b)
 rw [rels_eq_span] at v; induction v using Submodule.span_induction with
 | mem x g=> change RelationGenerator _ _ _ at g; cases g with
              | @mix _ _ F G K m _ _ _=> exact ⟨{F,G,K},Submodule.subset_span (RelationGenerator.mix m (P:=(· ∈ ({F,G,K}: Finset _))) (by simp) (by simp) (by simp))⟩
              | @swap F G m _ _ => exact ⟨{F,G},Submodule.subset_span (RelationGenerator.swap m (P:=(· ∈ ({F,G}:Finset _))) (by simp) (by simp))⟩
              | @reco F G m _ _ => exact ⟨{F,G},Submodule.subset_span (RelationGenerator.reco m (P:=(· ∈ ({F,G}:Finset _))) (by simp) (by simp))⟩
              | @plug F G m _ _ => exact ⟨{F,G},Submodule.subset_span (RelationGenerator.plug m (P:=(· ∈ ({F,G}:Finset _))) (by simp) (by simp))⟩
 | zero=> exact ⟨∅,Submodule.zero_mem _⟩
 | add _ _ _ _ i j=> obtain ⟨u,i⟩:=i; obtain ⟨v,j⟩:=j; exact ⟨u∪v,(finiteRelationSpan (u∪v)).add_mem (t (fun _ k=> Finset.mem_union_left v k) i) (t (fun _ k=>Finset.mem_union_right u k) j)⟩
 | smul a _ _ i => obtain ⟨v,t⟩:=i; exact ⟨v,(finiteRelationSpan v).smul_mem _ t⟩

end stat
open CoreLoop.Localization

structure RespectsRelations (c : Subarc T R U X) (Y : Region.Filling (U.phasedSector T h D D) → M) :
    Prop where
 mix {s t} {F G K} (v : LinearCombination s t F G K) (f : LocalizedIn F c.cover) (g : LocalizedIn G c.cover) (k : LocalizedIn K c.cover) : Y F = s • Y G+t • Y K
 swap {F G} (v : Swap F G) (f : LocalizedIn F c.cover) (g : LocalizedIn G c.cover) : Y F = v.sign • Y G
 plug {F G} (v : Region.Filling.Substitution F G) (f : LocalizedIn F c.cover) (g : LocalizedIn G c.cover) : Y F = Y G
 reco {F G} (v : Filling.Reparametrization F G) (f : LocalizedIn F c.cover) (g : LocalizedIn G c.cover) : Y F = Y G

variable {Y₀ : Region.Filling (U.phasedSector T h D D) → M}
namespace RespectsRelations
variable {c} (a : RespectsRelations c Y₀)
local notation "☏"=> (Finsupp.linearCombination ℂ Y₀)

include a
lemma vanishes_on_relations (z : Filling.Words (U.phasedSector T h D D))
    (s : ∀ x ∈ z.support, c.SupportedOnInner h x) (v : z ∈ rels (U.phasedSector T h D D)) :
    (Finsupp.linearCombination ℂ Y₀) z = 0 := by
 obtain ⟨u, q⟩ := finite_rel z v
 obtain ⟨m, t, d, r⟩ := c.exists_move_simple h (u∪z.support)
 let Y (x : Region.Filling Ω) := Y₀ (x.push m t.within)
 let o := Finsupp.linearCombination ℂ Y
 have e {x} (p : x ∈ u) := d x (Finset.mem_union_left z.support p)
 have N (F : Region.Filling Ω) : o (F.letter)=Y F:=by simp [o,letter]
 have h : finiteRelationSpan u ≤ LinearMap.ker o := by
    apply Submodule.span_le.mpr
    intro x l; change RelationGenerator _ _ x at l; change o _ = 0
    cases l with
    | mix p f g k=> rw [map_sub,map_add,map_smul,map_smul,N,N,N]; exact sub_eq_zero.mpr (a.mix (LinearCombination.push m _ p) (e f) (e g) (e k))
    | reco p f g=> rw [map_sub,N,N]; exact sub_eq_zero.mpr (a.reco (Reparametrization.push m _ p) (e f) (e g))
    | plug p f g=> rw [map_sub,N,N]; exact sub_eq_zero.mpr (a.plug (Substitution.push m _ p) (e f) (e g))
    | swap p f g=> rw [map_sub,map_smul,N,N]; exact sub_eq_zero.mpr (a.swap (Swap.push m _ p) (e f) (e g))
 apply Eq.trans ?_ (LinearMap.mem_ker.mp (h q))
 unfold o; simp only [Finsupp.linearCombination_apply, Finsupp.sum]
 exact Finset.sum_congr rfl fun i p => congrArg (z i • ·)
   ( (a.reco (r i (s i p)) (d i (Finset.mem_union_right u p)) (c.simple_of_locked _ (s i p)) ).symm)

open Finsupp

lemma exists_linearMap :
    ∃ p : SkeinModule (U.phasedSector T h D D) →ₗ[ℂ] M, ∀ F : Region.Filling
      (U.phasedSector T h D D), c.SupportedOnInner h F → p F.cls = Y₀ F := by
 let W : Set (Region.Filling Ω) := Set.ofPred (c.SupportedOnInner h)
 let S := Finsupp.supported ℂ ℂ W
 let t := ((rels Ω).mkQ).comp S.subtype; let q := (☏).comp S.subtype
 obtain ⟨p, i⟩ :=
   (LinearAlgebra.Descent.exists_factor_iff_ker_le t q).mpr
     (fun x k => a.vanishes_on_relations x.val
       (fun i u => ((Finsupp.mem_supported _ x.val).mp x.prop) u)
       ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp k)))
 refine ⟨p, fun F z => ?_⟩
 let e₀ : S := ⟨F.letter, (Finsupp.mem_supported _ _).mpr (by
       intro x i; simp [letter] at i; exact i ▸ z) ⟩
 exact (LinearMap.congr_fun i e₀).trans (show ☏ _ = Y₀ _ from by simp [e₀, letter])

end RespectsRelations

lemma locked_ext {P Q : Filling.SkeinModule (U.phasedSector T h D D) →ₗ[ℂ] M}
    (a : ∀ i, c.SupportedOnInner h i → P i.cls = Q i.cls) :
    P = Q := by
 apply SkeinModule.linear_ext; intro F; obtain ⟨m, b, c₁⟩ := c.exists_move_locked h F
 rw [Filling.respects.move F m b]; exact a _ c₁

variable {B : Arc} (d : Subarc T R B X)
     (z : Region.Filling (U.phasedSector T h D D)→ Region.Filling (B.phasedSector T h D D) → M)

lemma exists_bilinearMap
   (P : ∀ G, Localization.LocalizedIn G d.cover→RespectsRelations c (fun F => z F G))
   (Q : ∀ F, c.SupportedOnInner h F→ RespectsRelations d (z F)) :
    ∃ p : SkeinModule (U.phasedSector T h D D) →ₗ[ℂ] SkeinModule (B.phasedSector T h D D) →ₗ[ℂ] M,
      ∀ F G, c.SupportedOnInner h F→ d.SupportedOnInner h G → p F.cls G.cls = z F G := by
 let y (G : Region.Filling (B.phasedSector T h D D)) :
     SkeinModule (U.phasedSector T h D D) →ₗ[ℂ] M :=
   if i : Localization.LocalizedIn G d.cover then ((P _ i).exists_linearMap).choose else 0
 have t (G:Region.Filling (B.phasedSector T h D D)) (k : Localization.LocalizedIn G d.cover) F (t₁:c.SupportedOnInner h F): y G F.cls=z F G := by unfold y; rw [dite_eq_left k]; exact (P G k).exists_linearMap.choose_spec F t₁
 have q : RespectsRelations d y := by
    refine ⟨?_,?_,?_,?_⟩ <;> first
    | (intro a b F G K v x₀ y₀ w; apply locked_ext c; intro l u; rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,t F x₀ _ u,t G y₀ _ u,t K w _ u]; exact (Q l u).mix v x₀ y₀ w)
    | (intro F G v x₀ y₀; apply locked_ext c; intro l u; (try rw [LinearMap.smul_apply]); rw [t F x₀ l u,t G y₀ l u]; first| exact (Q l u).swap v x₀ y₀ | exact (Q l u).plug v x₀ y₀ | exact (Q l u).reco v x₀ y₀)
 obtain ⟨f, b⟩ := q.exists_linearMap; exact ⟨f.flip, fun F G v w => (show f.flip F.cls G.cls = y G F.cls from LinearMap.congr_fun (b G w) F.cls).trans (t G (d.simple_of_locked h w) F v)⟩

end resolve
open Filling CoreLoop.Localization CoreLoop.ClosedEvaluation

variable {J : Band} {w : closedRegion T R ⊆ S.gap J.lo J.hi} {B : Set S.X}
variable (b : PairEnclosure (T := T) (h := h) D U J w B) (s : EvaluationLaws S.ballData)
  (F : Region.Filling (U.complement.phasedSector T h D D)) (G : Region.Filling
      (U.phasedSector T h D D))

abbrev pulledInterior := b.motion.f ⁻¹' b.ball.inside

variable (A : Subarc T R U.complement (pulledInterior b)) (K : Subarc T R U (pulledInterior b))

abbrev movedClosure :=
  (extendByEmpty ((U.completes_complement.phasedGluing T h D D).glueFilling F G)).push b.motion
    b.isotopic.within

abbrev admissible :=
  _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut (movedClosure b F G) b.ball b.link

lemma admissible_of_simple (u : Localization.LocalizedIn F A.cover)
    (v : Localization.LocalizedIn G K.cover) :
    admissible b F G := by
 let S' := A.cover ∪ K.cover
 let o := extendByEmpty ((U.completes_complement.phasedGluing T h D D).glueFilling F G)
 have j : S' ⊆ pulledInterior b := union_subset A.within K.within
 let R : ClosedEvaluation.Enclosure (background (h := h) D J w) S' :=
   ⟨b.link, b.ball, b.motion, b.isotopic, image_subset_iff.mpr j, b.matches_cone⟩
 have S :=
   support_weld (w := w) F G S' (Localization.LocalizedIn.mono _ subset_union_left u)
     (Localization.LocalizedIn.mono _ subset_union_right v)
 exact R.cuts_diagram _ ((A.compact h).union (K.compact h)) S.1 S.2

open Classical in
def evaluate (x : Region.Filling (U.complement.phasedSector T h D D))
    (y : Region.Filling (U.phasedSector T h D D)) :=
  if i : admissible b x y then _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation i else
    0

lemma evaluate_of_admissible (u : admissible b F G) :
    evaluate b F G = _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation u :=
  dite_eq_left u

private lemma whole_nil : TrivialBoundary ((ClosedEvaluation.fullSlice S).piece) :=
  ⟨fun _ i => (i.2 (ClosedEvaluation.full_free.symm ▸ mem_univ _)).elim,
      fun _ i => (i.2 (ClosedEvaluation.full_free.symm ▸ mem_univ _)).elim⟩

private abbrev exterior (T : FramedTube S.X) (h : R < 1) :=
  (ClosedEvaluation.fullSlice S).piece.complement (tubeRegion T R h)

private lemma attachExterior (T : FramedTube S.X) (h : R < 1) :
    Gluing (tubeRegion T R h) (SectorPairing.exterior T h) (ClosedEvaluation.fullSlice S).piece :=
  gluing_with_complement TrivialBoundary.idle SectorPairing.whole_nil
    (ClosedEvaluation.full_free.symm ▸ subset_univ _)

private abbrev emptyExterior :=
  (TrivialBoundary.empty (P := SectorPairing.exterior T h) .idle).underlying

-- Static comparisons through both left & right and across `PairEnclosure` fields.
include s
private lemma respects_left (v : Localization.LocalizedIn G K.cover) :
    RespectsRelations A (fun F => evaluate b F G) := by
 let Θ := U.completes_complement.phasedGluing T h D D
 let X := attachExterior T h; let D := emptyExterior (h := h) (T := T)
 have f x (p : LocalizedIn x A.cover) :=
   evaluate_of_admissible b x G (admissible_of_simple b x G A K p v)
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro r t F L S h i p q
   rw [f F i, f L p, f S q]; apply _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation_linear s; exact LinearCombination.push b.motion b.isotopic.within (X.linearCombinationLeft D (Θ.linearCombinationLeft G h))
 · intro F L h i p; rw [f F i, f L p]; exact _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation_swap s _ _ (Swap.push b.motion b.isotopic.within (X.swapLeft D (Θ.swapLeft G h)))
 · intro F L h i p; rw [f F i, f L p]; exact _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation_fill s _ _ (Substitution.push b.motion b.isotopic.within (X.substituteLeft D (Θ.substituteLeft G h)))
 intro F L h i p; rw [f F i, f L p]; exact _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation_reparam s _ _ (Reparametrization.push b.motion b.isotopic.within (X.reparametrization (Θ.reparametrization h (.refl G)) (.refl D)))

private lemma respects_right (v : A.SupportedOnInner h F) : RespectsRelations K (evaluate b F) := by
 let Θ := U.completes_complement.phasedGluing T h D D
 let X := attachExterior T h; let D := emptyExterior (h := h) (T := T)
 have f x (p : LocalizedIn x K.cover) :=
   evaluate_of_admissible b F x (admissible_of_simple b F x A K (A.simple_of_locked h v) p)
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro r t G L S h i p q
   rw [f G i, f L p, f S q]; apply _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation_linear s; exact LinearCombination.push b.motion b.isotopic.within (X.linearCombinationLeft D (Θ.linearCombinationRight F h))
 · intro G L h i p; rw [f G i, f L p]; exact _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation_swap s _ _ (Swap.push b.motion b.isotopic.within (X.swapLeft D (Θ.swapRight F h)))
 · intro G L h i p; rw [f G i, f L p]; exact _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation_fill s _ _ (Substitution.push b.motion b.isotopic.within (X.substituteLeft D (Θ.substituteRight F h)))
 intro G L h i p; rw [f G i, f L p]; exact _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation_reparam s _ _ (Reparametrization.push b.motion b.isotopic.within (X.reparametrization (Θ.reparametrization (.refl F) h) (.refl D)))

def pairing :=
  (exists_bilinearMap A K (evaluate b) (fun G => respects_left b s G A K)
      (fun F => respects_right b s F A K)).choose

lemma pairing_eq_evaluation {v : admissible b F G} (x : A.SupportedOnInner h F)
    (y : K.SupportedOnInner h G) :
    pairing b s A K F.cls G.cls = _root_.OAI.Geometry.Skein.BallIsotopy.EnclosingCut.evaluation v :=
 ((exists_bilinearMap A K (evaluate b) (fun G => respects_left b s G A K)
       (fun F => respects_right b s F A K)).choose_spec F G x y).trans
   (evaluate_of_admissible b F G v)

variable (t : SectorMoves F G b)

lemma pairing_eq_value_of_locked (x : A.SupportedOnInner h (t.movedLeft F G b))
    (y : K.SupportedOnInner h (t.movedRight F G b)) :
    pairing b s A K F.cls G.cls = t.value F G b :=
 Eq.trans (b := pairing b s A K (t.movedLeft F G b).cls (t.movedRight F G b).cls)
    (congrArg₂ (fun x y => pairing b s A K x y) (Filling.respects.move F _ t.left_isotopicIn)
        (Filling.respects.move G _ t.right_isotopicIn)) (pairing_eq_evaluation b s _ _ A K
        (v := t.diagram F G b) x y)

lemma pairing_eq_value_of_simple (x : B∩U.complement.openSector T R ⊆ A.fixed)
    (y : B∩ U.openSector T R ⊆ K.fixed) :
    pairing b s A K F.cls G.cls = t.value F G b :=
 pairing_eq_value_of_locked b s F G A K t (A.locked_of h b.contains_segments.compact.isClosed x
     t.simpleL) (K.locked_of h b.contains_segments.compact.isClosed y t.simpleR)

lemma pairing_eq_sectorEvaluation (x : B∩U.complement.openSector T R ⊆ A.fixed)
    (y : B∩U.openSector T R ⊆ K.fixed) :
    pairing b s A K F.cls G.cls = sectorEvaluation F G b :=
  pairing_eq_value_of_simple b s F G A K (Classical.choice (exists_sectorMoves F G b)) x y

end

end OAI.Geometry.Skein.Tube.SectorPairing

namespace OAI.Geometry.Skein.Tube.SectorPairing

open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open scoped Matrix Classical ContDiff _root_.Topology _root_.Manifold Real
open Skein DiskReading CoreLoop SeparatingCut
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling Sector.Meridian
  Sector.Meridian.Arc Sector.Meridian.Transport
open EulerShift
noncomputable section

open Filling CoreLoop.Localization CoreLoop.ClosedEvaluation

variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U : Arc} {D : PhasedBoundaryLink R}
    {J : Band} {w : closedRegion T R ⊆ S.gap J.lo J.hi} {V : Arc}
    (b : PairEnclosure (T := T) (h := h) D U J w (V.closedSector T R))

variable (p : U.lo < V.lo) (o : V.lo < U.hi) (c : U.hi < V.hi) (q : V.hi < U.complement.hi)

private lemma value_unique (x y : ℝ) (i : x ∈ Ioo U.lo U.complement.hi)
    (t : y ∈ Ioo U.lo U.complement.hi) (e : Circle.exp x = Circle.exp y) :
    x = y :=
 Circle.exp_injOn_Ioc (by rw [Arc.complement]; linarith) (Ioo_subset_Ioc_self i) (Ioo_subset_Ioc_self t) e
include b
private lemma arcRegion_subset {K : Arc} {s t : ℝ} (p : V.lo ≤ s) (q : t ≤ V.hi) :
    arcRegion T R K s t ⊆ pulledInterior b := by
 rintro x ⟨⟨m, t⟩, ⟨v, k⟩, rfl⟩; apply image_subset_iff.mp b.image_subset_interior
 rw [V.closedSector_eq_image T]; exact mem_image_of_mem (V.path T) (show (m, t) ∈ V.extent ×ˢ closedTube R from ⟨Icc_subset_Icc p q v, k⟩)

private lemma eventually_mem_interior (K : Arc) (t : ℝ) (i : t ∈ K.extent) (e : t ∈ V.extent) :
    ∀ᶠ m in 𝓝 t, ∀ s ∈ closedTube R, K.path T (m, s) ∈ pulledInterior b := by
 have := isCompact_iff_compactSpace.mp (compact_closedTube R)
 have : ∀ᶠ m in 𝓝 t, ∀ s : (closedTube R), K.path T (m, s.val) ∈ pulledInterior b := by
   apply tube_around (p := fun z : ℝ × closedTube R => K.path T (z.1, z.2.val) ∈ pulledInterior b); intro y
   exact ((K.path T).continuousAt (K.path_source T h (show _ from (show (t, y.val) ∈
           _ from ⟨i, y.prop⟩))) |>.comp (x := (t, y)) (ContinuousAt.prodMk
         (continuousAt_fst (p := (t, y))) (continuous_subtype_val.comp
           continuous_snd|>.continuousAt))).eventually
     ((b.ball.inside_open.preimage b.motion.f.continuous).eventually_mem
       (arcRegion_subset b (K := K) e.1 e.2 (mem_image_of_mem _
           (show _ from (show (t, y.val) ∈ Icc t t ×ˢ closedTube R from ⟨⟨le_rfl, le_rfl⟩,
           y.prop⟩)))))
 exact this.mono fun m p s i => p ⟨s, i⟩

include p o c q
private theorem exists_subarcs :
    ∃ A : Subarc T R U.complement (pulledInterior b), ∃ L : Subarc T R U (pulledInterior b),
    V.closedSector T R ∩ U.complement.openSector T R ⊆ A.fixed ∧
      V.closedSector T R∩U.openSector T R ⊆ L.fixed := by
 let t := V.lo; let t' := V.hi
 obtain ⟨ε, k, v⟩ :=
   Metric.mem_nhds_iff.mp (eventually_mem_interior b U t (show t ∈ U.extent from ⟨p.le, o.le⟩)
       (left_mem_Icc.mpr V.pos.le))
 obtain ⟨a, l, j⟩ := exists_between (max_lt p (sub_lt_self t k)); obtain ⟨m, p₁, e⟩ := Metric.mem_nhds_iff.mp (eventually_mem_interior b U.complement t' (show t' ∈ U.complement.extent from ⟨c.le, q.le⟩) (right_mem_Icc.mpr V.pos.le))
 obtain ⟨d, d₁, d₂⟩ := exists_between (lt_min q (lt_add_of_pos_right t' p₁))
 refine ⟨{outerLeft := U.hi, outerRight := d, innerLeft := U.hi, innerRight := V.hi, lo := le_of_eq rfl, hi := le_trans d₂.le (min_le_left ..), left := le_rfl, right := d₁.le, fixed_lt := c, left_margin := .inl rfl, right_margin := .inr d₁, within := ?_},
     { outerLeft := a, outerRight := U.hi, innerLeft := V.lo, innerRight := U.hi, lo := (le_max_left ..).trans l.le, hi := le_rfl, left := j.le, right := le_rfl, fixed_lt := o, left_margin := .inr j, right_margin := .inl rfl, within := ?_}, ?_⟩
 · rintro x ⟨⟨x, y⟩, ⟨v, t⟩, rfl⟩; by_cases s : x ≤ V.hi; exact arcRegion_subset b o.le le_rfl (mem_image_of_mem _ (show (x, y) ∈ Icc U.hi V.hi×ˢ closedTube R from ⟨⟨v.1, s⟩, t⟩))
   have q : x∈ Metric.ball t' m:= by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge s))]; exact sub_lt_iff_lt_add'.mpr (v.2.trans_lt (lt_of_lt_of_le d₂ (min_le_right ..)))
   exact e q y t
 · rintro x ⟨⟨x, y⟩, ⟨m, u⟩, rfl⟩; by_cases s : t ≤ x; exact arcRegion_subset b le_rfl c.le (mem_image_of_mem _ (show (x, y) ∈ Icc V.lo U.hi ×ˢ closedTube R from ⟨⟨s, m.2⟩, u⟩))
   exact v (show x ∈ Metric.ball t ε from (by rw [Metric.mem_ball, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge s)), sub_lt_iff_lt_add]; linarith [m.1, show t-ε < a from lt_of_le_of_lt (le_max_right ..) l])) y u
 have a (W : Arc) (t : W.interiorInterval ⊆ Ioo U.lo U.complement.hi) {x y}
     (i : W.interiorInterval ∩ V.extent ⊆ Icc x y) :
     V.closedSector T R ∩ W.openSector T R ⊆ arcRegion T R W x y := by
    rw [AxisChart.floor_charts]; rintro _ ⟨m, ⟨a, s⟩, ⟨p'₀, k⟩, rfl⟩
    obtain ⟨g, k₀, K⟩ := ((V.mem_closedSector T h).1 m).2
    change Circle.exp g = faceAngle T (standard T (Circle.exp a, s)) at K
    rw [faceAngle_standard T (v := (Circle.exp a, s)) (product_subset_source T h ⟨mem_univ _,
            openTube_subset_closedTube R k⟩)] at K
    obtain rfl := value_unique a g (t p'₀) ⟨p.trans_le k₀.1, lt_of_le_of_lt k₀.2 q⟩ K.symm
    exact mem_image_of_mem _ (Set.mem_prod.mpr (show (a, s).1 ∈ Icc x y ∧ (a, s).2 ∈
          closedTube R from ⟨i ⟨p'₀, k₀⟩, openTube_subset_closedTube R k⟩))
 exact ⟨a U.complement (Ioo_subset_Ioo U.pos.le le_rfl) (fun x k => ⟨k.1.1.le, k.2.2⟩),
     a U (Ioo_subset_Ioo le_rfl U.complement.pos.le) (fun x k => ⟨k.2.1, k.1.2.le⟩)⟩

def complementarySubarc := (exists_subarcs b p o c q).choose

def mainSubarc := (exists_subarcs b p o c q).choose_spec.choose

lemma walls_subset_fixed :
    V.closedSector T R ∩ U.complement.openSector T R ⊆ (complementarySubarc b p o c q).fixed ∧
      V.closedSector T R∩ U.openSector T R ⊆ (mainSubarc b p o c q).fixed :=
  (exists_subarcs b p o c q).choose_spec.choose_spec

variable (s : EvaluationLaws S.ballData) (F G) (t : SectorMoves F G b)

theorem pairing_eq_value :
    pairing b s (complementarySubarc b p o c q) (mainSubarc b p o c q) F.cls G.cls =
      t.value F G b :=
  pairing_eq_value_of_simple b s F G (complementarySubarc b p o c q) (mainSubarc b p o c q) t
    (walls_subset_fixed b p o c q).1 (walls_subset_fixed b p o c q).2
include s
theorem value_eq_sectorEvaluation : t.value F G b = sectorEvaluation F G b :=
  ((pairing_eq_value b p o c q s F G t).symm).trans (pairing_eq_sectorEvaluation b s F G
      (complementarySubarc b p o c q) (mainSubarc b p o c q) (walls_subset_fixed b p o c q).1
      (walls_subset_fixed b p o c q).2)

end

end OAI.Geometry.Skein.Tube.SectorPairing
