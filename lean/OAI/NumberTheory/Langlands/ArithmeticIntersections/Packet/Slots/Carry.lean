module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Arm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Sample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Carrying strict rates in zoom
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable [Zoom] {B C : Ivl (zoom S 1)}

open ZRank
variable {U V : Cut (zoom S 1)} {U' V' : ZIdx → Cut S} {X K H : Cut S}
  {f : Profile G} {v : Chart G ι → Cut S → ℝ} {l l' : ℝ}

abbrev ztri (A : Slots G ι S) (P Q : Chart G ι) (f : Profile G) :=
  (A.tri P Q f).map (zStd 1)

lemma has_ztri (A : Slots G ι S) (P Q : Chart G ι) (f) :
    (A.zObj 1 P ⊗ᵥ A.zObj 1 Q).Has (A.ztri P Q f) := by
  have := (A.has_tri P Q f).map (zStd 1)
  rwa [box, Ivl.map_tensor] at this

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma reps (hk : (A.obj P).Has K) (hu : (A.zObj 1 P).Has U) (hle : U ≤ K.map (zStd 1)) :
    ∃ u, U.ZRep u ∧ ∀ i, (A.obj P).Has (u i) ∧ u i ≤ K := by
  obtain ⟨u,h⟩ := U.exists_zRep
  have rep := (Cut.ZRep.std 1 K).inf ((A.zRep_zObj 1 P).clamp h)
  rw [hu.clamp_eq, inf_eq_right.mpr hle] at rep
  exact ⟨_, rep, fun i => ⟨hk.inf (Ivl.has_clamp ..), inf_le_left⟩⟩

abbrev ztest (A : Slots G ι S) (P Q : Chart G ι) (f : Profile G) (H : Cut S)
    (U : Cut (zoom S 1)) :=
  (A.zObj 1 P).patchSize (A.zObj 1 Q) (A.ztri P Q f) U (H.map (zStd 1))

lemma zscore (A : Slots G ι S) (P Q : Chart G ι) (f : Profile G) (H : Cut S)
    (hu : U.ZRep U') (hv : V.ZRep V')
    (h : ∀ i,
      (A.obj P).patchSize (A.obj Q) (A.tri P Q f) (U' i) H - l * (U' i).rk ≤
      (A.obj P).patchSize (A.obj Q) (A.tri P Q f) (V' i) H - l * (V' i).rk) :
    A.ztest P Q f H U - A.ztest P Q f H V ≤ std 1 l * (U.rk - V.rk) := by
  have p := A.zRep_zObj 1 P
  have q := A.zRep_zObj 1 Q
  have d := Cut.ZRep.std 1 (A.tri P Q f)
  have m := d.inf (p.rect q hu (Cut.ZRep.std _ H))
  have n := d.inf (p.rect q hv (Cut.ZRep.std _ H))
  have x := (p.tensor q).bdd_size m
  have y := (p.tensor q).bdd_size n
  have b := bdd_const l
  have g := cls_le (k := 1) (x.sub (b.mul hu.bdd_rk)) (y.sub (b.mul hv.bdd_rk))
    (Eventually.of_forall h)
  rw [cls_sub x (b.mul hu.bdd_rk), cls_sub y (b.mul hv.bdd_rk),
    cls_mul b hu.bdd_rk, cls_mul b hv.bdd_rk, cls_const, ← hu.rk, ← hv.rk,
    ← (p.tensor q).size m, ← (p.tensor q).size n] at g
  rw [mul_sub, sub_le_sub_iff, add_comm (std 1 l * U.rk), ← sub_le_sub_iff]
  exact g

omit [Zoom] in
lemma strictRate {r : ZRank 1} (hl : l' < l)
    (h : std 1 l * r ≤ std 1 l' * r) : r ≤ 0 := by
  have : std 1 (l-l') * r ≤ 0 := by rw [map_sub, sub_mul]; exact sub_nonpos.mpr h
  have g := mul_nonpos_of_nonneg_of_nonpos
    (std_nonneg.mpr (inv_nonneg.mpr (sub_pos.mpr hl).le)) this
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_pos.mpr hl).ne', map_one, one_mul] at g

open Cardinal

theorem Probe.zcarry (w : A.Generated) (hv : A.Probe v) (hl : l' < l)
    (hh : A.High v l P X) (hk : (A.obj R).Has K)
    {a : Cut (zoom S 1)} (ha : a.Hom (A.zObj 1 P) (A.zObj 1 R))
    (im : a.image (X.map (zStd 1)) ≤ K.map (zStd 1))
    (carry : ∀ Q : Chart G ι, Apart Q P → Apart Q R →
      ∀ f, (((A.zObj 1 P).wk (A.zObj 1 R) a (A.zObj 1 Q)).image (A.ztri P Q f)) ≤
        A.ztri R Q f) :
    a.image (X.map (zStd 1)) ≤ (A.seed v l' R K).map (zStd 1) := by
  obtain ⟨f,T,H,sp⟩ := hv
  have via := (sp.variation w).viable R
  let Y := A.seed v l' R K
  have hy : (A.obj R).Has Y := (via.high_seed l' hk).has
  let x := X.map (zStd 1)
  let y := Y.map (zStd 1)
  have hx : (A.zObj 1 P).Has x := hh.has.map _
  have hy' : (A.zObj 1 R).Has y := hy.map _
  obtain ⟨u,hu,hui⟩ := reps hh.has (hx.inf (ha.rel.rev.has_image y)) inf_le_left
  obtain ⟨z,hz,hzi⟩ := reps hk ((ha.rel.has_image x).sup hy')
    (sup_le im (Cut.map_mono _ seed_le))
  have bd := (mk_le_aleph0 (α := ZIdx)).trans aleph0_le_continuum
  have du : Supported u := (supported_pi bd).mpr fun _ => Cut.supported _
  have dz : Supported z := (supported_pi bd).mpr fun _ => Cut.supported _
  obtain ⟨s,d⟩ := T.supported.relocate
    (((P.supported.prod R.supported).prod a.supported).prod
      ((X.supported.prod Y.supported).prod (du.prod dz)))
  have dp := d.fst.fst.fst
  have dr := d.fst.fst.snd
  have da := d.fst.snd
  have dx := d.snd.fst.fst
  have dy := d.snd.fst.snd
  let Q := s • T
  have hi := A.zscore (l := l) P Q f.dual (s • H) hu (Cut.ZRep.std _ X) (by
    intro i
    rw [← sp.patch (hui i).1 s dp (d.snd.snd.fst.apply i), ← sp.patch hh.has s dp dx]
    exact (high_iff_score.mp hh).2 (hui i).1 (hui i).2)
  have lo := A.zscore (l := l') R Q f.dual (s • H) hz (Cut.ZRep.std _ Y) (by
    intro i
    rw [← sp.patch (hzi i).1 s dr (d.snd.snd.snd.apply i), ← sp.patch hy s dr dy]
    exact via.score_seed _ (hzi i).1 (hzi i).2)
  have sep {α : Type} [MulAction Sym α] {b : α} (db : Apart Q b) :
      Apart (A.zObj 1 Q, (s • H).map (zStd 1)) b := by
    have ds := (sp.sep w.mobile db).symm
    exact (ds.fst.stdIvl.prod ds.snd.stdCut).symm
  have pivot := ha.through (A.has_ztri ..) (A.has_ztri ..) (carry Q dp dr f.dual)
    ((sp.has_smul w.mobile s).map _) (A.bare_zObj ..) hx hy' le_sup_left le_sup_right
    (sep (w.mobile.dzo dp)) (sep (w.mobile.dzo dr)) (sep da) (sep dx.stdCut)
    (w.mobile.dzo dy.stdCut.symm).symm
  apply Cut.gap_nonpos.mp
  apply strictRate hl
  change std 1 l * (a.image x).gap y ≤ _
  calc
    _ = std 1 l * (x.rk - (x ⊓ a.rev.image y).rk) := by rw [ha.gap_adj hx hy', Cut.gap_def]
    _ ≤ _ := by
      rw [Cut.gap_eq]
      refine le_trans ?_ (pivot.trans lo)
      have bound := neg_le_neg hi
      rw [← mul_neg, neg_sub, neg_sub] at bound
      exact bound

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
