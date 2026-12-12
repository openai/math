module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Pair
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Shift
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.RowProperties

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard OAI.NumberTheory.Transcendence.Groups

open DigitWindows PairedData

private theorem tr_coprod (a b c : PairedData) (f : a.W →+ c.W) (g : b.W →+ c.W) :
    (a.prod b).tr c (f.coprod g) = (a.tr c f).prod (b.tr c g) := by
  ext x
  · have h := tr_comp a (a.prod b) c (f.coprod g) (.inl ..)
    rw [tr_inl] at h
    simp at h
    exact DFunLike.congr_fun h.symm x
  · have h := tr_comp b (a.prod b) c (f.coprod g) (.inr ..)
    rw [tr_inr] at h
    simp at h
    exact DFunLike.congr_fun h.symm x

private theorem sumC_eq (K : Region) (I J : Type) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] :
    (copZ K (matFst I J ℤ)).prod (copZ K (matSnd I J ℤ)) =
      (K.sumCLabels I J).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x; apply Prod.ext
  all_goals funext ⟨i,b⟩
  · change copZ _ _ x (i,b) = x (Sum.inl i,b)
    rw [copZ_apply,mv_dbl]
    simp [OAI.NumberTheory.Transcendence.mv_apply,matFst,Fintype.sum_sum_type,Matrix.one_apply]
  · change copZ _ _ x (i,b) = x (Sum.inr i,b)
    rw [copZ_apply,mv_dbl]
    simp [OAI.NumberTheory.Transcendence.mv_apply,matSnd,Fintype.sum_sum_type,Matrix.one_apply]

open Classical in
def cropRaw (a : Arena) (I : Type) [Fintype I] (J K : Region)
    (x : a (CTag I J)) : a (CTag I K) :=
  if h : K ≤ J then DigitBand.crop (B := J.all _) (C := K.all _) (fun _ => h) x
  else Classical.ofNonempty

@[implicit_reducible] def stitch [M : World] {a : ★ Arena} {K : Band} {i j : Ix}
    (x : ((K.wire i).prod (K.wire j)).Register a) : (K.wire (i.sum j)).Register a :=
  ☆(OAI.NumberTheory.Transcendence.Schanuel.Circuit.run (K.sumCLabels i.α j.α).symm.toEquiv x)

@[implicit_reducible] def crop [M : World] {a : ★ Arena} {i : Ix} {J : Band} (K : Band)
    (x : (J.wire i).Register a) : (K.wire i).Register a :=
  ☆(cropRaw a i.α J K x)

/-- Each cut gives the honest chart. -/
private theorem honestSplit (i : FI) (J K L : Region)
    (p : (J.all (i.α × Bool)).Parts (K.all _) (L.all _)) :
    ChartCompatibility (stereo i.α K) (stereo i.α J) (stereo i.α L) p.split
      (DigitWindows.rise _ K J) (DigitWindows.fall _ J L) := by
  exact ⟨p.good,(tr_crise ..).trans p.proj.symm,(tr_cfall ..).trans p.incl.symm⟩

class ExchangeKit (M : World) [Arith M] : Prop where
  stitch_eq {a : ★ Arena} {K : Band} {i j : Ix} (x : ((K.wire i).prod (K.wire j)).Register a) :
    ∃ e : Relabel _ _, e.Mirrors (K.merge i j) ∧ stitch x = e.play x
  crop_eq {a : ★ Arena} {i : Ix} {J K : Band} (h : K ≤ J) (x : (J.wire i).Register a) :
    ∃ (e : Chart _ _ _) (d : Chart _ _ _),
      e.Honest (Band.rise i (J.low K.lo) J) (Band.fall i J (J.high K.lo)) ∧
      d.Honest (Band.rise i K (J.high K.lo)) (Band.fall i (J.high K.lo) (J.high K.hi)) ∧
      crop K x = d.left (e.right x)

theorem ExchangeKit.event : ∀ᵂ M, ExchangeKit M := by
  eventually M =>
  constructor
  all_goals transfer
  · intro a K i j x
    refine ⟨(K.sumCLabels i.α j.α).symm,?_,rfl⟩
    rw [tr_coprod,rawZ,rawZ,tr_copZ,tr_copZ,
      transpose_matInl,transpose_matInr,sumC_eq]
    rfl
  · intro a i J K h x
    erw [cropRaw, dite_eq_left h]
    exact ⟨_,_, honestSplit i _ _ _ _, honestSplit i _ _ _ _,rfl⟩

export ExchangeKit (
  stitch_eq crop_eq)

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
