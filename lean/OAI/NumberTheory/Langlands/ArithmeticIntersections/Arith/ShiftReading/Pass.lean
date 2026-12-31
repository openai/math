module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-!
# Transport shifted-window readings by Passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  {A B : ∀ i, (R i).Bundle} {X Y : S.Bundle}
  (a : Bridge p A X) (b : Bridge p B Y)
  {s t : ℝ}

abbrev move (s : ℝ) :
    Bridge p (fun i => (A i).tensor ((v i).lineBundle s)) (X.tensor (w.lineBundle s)) :=
  a.tensor (br.line s)

private theorem send_trans :
    (move br a s).mor (move br a t)
      (fun i => (v i).trans s t (A i).obj) =
      w.trans s t X.obj := by
  unfold move Place.trans
  rw [Bridge.mor_tMap, Bridge.mor_aid, br.mor_step]

private theorem send_raise :
    a.mor (move br a s) (fun i => (v i).raise s (A i).obj) = w.raise s X.obj := by
  unfold Place.raise
  rw [a.mor_seq (move br a 0), br.shiftUnit_mor, send_trans]

private theorem send_lower :
    (move br a s).mor a (fun i => (v i).lower s (A i).obj) = w.lower s X.obj := by
  apply (w.shiftUnit X.obj).inv_monic.cancel.mp
  unfold Place.lower
  rw [← br.shiftUnit_mor a, ← Bridge.mor_seq]
  simp only [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  rw [send_trans, br.shiftUnit_mor, IsoA.hom_inv, Mor.seq_aid]

private def tip {T : Arith} (u : T.Place) [u.Central] (A : T.Bundle) (s : ℝ) :
    IsoA (u.atL A.inB) (u.atL (A.tensor (u.lineBundle s)).inB) where
  hom := (u.atLShift A s).hom
  inv := (u.atLShift A s).inv
  hom_inv := (u.atLShift A s).hom_inv
  inv_hom := (u.atLShift A s).inv_hom

variable [GoodModelAPI] [∀ i, (v i).Central] [w.Central]

private theorem send_inverse
    (e : ∀ i, IsoA ((v i).atL (A i).inB) ((v i).atL (B i).inB))
    (j : IsoA (w.atL X.inB) (w.atL Y.inB))
    (he : br.LMaps a b (fun i => (e i).hom) j.hom)
    (cost : ∀ i, (v i).HasBound (e i).inv s) :
    br.LMaps b a (fun i => (e i).inv) j.inv := by
  obtain ⟨g,h⟩ := br.exists_LMaps b a (Filter.Eventually.of_forall cost)
  have hg : g ≫ₐ j.hom = aid _ :=
    ((h.seq he).congr (.of_forall fun i => (e i).inv_hom)).unique (br.LMaps_aid b)
  have eq : g = j.inv := by
    simpa [Mor.seq_assoc] using congrArg (· ≫ₐ j.inv) hg
  exact eq ▸ h

private theorem send_tip :
    br.LMaps a (move br a s) (fun i => (tip (v i) (A i) s).hom) (tip w X s).hom ∧
    br.LMaps (move br a s) a (fun i => (tip (v i) (A i) s).inv) (tip w X s).inv := by
  rcases le_total 0 s with hs | hs
  · refine (fun h => ⟨h, send_inverse br a (move br a s) _ (tip w X s) h
      (fun i => (v i).hasBound_atLShift_inv (A i) s)⟩) ?_
    have r := br.LMaps_mor a (move br a s) (fun i => (v i).raise s (A i).obj)
    have g : (tip w X s).hom = w.ambToL (w.raise s X.obj) := hom_nonneg X hs
    rw [send_raise, ← g] at r
    exact r.congr (.of_forall fun i => (hom_nonneg (A i) hs).symm)
  · refine (fun h => ⟨send_inverse br (move br a s) a
      (fun i => (tip (v i) (A i) s).symm) (tip w X s).symm h
      (fun i => (v i).hasBound_atLShift_hom (A i) s), h⟩) ?_
    have r := br.LMaps_mor (move br a s) a (fun i => (v i).lower s (A i).obj)
    have g : (tip w X s).inv = w.ambToL (w.lower s X.obj) := inv_nonpos X hs
    rw [send_lower, ← g] at r
    exact r.congr (.of_forall fun i => (inv_nonpos (A i) hs).symm)

variable {a b br} {f : ∀ i, (v i).Lhom (A i) (B i)} {g : w.Lhom X Y}

private theorem send_integral
    (h : br.LMaps a b f g)
    (hf : ∀ i, (v i).HasBound (f i) (t - s)) (hg : w.HasBound g (t - s)) :
    br.formalMor (move br a s) (move br b t) (fun i => integral (hf i)) =
      integral hg := by
  have hh := (send_tip (s := s) br a).2.seq (h.seq (send_tip (s := t) br b).1)
  have wEq := (br.LMaps_formal (move br a s) (move br b t)
    (fun i => integral (hf i))).unique
      (hh.congr (.of_forall fun i => (conjugate (hf i)).symm))
  exact (formalToL_injective (v := w) (A := X.shift w s) (B := Y.shift w t))
    (Eq.trans wEq (conjugate hg).symm)

theorem send_read
    (h : br.LMaps a b f g)
    (hf : ∀ i, (v i).HasBound (f i) (t - s)) (hg : w.HasBound g (t - s)) (d : ℝ) :
    br.mor (a := -d) (b := 0) (c := -d) (d := 0)
      (move br a s) (move br b t) (fun i => read (hf i) d) =
      read hg d :=
  congrArg ((win d).map) (send_integral h hf hg)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading
