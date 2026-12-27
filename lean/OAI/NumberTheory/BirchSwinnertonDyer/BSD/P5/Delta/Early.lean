module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Records

/-!
# No germ kernel at the bottom

For each analytic recurrence, disk cohomology vanishes also in degree one.
Pivot germ monicity suffices.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits BSD Depth P3 Paired Vol Germ

section
variable {C : Type*} [Category* C] [Abelian C] {X Y Z W : C}

private lemma monoMat (h : IsZero X) (s : BinSum X Y) (t : BinSum Z W)
    (a : X ⟶ Z) (b : Y ⟶ Z) (c : X ⟶ W) (d : Y ⟶ W) (m : Mono b) :
    Mono (s.mat t a b c d) := by
  have : Mono s.snd := ⟨fun _ _ e => s.hom_ext (h.eq_of_tgt _ _) e⟩
  suffices Mono (s.mat t a b c d ≫ t.fst) from mono_of_mono _ t.fst
  rw [s.mat_fst, h.eq_of_src a 0, s.desc_right]
  infer_instance

private lemma vanish (Q : Pair C ℤ) (n : ℤ) (h : IsZero (Q.R (n-1))) (m : Mono (Q.blocks.p n)) :
    IsZero (Q.complex.homology n) := by
  have : Mono (Q.complex.sc n).g := by
    change Mono (Q.complex.d n ((ComplexShape.up ℤ).next n))
    rw [show (ComplexShape.up ℤ).next n = n + 1 by simp]
    rw [Q.complex_d]
    exact monoMat h _ _ _ _ _ _ (by infer_instance)
  exact Q.complex.exactAt_iff_isZero_homology n |>.mp <|
    ((Q.complex.sc n).exact_iff_mono (by
      rw [← cancel_mono (Q.complex.sc n).g, ShortComplex.zero, zero_comp])).mpr this

end

open P4 P4.Invariant OpenPort Common

private lemma pivot {C : Context} {s} {R : BundlePair C} (h : Posture C s R)
    (b : PV.Bounds h.plane) (i : Precision.Index) (D : Disk)
    (n : ℤ) (hn : IsZero (R.R (n-1))) :
    IsZero ((coho (growth (O i D)) n).obj R) :=
  IsZero.of_iso
    (vanish (h.pair.map (O i D)) n ((O i D).map_isZero (h.zero _ hn)) (h.mono i D b n))
    (h.compare (.plain D) n).some.symm

public lemma early {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (i : Precision.Index) (D : Disk) (U : Entries S) (n : ℤ) (hn : n ≤ 1) :
    IsZero ((coho (growth (O i D)) n).obj ((analyticY d S hs).obj U)) := by
  rcases U with ⟨X,hx⟩
  obtain ⟨s, b⟩ := Datum.booklet B hs hx (Datum.whole_idem X)
  change IsZero ((coho (growth (O i D)) n).obj (d.folio hs hx))
  rw [← d.leaf_one]
  exact pivot (b.posture d) (b.bounds d) i D n
    ((analyticY_ready d S hs).zero ⟨X,hx⟩ _ (by omega))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
