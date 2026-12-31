module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Cast

/-!
# Finite-level slit rules and their limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


namespace Stage

open _root_.MeasureTheory Filter _root_.Topology

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {I C : Type} (X : Stage K I C)

/-- Like `Eye` without the rank formula; plain monotonicity. -/
structure Rough (w : Shape I) (v : Magazine C) (S : Site K) (i j : I) where
  slit : Light K → X.L
  mono (F G) (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
    (le : F ≤ G) : slit F ≤ slit G
  press (F G Y) (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
    (hy : Y.Away) (h : F.Clears G Y) (hd : w j ≤ S.depth Y) : slit F ≤ slit G
  free (F) (hf : S.Covers (w i) (w j) F) (x) (hx : X.Built ∅ Set.univ x) :
    rk (slit F ⊓ x) = rk (slit F) * rk x
  packet (F) (hf : S.Covers (w i) (w j) F) (k c) (A : Light K) (ha : A.mass ≤ v c) :
    rk (slit F ⊓ X.packet k c A) = rk (slit F) * rk (X.packet k c A)
  slide (c) (A F Y H : Light K) (ha : A.mass ≤ v c) (hf : F.mass ≤ v c)
      (hy : S.Covers (w i) (w j) (H+Y)) (h : A.Clears F Y) :
    X.packet i c A ⊓ slit (H+Y) ≤ X.packet j c F ⊔ slit H
  reverse (c) (A F Y : Light K) (ha : A.mass ≤ v c) (hf : F.mass ≤ v c)
      (hy : S.Covers (w i) (w j) Y) (h : A.Clears F Y.back) :
    X.packet j c A ⊓ slit Y ≤ X.packet i c F


namespace Cast

variable {Ω : Type} {U : UFrame Ω} {Y : Ω → Stage K I C} (Z : Cast U Y)

omit [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] in
lemma packet_map (i c A) : Z.packet i c A = Z.map (fun n => (Y n).packet i c A) :=
  Z.plays _

variable {w : Shape I} {v : Magazine C} {S : Site K} {i j : I}
    (P : ∀ n, (Y n).Rough w v S i j)

def rough : Z.Rough w v S i j where
  slit F := Z.map (fun n => (P n).slit F)
  mono _ _ hf hg le := Z.mono fun n => (P n).mono _ _ hf hg le
  press _ _ _ hf hg hy h hd := Z.mono fun n => (P n).press _ _ _ hf hg hy h hd
  free F hf x hx := by
    obtain ⟨_,h,rfl⟩ := hx.script
    rw [Z.reads]
    exact Z.independent fun n => (P n).free _ hf _ ((Y n).built_read h)
  packet _ hf _ _ _ ha := by
    rw [Z.packet_map]
    exact Z.independent fun n => (P n).packet _ hf _ _ _ ha
  slide _ _ _ _ _ ha hf hy h := by
    rw [Z.packet_map,Z.packet_map,Z.inf_map,Z.sup_map]
    exact Z.mono fun n => (P n).slide _ _ _ _ _ ha hf hy h
  reverse _ _ _ _ ha hf hy h := by
    rw [Z.packet_map,Z.packet_map,Z.inf_map]
    exact Z.mono fun n => (P n).reverse _ _ _ _ ha hf hy h

lemma eye (rank : ∀ F, S.Covers (w i) (w j) F →
    Tendsto (fun n => rk ((P n).slit F)) U.f (𝓝 (S.toll F / w i))) :
    Nonempty (Z.Eye w v S i j) := by
  let R := Z.rough P
  have e F (hf : S.Covers (w i) (w j) F) : rk (R.slit F) = S.toll F / w i :=
    tendsto_nhds_unique (Z.rank _) (rank _ hf)
  refine ⟨{ R with rank := e, mono := ?_ }⟩
  intro F G hf hg le
  let J : Light K := ⟨F.pr ⊓ G.pr,F.continuous.min G.continuous⟩
  have a : J ≤ F := fun _ => min_le_left ..
  have t : S.toll J = S.toll F := integral_congr_ae
    (S.ae_vol.mono fun z hz => min_eq_left (le z hz))
  have hj := hf.smaller a
  rw [← eq_of_le_of_rk_ge (R.mono _ _ hj hf a) (by rw [e _ hf,e _ hj,t])]
  exact R.mono _ _ hj hg fun _ => min_le_right ..

end Cast

end Stage

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
