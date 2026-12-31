module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.TrianglesTheorem
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TriProof.FromPieces
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Triangle guard via Grip probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open TriProof
open Real (exp)

variable {E : Point} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {P : Packets K} {b : ℕ → ℝ} {F : Fabric E.R (Paint K)}

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma ofProbe {p : Seam K} {x y : TimeGroup K} {v : ℝ}
    (hv : 0 < v) (le : v ≤ p.flip (y * x⁻¹)) :
    0 < p (x * y⁻¹) ∧
      exp y.1.toAdd * v ≤ exp x.1.toAdd * p (x * y⁻¹) := by
  have h := mul_le_mul_of_nonneg_left le (Real.exp_pos y.1.toAdd).le
  rw [p.scale_flip] at h
  exact ⟨pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) hv).trans_le h)
    (Real.exp_pos _).le, h⟩

private lemma jawGrip {a b f : Seam K} {x : TimeGroup K} {p q : Anchor K}
    (tri : Triad a b f) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hle : ∀ y, p y ≤ a.flip (y * x⁻¹)) (hle' : ∀ z, q z ≤ b.flip (z * x⁻¹)) :
    f.Grip (Pole.anchor p) (Pole.anchor q) := by
  refine ⟨_,_,hp,hq,rfl,rfl,?_⟩
  intro y z hy hz
  obtain ⟨ha,le⟩ := ofProbe hy (hle y)
  obtain ⟨hb,le'⟩ := ofProbe hz (hle' z)
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos y.1.toAdd)
  apply le_trans _ (tri x y z ha hb)
  have h : y.1.toAdd + -(y * z⁻¹).1.toAdd = z.1.toAdd := by
    change y.1.toAdd + -(y.1.toAdd + -z.1.toAdd) = _
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  rw [mul_add,mul_add,← mul_assoc,← Real.exp_add,h]
  exact add_le_add le le'

private lemma pieces (jaw : JawAPI K) (guard : F.GuardGrip)
    {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {p q f : Seam K} (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (tri : Triad p q f) :
    Pieces F (P.bed b) i j k p.flip q.flip (seam j k f) := by
  intro ε m he hm
  obtain ⟨u,hu,c,hc,d,J⟩ := jaw.jaw p hp ε he
  obtain ⟨v,hv,c',hc',d',L⟩ := jaw.jaw q hq ε he
  obtain ⟨n,X,s,sep,h⟩ := jaw.probes (Filter.inter_mem hu hv) (lt_min hc hc') hm 0
  refine ⟨n,fun i => Pole.anchor (X i),by simpa, ?_,?_⟩
  · intro a a' ne
    simp [← Pole.anchor_inf, sep ne]
  intro a
  obtain ⟨x,nip,-⟩ := (h a).2.2
  obtain ⟨Y,yn,mY,le,-,grip⟩ := J x
  obtain ⟨Z,zn,mZ,le',-,grip'⟩ := L x
  refine ⟨Pole.anchor Y, Pole.anchor Z, (Pole.anchor_nonneg _).mpr nip.nn,
    (Pole.anchor_nonneg _).mpr yn, (Pole.anchor_nonneg _).mpr zn, by simpa, by simpa, ?_,?_,
    guard hjk hf (jawGrip tri yn zn le le')⟩
  · rw [Seam.seam_flip]
    exact guard hij hp (grip _ ⟨nip.nn, fun z => (nip.le z).trans (min_le_left ..),
      fun z hz => (nip.near z hz).1⟩)
  · rw [Seam.seam_flip]
    exact guard hik hq (grip' _ ⟨nip.nn, fun z => (nip.le z).trans (min_le_right ..),
      fun z hz => (nip.near z hz).2⟩)

theorem trianglesTheorem : Fabric.TrianglesTheorem := by
  intro E K _ _ _ _ _ _ F P b k jaw hb loupe polished loom boost bounds inv guard
  let c : Crew F (P.bed b) (shortRoad K) k :=
    ⟨rfl, fun i => (hb i).le, loom, bounds, boost, inv,
      fun hl d => (polished.slot hl.forest.finite (loom.reg hl.forest) d).finite 0,
      fun hl d => (polished.slot hl.forest.finite (loom.reg hl.forest) d).stone 0⟩
  intro i j k hij hik hjk p q f hp hq hf cp cq tri
  rw [← p.seam_flip, ← q.seam_flip]
  refine loupe.guard loom.pos (seam_nonneg hf) (fun d => ?_)
  exact c.zero ⟨⟨hij.symm, p.flip_nonneg.mpr hp, p.compact_flip cp⟩,
    ⟨hik.symm, q.flip_nonneg.mpr hq, q.compact_flip cq⟩, hjk⟩
    (pieces jaw guard hij hik hjk hp hq hf tri) _ le_rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
