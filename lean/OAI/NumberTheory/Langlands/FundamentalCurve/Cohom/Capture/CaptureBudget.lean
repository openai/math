module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture.CapturePull

/-!
# Pair budget
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Capture

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}
  {S : Arith}
  {P : PrimePlaces S} {r : ℝ} {a : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : a.Label G} {F : Filter (Profile G)}
  (c : Capture i t l F)
  [LengthComplete H] [S.Coherent]

private theorem kernel {C D : Ac} [Abel C] [Abel D] {J : AF C D}
    (h : J.Exact) {X Y : C} (M : Sb X) (g : Mor M.obj Y) :
    ∃ f : Mor (J.sub M).obj (J Y),
      (J.sub M).incl.push f.ker = J.sub (M.incl.push g.ker) := by
  let e := (J.sub M).incl_monic.iso (h.map_monic M.incl_monic) (J.sub M).range_incl
  have he : (J.sub M).incl = e.hom ≫ₐ J.map M.incl :=
    (Mor.Monic.iso_hom ..).symm
  refine ⟨e.hom ≫ₐ J.map g,?_⟩
  rw [he,Mor.seq_push, ← Mor.pull_bot,Mor.seq_pull,e.hom_epic.push_pull,
    Mor.pull_bot,h.sub_push,h.sub_ker]

private theorem sees {Z : H} {W : S.C} {w} (hw : 0 < w)
    (e : IsoA (c.J Z) W) {X : H} {M : Sb (i X)}
    {f : Mor Z (t.T hw ⊗ₒ X)} {D : Sb Z} (hle : D ≤ f.pull (c.still hw M)) :
    l.source.Obs F w (c.φ.sub M)
      ((c.J.atMor e (c.slit hw X) f).push (c.J.atSub e D)) := by
  rw [← c.exactJ.atSub_push]
  exact (c.obs ..).mp (Mor.push_le_iff.mpr hle)


theorem pair {p q} (hp : p ≠ q) {u v z}
      (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (h : u ≤ z) (h' : v ≤ z)
      {X} {M N : Sb (i X)} {Y : R.C} {g : Mor M.obj Y} (hg : M.incl.push g.ker = N) :
    (len H).sb ((c.still hu M).prod (c.still hv M) ⊓
      (bip.desc (t.rad p hu hz ▷ₐ X) (-(t.rad q hv hz ▷ₐ X))).pull (c.still hz N)) ≤
    R.capacity (u + v - z) Y + R.capacity u N.obj + R.capacity v N.obj := by
  let eu := c.slit hu X
  let ev := c.slit hv X
  obtain ⟨f,hf⟩ := kernel c.preserves M g
  rw [hg] at hf
  rw [← c.rank_at (c.J.bipFrame eu ev)]
  refine (c.optic.pair_bound (c.uses p) (c.uses q) hp hu hv h h' hf
    (c.neutral_at ..) ?_ ?_ ?_).trans ?_
  · rw [← c.J.atMor_fst eu ev]
    exact c.sees _ _ (inf_le_left.trans inf_le_left)
  · rw [← c.J.atMor_snd eu ev]
    exact c.sees _ _ (inf_le_left.trans inf_le_right)
  · unfold deltaPair
    erw [← c.at_rad hz p hu h, ← c.at_rad hz q hv h',
      ← AF.atMor_neg, ← c.J.atMor_desc]
    exact c.sees _ _ inf_le_right
  · rw [c.mult,one_mul,c.capacity,c.capacity_sub,c.capacity_sub]
end Capture
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
