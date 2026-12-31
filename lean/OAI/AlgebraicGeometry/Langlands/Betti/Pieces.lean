module

public import OAI.AlgebraicGeometry.Langlands.Betti.Bt
public import OAI.AlgebraicGeometry.Langlands.Betti.SplitCover
public import OAI.AlgebraicGeometry.Langlands.Betti.Value

/-!
# Cohomology on disjoint unions and point
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

namespace SplitCover

open Form

variable {X : Type} [TopologicalSpace X] [PlotSpace X]
  {ι : Type*} {U : ι → Type} [∀ i, TopologicalSpace (U i)] [∀ i, PlotSpace (U i)]
  {f : ∀ i, U i → X} (h : SplitCover f)
  {n p : ℕ}

lemma cocycle_iff {a : Form X} :
    Cocycle n a ↔ ∀ i, Cocycle n (pull (h.holo i) a) :=
  ⟨fun ha _ => ha.pull _, fun he =>
    ⟨h.band_iff.mpr (fun i => (he i).grade), h.ext (fun i =>
      by rw [pull_d, map_zero]; exact (he i).closed)⟩⟩

end SplitCover

namespace SplitPieces

open Form

variable {X : Type} [TopologicalSpace X] [PlotSpace X]
  {ι : Type*} {U : ι → Type} [∀ i, TopologicalSpace (U i)] [∀ i, PlotSpace (U i)]
  {f : ∀ i, U i → X} (h : SplitPieces f)
  {n p : ℕ}

lemma zero (x : H X n) (hx : ∀ i, pullH (h.holo i) n x = 0) :
    x = 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  simp only [pullH_cls, cls_eq_zero] at hx
  choose b hb using hx

  obtain ⟨c,hc⟩ := h.exists_pull b
  exact (cls_eq_zero _).mpr ⟨c,h.ext (fun i => by rw [pull_d, hc, hb])⟩

lemma eq {x y : H X n}
    (e : ∀ i, pullH (h.holo i) n x = pullH (h.holo i) n y) : x = y :=
  sub_eq_zero.mp (h.zero _ (fun _ => by rw [map_sub, e, sub_self]))

lemma exists_filH (a : ∀ i, H (U i) n) (ha : ∀ i, a i ∈ filH (U i) n p) :
    ∃ b ∈ filH X n p, ∀ i, pullH (h.holo i) n b = a i := by
  choose x hx hc he using fun i => (mem_filH _).mp (ha i)
  obtain ⟨y,hy⟩ := h.exists_pull x
  have H : Cocycle n y := h.cocycle_iff.mpr (fun i => by rw [hy]; exact hc i)
  refine ⟨cls y H, cls_mem_filH _ (h.band_iff.mpr (fun i => by rw [hy]; exact hx i)), fun i => ?_⟩
  rw [pullH_cls, ← he]
  exact cls_congr (hy i)

lemma bijective (n : ℕ) :
    Function.Bijective (fun x i => pullH (h.holo i) n x) := by
  refine ⟨fun _ _ e => h.eq (fun i => congrFun e i), fun a => ?_⟩
  obtain ⟨b,_,hb⟩ := h.exists_filH (p := 0) a (fun i => by rw [filH_zero]; trivial)
  exact ⟨b, funext hb⟩


lemma filH_iff (x : H X n) :
    x ∈ filH X n p ↔ ∀ i, pullH (h.holo i) n x ∈ filH (U i) n p := by
  refine ⟨fun hx i => pullH_fil _ hx, fun hx => ?_⟩
  obtain ⟨b,hb,e⟩ := h.exists_filH _ hx
  rwa [← h.eq e]

end SplitPieces

namespace Form

variable {X : Type} [TopologicalSpace X] [PlotSpace X]

lemma cls_zero_inj {a b : Form X} (ha : Cocycle 0 a) (hb : Cocycle 0 b)
    (e : cls a ha = cls b hb) : a = b :=
  sub_eq_zero.mp ((cls_zero_iff (ha.sub hb)).mp (by rw [cls_sub ha hb, e, sub_self]))

lemma unit_inj (x : X) : Function.Injective (fun z : ℂ => z • (H X).one) := by
  intro a b e
  change a • cls (1 : Form X) .one = b • cls (1 : Form X) .one at e
  rw [← cls_smul, ← cls_smul] at e
  have h := congrArg (valAt x) (cls_zero_inj _ _ e)
  simpa using h

lemma eq_scalar [Subsingleton X] (x : X) (a : Form X) : a = valAt x a • 1 := by
  rw [← pull_const]
  exact (pull_id a).symm.trans (pull_congr _ _ (funext fun _ => Subsingleton.elim ..) a)


lemma point [Subsingleton X] (x : X) : (H X).Point := by
  refine ⟨⟨unit_inj x, ?_⟩, ?_⟩
  · intro y
    obtain ⟨a,ha,rfl⟩ := exists_cls y
    refine ⟨valAt x a, ?_⟩
    change _ • cls 1 .one = _
    rw [← cls_smul]
    exact cls_congr (eq_scalar x a).symm
  · intro i hi
    have h (y : H X i) : y = 0 := by
      obtain ⟨a,ha,rfl⟩ := exists_cls y
      have e : a = 0 := by
        rw [← proj_eq ha.grade, eq_scalar x a, map_smul,
          proj_eq_zero one_mem_grade hi.symm, smul_zero]
      subst a
      exact cls_zero ..
    exact ⟨fun y z => (h y).trans (h z).symm⟩

end Form

namespace Bt
variable {ι : Type} {X : Over (spec ℂ)} {Y : ι → Over (spec ℂ)}
    {f : ∀ i, Y i ⟶ X}

lemma splitPieces (h : Pieces f) : SplitPieces (fun i => An.map (f i)) where
  toSplitCover := SplitCover.of_localIso (fun i => An.localIso_open (h.openImm i)) (by
    intro x
    obtain ⟨i,hi⟩ := h.cover x.pt
    exact ⟨i, by rw [An.range_map_open (h.openImm i)]; exact hi⟩)
  inj i := An.map_injective (h.openImm i).mono
  unique {i j} x y e := by
    by_contra ne
    exact Set.disjoint_left.mp (h.disjoint ne) (Set.mem_range_self x.pt)
      ⟨y.pt, congrArg An.pt e.symm⟩


lemma pieces (h : Pieces f) (n) : Function.Bijective (theory.piecesMap f n) :=
  (splitPieces h).bijective n

lemma pieces_fil (h : Pieces f) {n p} (x : Bt X n) :
    x ∈ fil X n p ↔ ∀ i, pull (f i) n x ∈ fil (Y i) n p :=
  (splitPieces h).filH_iff x

lemma point : (Bt (basePt ℂ)).Point := by
  have : Subsingleton (An (basePt ℂ)) :=
    ⟨fun x y => An.ext (x.over.trans y.over.symm)⟩
  exact Form.point (⟨𝟙 _,rfl⟩ : An (basePt ℂ))

end Bt
end OAI.AlgebraicGeometry.Langlands.Betti
