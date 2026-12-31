module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Hearing

/-! Finite-level kernel equations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP
open scoped LiftChain
section
variable {R : Type} [Ring R] {V E : Type} {x y : E → V}

lemma RawTest.incides (D : RawTest R x y) (e : E)
    (a : D.t (x e) ⟶l D.w e) (b : D.t (y e) ⟶l D.w e)
    (ha : a.comp (D.out (x e)) = (D.aw e).comp (D.xa e))
    (hb : b.comp (D.out (y e)) = (D.bw e).comp (D.yb e))
    (n z) (hz : z ∈ D.goal n) :
    (a.f n).H 1 (z (x e)) = (b.f n).H 1 (z (y e)) := by
  have two {X Y Z : LiftChain R} (f : X ⟶l Y) (g : Y ⟶l Z) (u) :
      ((g.comp f).f n).H 1 u = (g.f n).H 1 ((f.f n).H 1 u) :=
    DFunLike.congr_fun ((g.f n).comp_H (f.f n) 1) u
  obtain ⟨v,m,out⟩ := (D.mem_goal ..).mp hz
  obtain ⟨_,_,_,_,mat⟩ := m e
  rw [← out, ← out, ← two, ← two, ha, hb, two, two, ← mat.cls_a, ← mat.cls_b,
      DC.Hom.H_cls _ _ mat.da, DC.Hom.H_cls _ _ mat.db, mat.main]

end
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {Q : Bench A p I} {ok : Holes → Holes → Prop}

open scoped NNReal

namespace Bench



section
variable {R : Type} [Ring R] {N M O : Node K R} {i j k : Holes}

def stringH (a : Beam N i M j) (n : ℕ) := (a.slot.f n).H 1

lemma string_comp (a : Beam N i M j) (b : Beam M j O k) (n x) :
    stringH (b.comp a) n x = stringH b n (stringH a n x) :=
  DFunLike.congr_fun ((b.slot.f n).comp_H (a.slot.f n) 1) x

end

lemma twang (Q : Bench A p I) (e : Edge Q.J) (n) (x : Q.Warm n)
    (hx : x ∈ Q.rawTest.goal n) :
    stringH (Q.instant e Q.cold) n (x e.x) =
      stringH (Q.dart e Q.cold Q.cold) n (x e.y) := by
  have l : (Q.instant e Q.cold).comp (Q.restore e.x Q.cold) =
      (Q.east e Q.cold).comp (Q.left e Q.cold) := by
    rw [instant,east,Beam.comp_assoc,Beam.comp_assoc,Q.growX_left]
  have r : (Q.dart e Q.cold Q.cold).comp (Q.restore e.y Q.cold) =
      (Q.west e Q.cold Q.cold).comp (Q.right e Q.cold) := by
    rw [dart,west,Beam.comp_assoc,Beam.comp_assoc,Q.growY_right]
  exact Q.rawTest.incides e (Q.instant e Q.cold).slot (Q.dart e Q.cold Q.cold).slot
    (congrArg Beam.slot l) (congrArg Beam.slot r) n x hx

open scoped Tower
namespace IntervalPitch
variable {h : ℝ≥0} (c : Q.IntervalPitch ok h)


def pair (e : Edge Q.J) :
    ((Q.vx e.x).slot Q.twice.day).H 1 ⟶t
      (((Q.vx e.x).slot Q.day).H 1).prod (((Q.y e).slot (Q.twice.hot h)).H 1) :=
  Tower.Hom.prod (((Q.vx e.x).up c.g.toRig.dDay).slot.H 1)
    ((Q.twice.pitch e h).slot.H 1)

lemma pair_split (e : Edge Q.J) (n) (x : Q.twice.Warm n)
    (hx : x ∈ Q.twice.rawTest.goal n)
    (ax : Q.shave n (Q.release n x) e.x = 0)
    (ay : Q.shave n (Q.release n x) e.y = 0) :
    (c.pair e).f n (Q.twice.shave n x e.x) = 0 := by
  have i := Q.day_le_cold.trans Q.cold_le_twice
  have vanish (j) (z : Q.shave n (Q.release n x) j = 0) : stringH ((Q.vx j).up i) n (x j) = 0 := by
    erw [← Node.up_trans _ Q.cold_le_twice Q.day_le_cold, string_comp]
    exact z
  apply Prod.ext
  · change stringH ((Q.vx e.x).up c.g.toRig.dDay) n
      (stringH ((Q.vx e.x).up Q.twice.day_le_cold) n (x e.x)) = 0
    erw [← string_comp,Node.up_trans]
    exact vanish e.x ax
  · change stringH (Q.twice.strike e (Q.twice.hot_le_day (h:=h))) n
      (stringH ((Q.twice.vx e.x).up Q.twice.day_le_cold) n (x e.x)) = 0
    rw [← string_comp, ← Q.twice.instant_strike e _ _ _ Q.twice.hot_le_cold,
        string_comp,Q.twice.twang e n x hx,← string_comp,
        c.two.toRig.fits_dart e c.two.access.cold c.fee i Q.twice.hot_le_cold,
        string_comp]
    erw [vanish e.y ay, map_zero]

lemma pair_zero (e : Edge Q.J) (n) (x : Q.twice.Warm n)
    (hx : x ∈ Q.twice.rawTest.goal n)
    (hy : Q.shave n (Q.release n x) = 0) :
    (c.pair e).f n (Q.twice.shave n x e.x) = 0 :=
  c.pair_split e n x hx (congrFun hy _) (congrFun hy _)

lemma pair_kernel {R : Type} [Ring R] {X Y Z : Tower R} (p : ℕ)
    (f : X ⟶t Y) (g : X ⟶t Z)
    (h : ∀ x, f.L p x = 0 → g.L p x = 0 → x = 0) :
    Injective ((f.prod g).L p) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => h x ?_ ?_
  · change ((Tower.fst _ _).comp (f.prod g)).L p x = 0
    rw [Tower.Hom.comp_L,LinearMap.comp_apply,hx,map_zero]
  · change ((Tower.snd _ _).comp (f.prod g)).L p x = 0
    rw [Tower.Hom.comp_L,LinearMap.comp_apply,hx,map_zero]

lemma pair_inj (e) : Injective ((c.pair e).L p) := by
  unfold pair
  exact pair_kernel _ _ _ (c.joint e)

end IntervalPitch
end Bench


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
