module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Glass
public import OAI.NumberTheory.Langlands.BTGaussian
import OAI.Probability.Langlands.Call

/-! # Operations on local transport -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
open Filter ProbabilityTheory
open scoped _root_.Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {A C : ∀ i, Row (R i).B} {B D : Row S.B}
  (br : PlaceBridge p v w) (q : RowBridge p A B)

lemma BoundPair.grow_le [GoodModelAPI] {br : PlaceBridge p v w} {q : RowBridge p A B} {x y}
    (h : br.BoundPair q x y) :
    ∃ a b X, a ≤ b ∧ x = (fun i => (v i).grow a b (A i).bdl (X i)) ∧
      y = w.grow a b B.bdl (br.win q a b X) := by
  obtain ⟨a,b,h'⟩ := h.bounds
  obtain ⟨X,hX⟩ := h.grow_form (h'.weaken (min_le_left a b) le_rfl)
  exact ⟨_,_,X,min_le_right ..,hX⟩

section
variable [HaveSys]

lemma loc_grow {a b} (h : a ≤ b)
    (X : ∀ i, Sb ((v i).reduce a b (A i).bdl.obj)) :
    br.Loc q (fun i => ((v i).grow a b (A i).bdl (X i)).pt)
      (w.grow a b B.bdl (br.win q a b X)).pt := by
  intro ε hε
  exact ⟨_,_,X,h,.of_forall fun _ => by simpa,by simpa⟩

variable [GoodModelAPI]

variable {br} {q} {d : RowBridge p C D}
  {x x' : ∀ i, (v i).system (A i)} {y y' : w.system B}
  {u : ∀ i, (v i).system (C i)} {z : w.system D}

lemma loc_iff :
    br.Loc q x y ↔ br.glass.Rel A B q x y := by
  rw [Glass.rel_iff]
  constructor
  · intro h ε hε
    obtain ⟨a,b,X,_,hx,hy⟩ := h ε hε
    exact ⟨_,_,.grow ..,hy,hx⟩
  · intro h ε hε
    obtain ⟨_,_,h,hy,hx⟩ := h ε hε
    obtain ⟨a,b,X,hab,rfl,rfl⟩ := BoundPair.grow_le (q := q) h
    exact ⟨_,_,X,hab,hx,hy⟩

lemma Loc.glass (hx : br.Loc q x y) : br.glass.Rel A B q x y :=
  loc_iff.mp hx

variable (br) (q) in
lemma loc_zero : br.Loc q (fun _ => 0) 0 := loc_iff.mpr .zero

namespace Loc

lemma tendsto_rk (hx : br.Loc q x y) :
    Tendsto (fun i => rk (x i)) U.f (𝓝 (rk y)) :=
  hx.glass.tendsto_rk

lemma tendsto_dist (hx : br.Loc q x y) (hy : br.Loc q x' y') :
    Tendsto (fun i => dist (x i) (x' i)) U.f (𝓝 (dist y y')) :=
  hx.glass.tendsto_dist hy.glass

lemma tendsto_gap (hx : br.Loc q x y) (hy : br.Loc q x' y') :
    Tendsto (fun i => gap (x i) (x' i)) U.f (𝓝 (gap y y')) :=
  hx.glass.tendsto_gap hy.glass

lemma shift (hx : br.Loc q x y) (r : ℝ) :
    br.Loc q (fun i => BT.shift (x i) r) (BT.shift y r) :=
  loc_iff.mpr (hx.glass.shift r)

lemma inf (hx : br.Loc q x y) (hy : br.Loc q x' y') :
    br.Loc q (fun i => x i ⊓ x' i) (y ⊓ y') :=
  loc_iff.mpr (hx.glass.inf hy.glass)

lemma sup (hx : br.Loc q x y) (hy : br.Loc q x' y') :
    br.Loc q (fun i => x i ⊔ x' i) (y ⊔ y') :=
  loc_iff.mpr (hx.glass.sup hy.glass)

lemma mul (hx : br.Loc q x y) (hu : br.Loc d u z) :
    br.Loc (q.prod d) (fun i => (v i).system.mul (x i) (u i)) (w.system.mul y z) :=
  loc_iff.mpr (hx.glass.mul hu.glass)

lemma act (hx : br.Loc q x y) {g : ∀ i, (A i).Iso (C i)} {h : B.Iso D} (hk : q.Akin d g h) :
    br.Loc d (fun i => (v i).system.act (g i) (x i)) (w.system.act h y) :=
  loc_iff.mpr (hx.glass.act g h hk)

lemma interp [BT.AptAPI.{0}] (hx : br.Loc q x y) (hy : br.Loc q x' y') (t : ℝ) :
    br.Loc q (fun i => Langlands.interp (x i) (x' i) t) (Langlands.interp y y' t) :=
  loc_iff.mpr (hx.glass.interp hy.glass t)

lemma mono (hx : br.Loc q x y) (hy : br.Loc q x' y') (h : ∀ᶠ i in U.f, x i ≤ x' i) :
    y ≤ y' := by
  rw [← gap_nonpos]
  exact le_of_tendsto (hx.tendsto_gap hy) (h.mono fun _ hi => gap_nonpos.mpr hi)

lemma agree (hx : br.Loc q x y) (hy : br.Loc q x' y') (h : ∀ᶠ i in U.f, x i = x' i) :
    y = y' :=
  le_antisymm (hx.mono hy <| h.mono fun _ hi => hi.le) (hy.mono hx <| h.mono fun _ hi => hi.ge)

end Loc
end

namespace Sample

open Geometry.Langlands Probability.Langlands

variable {br} [LMS.RevalueAPI.{0}] [GoodModelAPI]
  {e : w.Eval} (s : br.Sample e)

def glass : br.Glass s.V.f Sigma.fst (fun j => j.2.system) e.system where
  src j := j.2.hom
  tgt := e.hom
  rank {A B} q {x y} h := by
    change Tendsto (fun j => rk (j.2.pt (x j.1))) s.V.f (𝓝 (rk (e.pt y)))
    obtain ⟨a,b,X,rfl,rfl⟩ := h.exists_grow
    simp_rw [Place.Eval.rank_pt,Place.Eval.value_grow]
    exact (((q.tendsto_rank.comp s.proj).mul_const _).add
      (s.len q a b X)).div (q.tendsto_rank.comp s.proj) B.dim_ne_zero

variable {s} {q} {d : RowBridge p C D}
  {x x' : ∀ i : (Σ i, (v i).Eval), i.2.system (A i.1)} {y y' : e.system B}
  {u : ∀ i : (Σ i, (v i).Eval), i.2.system (C i.1)} {z : e.system D}

lemma reaches_iff :
    s.Reaches q x y ↔ s.glass.Rel A B q x y := by
  rw [Glass.rel_iff]
  constructor
  · intro h ε hε
    obtain ⟨a,b,X,_,hx,hy⟩ := h ε hε
    exact ⟨_,_,.grow ..,hy,hx⟩
  · intro h ε hε
    obtain ⟨_,_,h,hy,hx⟩ := h ε hε
    obtain ⟨a,b,X,hab,rfl,rfl⟩ := BoundPair.grow_le (q := q) h
    exact ⟨_,_,X,hab,hx,hy⟩

lemma Reaches.glass (hx : s.Reaches q x y) : s.glass.Rel A B q x y :=
  reaches_iff.mp hx

lemma reaches_zero (s : br.Sample e) (q : RowBridge p A B) : s.Reaches q (fun _ => 0) 0 := reaches_iff.mpr .zero

namespace Reaches

lemma tendsto_rk (hx : s.Reaches q x y) :
    Tendsto (fun i => rk (x i)) s.V.f (𝓝 (rk y)) :=
  hx.glass.tendsto_rk

lemma tendsto_dist (hx : s.Reaches q x y) (hy : s.Reaches q x' y') :
    Tendsto (fun i => dist (x i) (x' i)) s.V.f (𝓝 (dist y y')) :=
  hx.glass.tendsto_dist hy.glass

lemma tendsto_gap (hx : s.Reaches q x y) (hy : s.Reaches q x' y') :
    Tendsto (fun i => gap (x i) (x' i)) s.V.f (𝓝 (gap y y')) :=
  hx.glass.tendsto_gap hy.glass

lemma shift (hx : s.Reaches q x y) (r : ℝ) :
    s.Reaches q (fun i => BT.shift (x i) r) (BT.shift y r) :=
  reaches_iff.mpr (hx.glass.shift r)

lemma inf (hx : s.Reaches q x y) (hy : s.Reaches q x' y') :
    s.Reaches q (fun i => x i ⊓ x' i) (y ⊓ y') :=
  reaches_iff.mpr (hx.glass.inf hy.glass)

lemma sup (hx : s.Reaches q x y) (hy : s.Reaches q x' y') :
    s.Reaches q (fun i => x i ⊔ x' i) (y ⊔ y') :=
  reaches_iff.mpr (hx.glass.sup hy.glass)

lemma mul (hx : s.Reaches q x y) (hu : s.Reaches d u z) :
    s.Reaches (q.prod d) (fun i => i.2.system.mul (x i) (u i)) (e.system.mul y z) :=
  reaches_iff.mpr (hx.glass.mul hu.glass)

lemma act (hx : s.Reaches q x y) {g : ∀ i, (A i).Iso (C i)} {h : B.Iso D} (hk : q.Akin d g h) :
    s.Reaches d (fun i => i.2.system.act (g i.1) (x i)) (e.system.act h y) :=
  reaches_iff.mpr (hx.glass.act g h hk)

lemma interp [BT.AptAPI.{0}] (hx : s.Reaches q x y) (hy : s.Reaches q x' y') (t : ℝ) :
    s.Reaches q (fun i => Langlands.interp (x i) (x' i) t) (Langlands.interp y y' t) :=
  reaches_iff.mpr (hx.glass.interp hy.glass t)

lemma mono (hx : s.Reaches q x y) (hy : s.Reaches q x' y') (h : ∀ᶠ i in s.V.f, x i ≤ x' i) :
    y ≤ y' := by
  rw [← gap_nonpos]
  exact le_of_tendsto (hx.tendsto_gap hy) (h.mono fun _ hi => gap_nonpos.mpr hi)

lemma agree (hx : s.Reaches q x y) (hy : s.Reaches q x' y') (h : ∀ᶠ i in s.V.f, x i = x' i) :
    y = y' :=
  le_antisymm (hx.mono hy <| h.mono fun _ hi => hi.le) (hy.mono hx <| h.mono fun _ hi => hi.ge)

end Reaches

lemma Reaches.gaussian (hx : s.Reaches q x y) (hx' : s.Reaches q x' y')
    (hg : ∀ᶠ j in s.V.f, displacement (x j) (x' j) =
      gaussianReal 0 (dist (x j) (x' j) ^ 2).toNNReal) :
    displacement y y' = gaussianReal 0 (dist y y' ^ 2).toNNReal := by
  apply measure_ext_of_callPayoff (integrable_displacement _ _)
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  intro t
  rw [callPayoff_displacement]
  apply tendsto_nhds_unique_of_eventuallyEq (hx'.tendsto_gap (hx.shift t))
    (((continuous_callPayoff_gaussianReal t).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds
        ((continuous_real_toNNReal.tendsto _).comp ((hx.tendsto_dist hx').pow 2))))
  filter_upwards [hg] with j hj
  rw [← callPayoff_displacement,hj]
  rfl

end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
