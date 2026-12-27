module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Runs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortLit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Width

/-!
# Estimates for lit realization

`Glow u v`: family of Atlantic objects with frame tameness
at parameter u, with v at most polynomial in u,
and width (ceilings and floors) exp-linear in v.

Literal tame matrices with drop exp-linear in v yield Runs at
neutral delay in the static realization. In particular Laurent
to Y projections and their section pieces run at neutral delay.
Thus we can transfer arbitrary Runs estimates on locals to the sum
computing a map on Y (with no need to bound maps on Γ).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log

namespace Depth

lemma DRuns.of_level {C : Type*} [Category* C] {R : Type} [AddCommMonoid R]
    [SemilatticeSup R] [RunTag R] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {S : WSys C R} [S.Law]
    {I : Type*} {u v : I → ℝ} {X Y : I → DSeq C} {f : ∀ i, Mat (X i) (Y i)}
    (hx : Format u (fun i => (X i).toShape))
    (hy : Format u (fun i => (Y i).toShape))
    (h : ∀ i, (f i).LevelId) :
    DRuns S u v (fun _ => 0) (fun _ => 0) f := by
  refine ⟨_,Cruise.basic v,?_⟩
  simp only [RunTag.zero]
  exact DWt.levelId hx hy h

variable {I : Type} {u v : I → ℝ}

/-- Literal support at width scale suffices. -/
lemma Visible.dropRuns {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [RankCat C] [CostCat D]
    {T : TameSys C} [T.Law] {V : C ⥤ D}
    {X Y : I → DSeq C} {f : ∀ i, X i ⟶ Y i} {d : I → ℝ}
    (h : Visible T V) (hv : Poly u v)
    (hf : DSeq.Tame T u f) (hd : ExpLin v d) (drop : ∀ i, (f i).Drop (d i)) :
    Runs u v (fun _ => 0) (fun _ => 0) (fun i => (f i).mat.map V) := by
  obtain ⟨c,_,e⟩ := hd.bound
  refine ⟨_,Cruise.envelope_cruise v (fun _ => le_rfl) c,
    h.pwt (Cruise.envelope_regular (.const ..) (.const ..) hv _ _) ?_⟩
  exact hf.rwt_drop_K (.const u 1) (fun i => Real.exp_pos _) fun i =>
    (drop i).mono ((le_abs_self _).trans ((e i).trans (mul_one _).ge))

end Depth

namespace P4.OpenPort
open Wide
local notation "Places" => Place ℚ
local notation "∞ₚ" => (Place.infinite () : Places)

variable {P : Probe} [P.Saturated] {W : Lat P}
    {I J : Type} {A B : I → Ocean W}
    {u v : I → ℝ} {s : I → Finset Places} {a b : I → Pole Places}

/-- Frame and width bounds for lit realization. -/
structure Glow (u v : I → ℝ) (A : I → Ocean W) : Prop where
  poly : Poly u v
  frame : Wide.Frame.Tame W.tameA Place.sizeR u (fun i => (A i).frame)
  ceil : ExpLin v (fun i => (A i).wide.ceil)
  floor : ExpLin v (fun i => (A i).wide.floor)

namespace Glow

variable (h : Glow u v A)
include h

lemma reindex (r : J → I) : Glow (u ∘ r) (v ∘ r) (A ∘ r) :=
  ⟨h.poly.comp r,h.frame.reindex r,h.ceil.comp r,h.floor.comp r⟩

lemma mono {u' : I → ℝ} (hu : Poly u' u) : Glow u' v A :=
  ⟨h.poly.mono hu,h.frame.mono hu,h.ceil,h.floor⟩

lemma formatL {p : I → Places} (mp : Moderate u (fun i => Place.sizeR (p i))) :
    Format u (fun i => (litL (A i) (p i)).toShape) :=
  (h.frame.coords.band mp).LA.format

lemma model (ms : SmallSet Place.sizeR u s) (ma : PoleCtrl v a)
    (hs : ∀ i, ∞ₚ ∈ s i) :
    Laurent.Model.Tame W.tameA Place.sizeR u
      (fun i => (A i).model (s i) (a i) (hs i)) :=
  h.frame.model _ ms (ma.smallPole.mono h.poly) _

lemma formatY (ms : SmallSet Place.sizeR u s) (ma : PoleCtrl v a)
    (hs : ∀ i, ∞ₚ ∈ s i) :
    Format u (fun i => (litY (A i) (s i) (a i) (hs i)).toShape) :=
  (h.model ms ma hs).Y.format

lemma proj (ms : SmallSet Place.sizeR u s) (ma : PoleCtrl v a)
    (hs : ∀ i, ∞ₚ ∈ s i) (p : ∀ i, ↥(s i)) :
    Runs u v (fun _ => 0) (fun _ => 0)
      (fun i => (litProj (A i) (s i) (a i) (hs i) (p i)).mat) := by
  have m := h.model ms ma hs
  have hl := h.formatL (p := fun i => (p i).val) (ms.mem (fun i => (p i).property))
  have op : Runs u v (fun _ => 0) (fun _ => 0)
      (fun i => ((lit W).map ((A i).proj (s i) (a i) (hs i))).mat) :=
    W.visibleA.dropRuns h.poly m.proj
      (Laurent.expLin_radius h.ceil h.floor s ma)
      (fun i => ((A i).model _ _ _).proj_drop)
  have inc : Runs u v (fun _ => 0) (fun _ => 0)
      (fun i => ((lit W).map (RCat.σι (fun q : s i => (A i).LA q) (p i))).mat) :=
    DRuns.of_level hl m.LA.format (fun i =>
      (RCat.σι_level (fun q : s i => (A i).LA q) (p i)).push (Ban.evalRaw W.actArchA))
  simp only [litProj,Functor.map_comp]
  exact inc.pre op

lemma sec (ms : SmallSet Place.sizeR u s) (ma : PoleCtrl v a)
    (hs : ∀ i, ∞ₚ ∈ s i) (p : ∀ i, ↥(s i)) :
    Runs u v (fun _ => 0) (fun _ => 0)
      (fun i => (litSec (A i) (s i) (a i) (hs i) (p i)).mat) := by
  have m := h.model ms ma hs
  have hl := h.formatL (p := fun i => (p i).val) (ms.mem (fun i => (p i).property))
  have op : Runs u v (fun _ => 0) (fun _ => 0)
      (fun i => ((lit W).map ((A i).sec (s i) (a i) (hs i))).mat) :=
    W.visibleA.dropRuns h.poly m.sec
      (Laurent.expLin_radius h.ceil h.floor s ma)
      (fun i => ((A i).model _ _ _).sec_drop)
  have inc : Runs u v (fun _ => 0) (fun _ => 0)
      (fun i => ((lit W).map (RCat.σπ (fun q : s i => (A i).LA q) (p i))).mat) :=
    DRuns.of_level m.LA.format hl (fun i =>
      (RCat.σπ_level (fun q : s i => (A i).LA q) (p i)).push (Ban.evalRaw W.actArchA))
  simp only [litSec,Functor.map_comp]
  exact op.pre inc

variable (k : Glow u v B) (ms : SmallSet Place.sizeR u s) (ma : PoleCtrl v a)
    (mb : PoleCtrl v b) (hs : ∀ i, ∞ₚ ∈ s i)
    {l r : I → ℝ}

include k ms ma mb

lemma lift (hl : ExpLin v (fun i => Real.exp (-l i)))
    {f : ∀ i (p : s i), litL (A i) p ⟶ litL (B i) p}
    (hf : Runs (fun x : Σ i, ↥(s i) => u x.1) (fun x => v x.1)
      (fun x => l x.1) (fun x => r x.1) (fun x => (f x.1 x.2).mat)) :
    Runs u v l r (fun i => (∑ p : s i,
      litSec (A i) (s i) (a i) (hs i) p ≫ f i p ≫
      litProj (B i) (s i) (b i) (hs i) p).mat) := by
  simp only [MatSystem.mat_sum]
  refine DRuns.sum_nonempty (fun i => ⟨⟨_,hs i⟩⟩) (by simpa using ms.card) ?_
  let π : (Σ i, ↥(s i)) → I := Sigma.fst
  exact ((h.reindex π).sec (ms.comp π) (ma.comp π) (fun _ => hs _) (fun x => x.2)).pre
    (hf.post ((k.reindex π).proj (ms.comp π) (mb.comp π) (fun _ => hs _) (fun x => x.2))
      (hl.comp π))

lemma liftLit (hl : ExpLin v (fun i => Real.exp (-l i)))
    {g : ∀ i, A i ⟶ B i}
    (hf : Runs (fun x : Σ i, ↥(s i) => u x.1) (fun x => v x.1)
      (fun x => l x.1) (fun x => r x.1) (fun x => (litLMap x.2 (g x.1)).mat)) :
    Runs u v l r (fun i => (litYMap (s i) (a i) (b i) (hs i) (g i)).mat) := by
  simp_rw [litY_sum]
  exact h.lift k ms ma mb hs hl (f := fun i p => litLMap p (g i)) hf

lemma liftLit_smul (hl : ExpLin v (fun i => Real.exp (-l i)))
    {c : I → ℝ} {g : ∀ i, A i ⟶ B i}
    (hf : Runs (fun x : Σ i, ↥(s i) => u x.1) (fun x => v x.1)
      (fun x => l x.1) (fun x => r x.1)
      (fun x => c x.1 • (litLMap x.2 (g x.1)).mat)) :
    Runs u v l r (fun i => c i • (litYMap (s i) (a i) (b i) (hs i) (g i)).mat) := by
  refine (h.lift k ms ma mb hs hl (f := fun i p => c i • litLMap p (g i)) hf).congr ?_
  intro i
  simp only [litY_sum,Linear.smul_comp,Linear.comp_smul,← Finset.smul_sum]
  rfl

end Glow
end P4.OpenPort
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
