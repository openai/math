module

public import OAI.NumberTheory.BSD.C14.Separate.Beam
public import OAI.NumberTheory.BSD.C07.Pair.Horiz
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Statistic
import OAI.NumberTheory.BSD.C14.Separate.RedTensor
import OAI.NumberTheory.BSD.Cat.NAdd
import OAI.NumberTheory.BSD.Cat.Grid.Cyl
import OAI.NumberTheory.BSD.C03.Nary

/-!
# Tensorizing illuminated markers

Nonempty number of columns. Use the natural identification between
reduction of tensor and tensor of reductions. For total-depth packet,
the rectangle generators are tensors of the unary generators and still
have low cost and vanish on the distant blocks. On grids, common-depth
rectangles suffice for span.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor]

@[expose] public def StableProducts (A : AC) [A.Tensor] : Prop :=
  ∀ {d : ℕ} (B : Fin d → A.Bundle) (c : Fin d → ℝ),
    (∀ i, (B i).Semistable (c i)) → (AC.Bundle.tensor B).Semistable (∑ i, c i)

namespace TensorMap
variable (v : A.Place) {ι : Type} [Fintype ι] [Nonempty ι]
  (X Y Z : ι → A.Bundle)

def map (f : ∀ i, v.R 2 (X i) ⟶ₒ v.R 2 (Y i)) :
    v.R 2 (AC.Bundle.tensor X) ⟶ₒ v.R 2 (AC.Bundle.tensor Y) :=
  (v.redTensor 2 (fun i => (Y i).obj)).symm.hom ∘ₒ Hom.tensor f ∘ₒ
    (v.redTensor 2 (fun i => (X i).obj)).hom

lemma map_id :
    map v X X (fun i => (v.R 2 (X i)).id) = (v.R 2 (AC.Bundle.tensor X)).id := by
  rw [map, tensor_id, Hom.id_comp]
  simp

lemma map_comp (f : ∀ i, v.R 2 (X i) ⟶ₒ v.R 2 (Y i))
    (g : ∀ i, v.R 2 (Y i) ⟶ₒ v.R 2 (Z i)) :
    map v Y Z g ∘ₒ map v X Y f = map v X Z (fun i => g i ∘ₒ f i) := by
  rw [map, map, map, ← Hom.tensor_comp_tensor]
  simp only [Hom.assoc]
  rw [← Hom.assoc (v.redTensor 2 (fun i => (Y i).obj)).hom]
  simp

lemma map_red (f : ∀ i, X i ⟶ᵦ Y i) :
    map v X Y (fun i => (v.red 2).map (f i).obj) =
      (v.red 2).map (AC.Bundle.Hom.tensor f).obj := by
  rw [map, ← v.redTensor_natural, ← Hom.assoc]
  simp

lemma map_zero (f : ∀ i, v.R 2 (X i) ⟶ₒ v.R 2 (Y i))
    (i : ι) (h : f i = 0) : map v X Y f = 0 := by
  rw [map, Hom.tensor_zero i h, Hom.zero_comp, Hom.comp_zero]

lemma map_sum [DecidableEq ι] {α : Type} [Fintype α]
    (f : ∀ i, α → (v.R 2 (X i) ⟶ₒ v.R 2 (Y i))) :
    (∑ a : ι → α, map v X Y (fun i => f i (a i))) =
      map v X Y (fun i => ∑ z, f i z) := by
  simp only [map, Hom.tensor_sum f, Hom.sum_comp, Hom.comp_sum]

lemma free (p : ∀ i, v.R 2 (X i) ⟶ₒ v.R 2 (X i)) (h : ∀ i, Free v (X i) (p i)) :
    Free v (AC.Bundle.tensor X) (map v X X p) := by
  choose D f g hfg hgf using h
  refine ⟨AC.Bundle.tensor D, map v D X f, map v X D g, ?_, ?_⟩
  · rw [map_comp, funext hfg]
  · rw [map_comp, funext hgf, map_id]

end TensorMap

variable {u : Param}

namespace Lighting
variable {V : Type} [Fintype V] {s : StageLights A V} {B : A.Bundle}
  {r : ℝ} (l : Lighting s B u 1 r)
open TensorMap (map)

def power (d : ℕ) [NeZero d] :
    Lighting s (AC.Bundle.tensor (fun _ : Fin d => B)) u d r where
  Block := Fin d → l.Block
  near v b g := ∀ i, l.near v (b i) (fun _ => g i)
  close v b _ _ h k i := l.close v (b i) (h i) (k i) 0
  proj v b := map (s.place v) (fun _ => B) (fun _ => B) (fun i => l.proj v (b i))
  total v := by
    rw [TensorMap.map_sum (f := fun _ => l.proj v), l.total, TensorMap.map_id]
  orth v a b h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [TensorMap.map_comp, TensorMap.map_zero _ _ _ _ i (l.orth v hi)]
  free v b := TensorMap.free _ _ _ (fun i => l.free v (b i))

open OrderDual

lemma generator_power (htensor : StableProducts A) {d : ℕ} [NeZero d]
    (g : Site u d) (J : Fin d → B.DCut) (c : Fin d → ℝ)
    (h : ∀ i, l.Generator (c i) (fun _ => g i) (J i))
    {e : ℝ} (he : ∑ i, c i ≤ e) :
    (l.power d).Generator e g (DCut.tensor J) := by
  choose T f c' hc' hstab hrange hfar using h
  refine ⟨AC.Bundle.tensor T, AC.Bundle.Hom.tensor f, ∑ i, c' i,
    (Finset.sum_le_sum fun i _ => hc' i).trans he, htensor T c' hstab, ?_, ?_⟩
  · rw [← funext hrange]
    exact congrArg toDual (Hom.ker_tensor _)
  · intro v b hb
    change Fin d → l.Block at b
    obtain ⟨i,hi⟩ := not_forall.mp hb
    simp only [power]
    rw [← TensorMap.map_red, TensorMap.map_comp]
    exact TensorMap.map_zero _ _ _ _ i (hfar i v _ hi)

end Lighting

open OrderDual

lemma grid_power {B : A.Bundle} {d n : ℕ} (J : u.Γ → B.DCut)
    (h : ∀ x, (⨆ g, ⨆ (_ : n • (g-x) = 0), J g) = ⊤)
    (z : Site u d) :
    (⨆ g, ⨆ (_ : GridCell n z g), DCut.tensor (fun i => J (g i))) = ⊤ := by
  let α i := {y : u.Γ // n • (y - z i) = 0}
  let U (i) (y : α i) := ofDual (J y.val)
  have hi (i) : (⨅ y, U i y) = ⊥ := by
    rw [iInf_subtype]
    exact congrArg ofDual (h (z i))
  apply ofDual.injective
  rw [ofDual_top, ofDual_iSup]
  apply le_bot_iff.mp
  have hbot : Cut.crossMany (fun i => ⨅ y, U i y) = ⊥ := by
    simp only [hi, Cut.crossMany_bot]
  rw [← hbot, Cut.crossMany_iInf]
  refine le_iInf fun y => iInf_le_of_le (fun i => (y i).val) ?_
  rw [ofDual_iSup]
  exact iInf_le_of_le (show GridCell n z _ from funext fun i => (y i).property) le_rfl

open RankCircuits RankCircuits.EC C07 AG Horiz

variable (S : ArithSys) {E : Geo} {s : Seed} {n d : ℕ} {w : ℚ} {a b r : ℝ}

@[implicit_reducible, expose] public def array (w : ℚ) (d : ℕ) : S.A.Bundle :=
  horizObj S.coord (fun _ : Fin d => w)

@[expose] public def packet (E : Geo) (w : ℚ) (v : ℝ) (g : Site u d) :
    (array S w d).DCut :=
  stairCut (fun i (p : Dyad) => horizPkt S.coord E (fun _ => w) i p)
    (fun i => u.asDyad (g i)) v

public lemma packet_mono (g : Site u d) {v v' : ℝ} (hv : v ≤ v') :
    packet S E w v g ≤ packet S E w v' g :=
  stairCut_mono hv

lemma packet_eq (v : ℝ) (g : Site u d) :
    packet S E w v g =
      ⨆ j : StairIdx (Fin d) v, DCut.tensor (fun i => lamp S E w (g i) (j.d i)) := by
  refine iSup_congr fun j => ?_
  exact congrArg toDual (Cut.crossMany_eq_iSup_cyl _).symm

lemma spans [PktAPI] [PktLawAPI] (E : Geo)
    (fit : Fits s u n d w a b r) (z : Site u d) :
    (⨆ g, ⨆ (_ : GridCell n z g), packet S E w a g) = ⊤ := by
  let t := (w : ℝ) / (n:ℝ)^2
  let j : StairIdx (Fin d) a := ⟨fun _ => t,
    fun _ => div_nonneg (zero_le_one.trans fit.width) (sq_nonneg _),
    by simpa [t] using fit.grid⟩
  apply top_unique
  refine (grid_power (fun g => lamp S E w g t)
    (lamp_span S E fit.width_pos fit.npos fit.divides le_rfl) z).ge.trans ?_
  refine iSup₂_mono fun g _ => ?_
  rw [packet_eq]
  exact le_iSup_of_le j le_rfl

lemma neutral_array (h : StableProducts S.A) (w : ℚ) (d : ℕ) :
    (array S w d).Neutral := by
  have t := h (fun _ : Fin d => Horiz.Z S.coord w) (fun _ => 0)
    (fun _ => neutral_Z _ _)
  rw [Finset.sum_const_zero] at t
  exact t

variable [PktAPI]

lemma pos_array (hw : 0 < w) (d : ℕ) : 0 < (array S w d).rank := by
  have t : 0 < (Horiz.Z S.coord w).rank :=
    (rank_Z S.coord hw).symm ▸ Rat.cast_pos.mpr hw
  change 0 < (tensor (fun _ : Fin d => (Horiz.Z S.coord w).fiber)).vol
  rw [vol_tensor]
  exact Finset.prod_pos fun _ _ => t

variable [PeakAPI] [JetMatAPI] [AC.Coord.LocalAPI] {F : Amb} [NumberField F]

lemma generated [NeZero d] (htwist : LampTwists S) (htensor : StableProducts S.A)
    (beam : Beam s E F u) (fit : Fits s u n d w a b r)
    {v : ℝ} (hv : v ≤ a) :
    ((unary S beam fit.width_pos).power d).Generated (1/r) (packet S E w v) := by
  intro g
  refine ⟨StairIdx (Fin d) v, _, packet_eq S v g, ?_⟩
  intro j
  have hj := j.bound.trans hv
  refine Lighting.generator_power _ htensor g _ _ ?_ (sum_cost beam fit (t := j.d) j.hd hj)
  intro i
  have ht : j.d i ≤ 1 :=
    (Finset.single_le_sum (fun i _ => j.hd i) (Finset.mem_univ i)).trans <|
      hj.trans (fit.shallow.trans (by norm_num))
  exact unary_generator S htwist beam _ (fun _ => g i) (j.hd i) (ht.trans fit.width) ht le_rfl

/-- Testing criteria at a grid width and total depth.
Generation also holds for the packets of every smaller depth. -/
public theorem array_enough [PktLawAPI] (htwist : LampTwists S) (htensor : StableProducts S.A)
    (beam : Beam s E F u) (fit : Fits s u n d w a b r) :
    ∃ l : Lighting (spots S E F) (array S w d) u d (2*s.C / Real.sqrt w),
      l.Enough n (1/r) (packet S E w a) ∧
      ∀ v ≤ a, l.Generated (1/r) (packet S E w v) := by
  let : NeZero d := ⟨fit.dpos.ne'⟩
  have hgen {v} (hv : v ≤ a) := generated S htwist htensor beam fit hv
  exact ⟨_, ⟨(one_div_pos.mpr fit.rpos).le, fit.err_le,
    neutral_array S htensor w d, pos_array S fit.width_pos d, hgen le_rfl,
    spans S E fit⟩, fun _ hv => hgen hv⟩

end OAI.NumberTheory.BSD.C14.Separate
