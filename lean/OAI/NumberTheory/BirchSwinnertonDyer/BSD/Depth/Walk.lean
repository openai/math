module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Raster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dominated

/-! # Substitution functors

Like `Depth.Center` in the entire setting. For composition of local
propagators we likewise use the uniform weight bound on partial sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol BSD.P3.Germ Filter Topology

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℂ C] [CostLinear ℂ C]
  {D E : Disk} {A B : C}

namespace Lv

variable {I : Type*} {F : I → Series A B} {f : Series A B} {u w : ℝ}

/-- Pullback is continuous on uniformly weighted series. -/
theorem LWeight.tendsto_pull (h : LWeight E.r (fun _ => u) (fun _ => w) F)
    {l : Filter I} (hf : Tendsto F l (𝓝 f)) (g : Travel D E) :
    Tendsto (fun i => g.pull (F i)) l (𝓝 (g.pull f)) := by
  refine Formal.tendsto_iff.mpr fun n => tendsto_tsum_of_summable_mixed (fun r => ?_) fun k =>
    tendsto_const_nhds.smul (Formal.tendsto_iff.mp hf k)
  let f' : Series A B := fun k => F (r k) k
  have h' : IsLocal E.r f' := by
    obtain ⟨b,hb,h⟩ := h.coeffs
    apply LWeight.of_coeffs hb
    refine ((h.reindex fun p : Unit × ℕ => (r p.2,p.2)).mono (.const _ u)).of_le_add (.const _ w) ?_
    intro; exact le_of_eq (by ring)
  exact (h'.hasSum_pull g n).summable

theorem LWeight.pull_hasSum
    (h : LWeight E.r (fun _ => u) (fun _ => w) (fun s : Finset I => ∑ i ∈ s, F i))
    (hf : HasSum F f) (g : Travel D E) :
    HasSum (fun i => g.pull (F i)) (g.pull f) := by
  classical
  refine (h.tendsto_pull hf g).congr fun s => ?_
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have h' : IsLocal E.r (F i) := by simpa using h.isLocal {i}
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h'.pull_add (h.isLocal s) g,ih]

variable (C) in
@[instance_reducible]
def Travel.substitute (g : Travel D E) : LSeries C E.r ⥤ LSeries C D.r where
  obj X := ⟨X.base⟩
  map f := ⟨_, f.isLocal.pull g⟩
  map_id X := LSeries.ext (g.pull_const (𝟙 X.base))
  map_comp f h := LSeries.ext (f.isLocal.pull_comp h.isLocal g)

instance (g : Travel D E) : (g.substitute C).Additive where
  map_add {_ _ f h} := LSeries.ext (f.isLocal.pull_add h.isLocal g)

end Lv

open Lv

variable {X Y Z : DSeq (Formal C)} {l m : Label} {F : Mat X Y} {r : ℝ}

def Mat.walk (F : Mat X Y) (g : Travel D E) : Mat X Y :=
  .of fun y x => g.pull (F y x)

omit [CostLinear ℂ C] in
theorem Mat.id_walk (g : Travel D E) : (Mat.id X).walk g = Mat.id X := by
  rw [show Mat.id X = (Mat.id X.base).formal from (Mat.formal_id (X := X.base)).symm]
  exact Mat.ext fun _ _ => g.pull_const _

theorem DWt.walk {I : Type*} {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}
    {u w : I → ℝ} {l : I → Label} (h : LWt E.r u l w F) (g : Travel D E) :
    LWt D.r u l w (fun i => (F i).walk g) :=
  { h with entries := h.entries.lweight.pull g }

namespace DBound

theorem walk (h : LBound E.r l F) (g : Travel D E) :
    LBound D.r l (F.walk g) := DWt.walk h g

omit [Linear ℂ C] [CostLinear ℂ C] in
theorem isLocal (h : LBound r l F) (y x) : IsLocal r (F y x) :=
  h.entries.lweight.isLocal ⟨(),x,y⟩

theorem walk_add {G : Mat X Y} (h : LBound E.r l F) (k : LBound E.r m G) (g : Travel D E) :
    (F + G).walk g = F.walk g + G.walk g :=
  Mat.ext fun y x => (h.isLocal y x).pull_add (k.isLocal y x) g

theorem walk_comp {G : Mat Y Z} (h : LBound E.r l F) (k : LBound E.r m G) (g : Travel D E) :
    (F.comp G).walk g = (F.walk g).comp (G.walk g) := by
  apply Mat.ext
  intro z x
  -- As in DBound.hasComp_center
  have hh := (h.const (fun _ : Finset Y.ι => 0)).comp_finset (k.const _) (fun s => s)
  have he := hh.entries.lweight.reindex (fun s : Finset Y.ι => ⟨s,x,z⟩)
  dsimp only [Entry.param, Entry.dx, Entry.dy] at he
  have hp := he.pull_hasSum ((h.pair k).hasComp z x) g
  exact hp.tsum_eq.symm.trans (tsum_congr fun y => (h.isLocal y x).pull_comp (k.isLocal z y) g)

end DBound

variable (C) in
/-- Change of variable for analytic propagators. -/
@[instance_reducible]
def Lv.Travel.substituteCat (g : Travel D E) : LCat C E.r ⥤ LCat C D.r where
  obj X := ⟨X.seq⟩
  map f := ⟨f.mat.walk g, by
    obtain ⟨_,h⟩ := f.lbound
    exact (h.walk g).isPropagator⟩
  map_id _ := MatSystem.hom_ext (Mat.id_walk g)
  map_comp f f' := by
    obtain ⟨_,h⟩ := f.lbound
    obtain ⟨_,k⟩ := f'.lbound
    exact MatSystem.hom_ext (h.walk_comp k g)

instance (g : Travel D E) : (g.substituteCat C).Additive where
  map_add {_ _ f f'} := by
    obtain ⟨_,h⟩ := f.lbound
    obtain ⟨_,k⟩ := f'.lbound
    exact MatSystem.hom_ext (h.walk_add k g)

variable [HasTower C] [Linear ℝ C] [TowerCost C] {p : X.ι → ℝ} {q : Y.ι → ℝ}
  {f : X.tower ⟶ Y.tower}

theorem Emits.localEval (h : Emits F p q f) (hf : IsLocal r f) {z : ℂ} (hz : ‖z‖ ≤ r) :
    Emits (F.eval z) p q (Formal.eval f z) :=
  (Emits.tsum_entries (fun k => (h.coeff k).smul (z^k)) (hf.hasSum_eval hz)).2

/-- Substitution on entries gives substitution on emitted series. -/
theorem Emits.walk (h : Emits F p q f) (hf : IsLocal E.r f) (g : Travel D E) :
    Emits (F.walk g) p q (g.pull f) :=
  emits_series.mpr fun n =>
    (Emits.tsum_entries (fun k => (h.coeff k).smul (g.zeta k n)) (hf.hasSum_pull g n)).2

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
