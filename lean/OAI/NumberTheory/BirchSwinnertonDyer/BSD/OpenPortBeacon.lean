module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Daylight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.CategoryTheory CategoryTheory Limits Depth P3.Vol P3.Paired _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal

variable {S : Set Nat.Primes} {P : Probe} [P.Saturated]

/-- Complexify and forget PM, in either order. -/
abbrev beam (P : Probe) [P.Saturated] : PMCat (Ban ℝ P) ⥤ EntCat (Ban ℂ P) :=
  PMCat.entire _ ⋙ EntCat.complexify _

section

variable {I : Type*} {u v n a b : I → ℝ}
variable {X Y : I → PMCat (Ban ℝ P)} {f : ∀ i, X i ⟶ Y i}

lemma beam_static {A B : PropCat (Ban ℝ P)} (f : A ⟶ B) :
    (beam P).map ((PMCat.static _).map f) =
      (EntCat.static _).map ((PropCat.complexify P).map f) :=
  EntCat.complexify_static_map P f

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DRuns.beam
    (h : Ticks u v a b (fun i => (f i).mat)) :
    Ticks u v a b (fun i => ((beam P).map (f i)).mat) :=
  h.map (PMCat.complexify_preserves P)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Slender.beam
    (h : Slender Ban.rank v n (fun i => (X i).seq.base)) :
    Slender Ban.rank v n (fun i => ((beam P).obj (X i)).seq.base) :=
  h.map_double Ban.complex (fun _ _ => Ban.rank_complex.le)

end

/-! ## Estimates at fixed configuration -/

abbrev speed (n : ℤ) : ℝ := (n : ℝ)
abbrev pace (n : ℤ) : ℝ := ell (speed n)

/-- Each recurrence entry ticks strictly; coefficient maps tick
at zero. -/
structure Beacon (A : Entries S ⥤ Pair (PMCat (Ban ℝ P)) ℤ) : Prop where
  zero (X : Entries S) (n : ℤ) (h : n ≤ 0) : IsZero ((A.obj X).R n)
  splits : Splits A
  nonneg (X n) : ((A.obj X).R n).seq.toShape.Nonneg
  slender (X) : Slender Ban.rank pace speed (fun n => ((A.obj X).R n).seq.base)
  ticks (X) : ∃ D : ℝ, ∀ t : Tag,
    Ticks speed pace (fun _ => 5) (fun _ => D)
      (fun n => (((A.obj X).blocks - Blocks.basic _).get t n).mat)
  ticks_map {X Y} (f : X ⟶ Y) : Ticks speed pace 0 0 (fun n => ((A.map f).f n).mat)

abbrev shine (A : Entries S ⥤ Pair (PMCat (Ban ℝ P)) ℤ) :
    Entries S ⥤ Pair (EntCat (Ban ℂ P)) ℤ :=
  A ⋙ Pair.mapFunctor _ (beam P)

lemma Splits.map {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {F : Entries S ⥤ Pair C ℤ} (h : Splits F) (G : C ⥤ D) [G.Additive] :
    Splits (F ⋙ Pair.mapFunctor _ G) := by
  intro T ht n
  obtain ⟨_,⟨s⟩⟩ := h T ht n
  exact ⟨_, ⟨s.map G⟩⟩

section

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] [Linear ℂ C] [CostLinear ℂ C]

lemma strict_of_ticks {r : C → ℝ≥0∞} {Q : Pair (EntCat C) ℤ} {D : ℝ}
    (hx : ∀ n, (Q.R n).seq.toShape.Nonneg)
    (hs : Slender r pace speed (fun n => (Q.R n).seq.base))
    (ht : ∀ t : Tag, Ticks speed pace (fun _ => 5) (fun _ => D)
      (fun n => ((Q.blocks - Blocks.basic _).get t n).mat)) :
    Fold.Strict r Q where
  nonneg := hx
  thin := hs.thin_log
  runs := ⟨5, by norm_num, fun t => (ht t).fold_runs (fun _ => le_rfl)⟩
  east t := (ht t).east (d := 5) (by norm_num) (fun _ => le_rfl)

end

namespace Beacon

variable {A : Entries S ⥤ Pair (PMCat (Ban ℝ P)) ℤ} (h : Beacon A)
include h

lemma op_ticks {X} {b : (shine A).obj X ⟶ (shine A).obj X}
    (hb : b ∈ operators (shine A) X) :
    Ticks speed pace 0 0 (fun n => (b.f n).mat) := by
  induction hb using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨f,rfl⟩ := h'
    exact (h.ticks_map f).beam
  | zero =>
    let hh := (h.ticks_map (𝟙 X)).beam
    simpa using! hh.sub hh
  | add _ _ _ _ x y => exact x.add y
  | smul a _ _ x => exact x.smul_const a

lemma masked {X} {b : (shine A).obj X ⟶ (shine A).obj X}
    (hb : b ∈ operators (shine A) X) (sq : b ≫ b = b) :
    Fold.Strict Ban.rank (((shine A).obj X).mask b sq) := by
  obtain ⟨D,hD⟩ := h.ticks X
  refine strict_of_ticks (h.nonneg X) (h.slender X).beam (D := D) (fun t => ?_)
  simp only [Pair.mask_sub_get]
  apply (h.op_ticks hb).pre
  have e : ((shine A).obj X).blocks - Blocks.basic _ =
      ((A.obj X).blocks - Blocks.basic _).map (beam P) := by
    rw [Blocks.map_sub,Blocks.map_basic]
    rfl
  refine (hD t).beam.congr fun i => ?_
  exact congrArg MatSystem.Hom.mat
    ((Blocks.map_get ..).symm.trans (congrArg (fun w => w.get t i) e.symm))

lemma ready : Ready (shine A) where
  zero X n hn := (beam P).map_isZero (h.zero X n hn)
  splits := h.splits.map _
  strict X := by simpa using h.masked (id_mem _ X) (Category.id_comp _)
  strict_mask := h.masked
  pinned hb := (h.op_ticks hb).pinned

end Beacon

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
