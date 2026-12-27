module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt.Represent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Arithmetic category limit: completing monotone chains of isogenies

Following H (subsection on limits of chains of isogenies), with
a strictification trick: by `represent_out` (or `represent_in`), we
may realize the whole chain as the image of a chain in Fam.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit

open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory
open Filter Topology

universe v

namespace Chain

/-! ## Direction

For both increasing and decreasing cases, here is the small amount of
notation we need on arrows in either direction. -/

inductive Dir | inc | dec

variable {d : Dir}

section

variable {C D : Type v} [SmallCategory C] [SmallCategory D] {X Y Z : C}

def Step (d : Dir) (X Y : C) := match d with
  | .inc => X ⟶ Y
  | .dec => Y ⟶ X

def step (d : Dir) (e : X ≅ Y) : Step d X Y := match d with
  | .inc => e.hom
  | .dec => e.inv

def Step.map (F : C ⥤ D) : Step d X Y → Step d (F.obj X) (F.obj Y) := match d with
  | .inc => F.map
  | .dec => F.map

def Step.comp : Step d X Y → Step d Y Z → Step d X Z := match d with
  | .inc => fun f g => f ≫ g
  | .dec => fun f g => g ≫ f

lemma Step.map_comp (F : C ⥤ D) (f : Step d X Y) (g : Step d Y Z) :
    (f.comp g).map F = (f.map F).comp (g.map F) := by
  cases d <;> exact F.map_comp ..

lemma Step.map_step (F : C ⥤ D) (e : X ≅ Y) : (step d e).map F = step d (F.mapIso e) := by
  cases d <;> rfl

lemma Step.assoc {W : C} (f : Step d W X) (g : Step d X Y) (h : Step d Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  cases d
  · exact Category.assoc ..
  · exact (Category.assoc ..).symm

instance [Preadditive C] : Zero (Step d X Y) := by
  cases d <;> unfold Step <;> dsimp only <;> infer_instance

end

section

variable {B : Arith} {X Y Z : B.C}

def Step.Good : Step d X Y → Prop := match d with
  | .inc => fun f => IsIso (B.η.map f)
  | .dec => fun f => IsIso (B.η.map f)

lemma Step.good_step (e : X ≅ Y) : (step d e).Good := by
  cases d <;> simp only [Good, step] <;> infer_instance

lemma Step.Good.comp_iff {f : Step d X Y} {g : Step d Y Z} (h : f.Good) :
    (f.comp g).Good ↔ g.Good := by
  cases d <;> simp only [Good, Step.comp, Functor.map_comp] at * <;> simp

lemma Step.Good.linked {f : Step d X Y} [Bundle X] [Bundle Y] (h : f.Good) :
    Linked X Y := by
  cases d <;> simp only [Good] at h
  · exact linked_of_iso f
  · exact (linked_of_iso f).symm

def Step.rnk : Step d X Y → ℝ := match d with
  | .inc => fun f => rk (B.η.map f)
  | .dec => fun f => rk (B.η.map f)

def Step.loss (f : Step d X Y) := dist (mass X) f.rnk + dist (mass Y) f.rnk

lemma Step.loss_zero (f : Step d X Y) : f.loss = 0 ↔ f.Good := by
  rw [loss, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero,
    eq_comm (a := mass X), eq_comm (a := mass Y)]
  cases d <;>
    simp only [Good, rnk, mass, rk_eq_len_source_iff, rk_eq_len_target_iff,
      isIso_iff_mono_and_epi, and_comm]

end

variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I} [CountablyIncomplete u]
  [∀ i, FrameCompat (A i)] (r : Receipt A u)

section

variable {X Y : Fam A u}

lemma map_congr {f g : Step d X Y}
    (h : ∀ᶠ i in u, f.map (Fam.ev A u i) = g.map (Fam.ev A u i)) :
    f.map r.F = g.map r.F := by
  cases d <;> exact r.map_congr h

omit [CountablyIncomplete u] [∀ i, FrameCompat (A i)] in
lemma realize (s : ∀ i, Step d (X.rep i) (Y.rep i)) :
    ∃ f : Step d X Y, ∀ i, f.map (Fam.ev A u i) = s i := by
  cases d <;> exact ⟨⟨s⟩, fun _ => rfl⟩

lemma rank_lim (f : X ⟶ Y) :
    Tendsto (fun i => rk ((A i).η.map (f.rep i))) u
      (𝓝 (rk (r.arith.η.map (r.F.map f)))) := by
  rw [r.generic_map]
  exact Ultra.std_tendsto_rk X.gen Y.gen _

lemma loss (f : Step d X Y) :
    Tendsto (fun i => (f.map (Fam.ev A u i)).loss) u (𝓝 (f.map r.F).loss) := by
  have t : Tendsto (fun i => (f.map (Fam.ev A u i)).rnk) u (𝓝 (f.map r.F).rnk) := by
    cases d <;> exact rank_lim r f
  exact ((r.tendsto_mass X).dist t).add ((r.tendsto_mass Y).dist t)

end

/-! ## Completing a represented chain -/

section

variable (X : ℕ → Fam A u) (f : ∀ n, Step d (X n) (X (n+1)))

def path {m n : ℕ} (hle : n ≤ m) : Step d (X n) (X m) :=
  Nat.decreasingInduction (motive := fun n _ => Step d (X n) (X m))
    (fun n _ => (f n).comp) (step d (Iso.refl _)) hle

omit [CountablyIncomplete u] [∀ i, FrameCompat (A i)] in
lemma path_next {m n : ℕ} (h : n+1 ≤ m) :
    path X f (Nat.le_of_succ_le h) = (f n).comp (path X f h) := by
  unfold path
  rw [Nat.decreasingInduction_succ_left]

lemma path_good (hg : ∀ n, ((f n).map r.F).Good) {m n : ℕ} (h : n ≤ m) :
    ((path X f h).map r.F).Good := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [path, Nat.decreasingInduction_self, Step.map_step]
    exact Step.good_step _
  | of_succ n h ih =>
    rw [path_next X f h, Step.map_comp, (hg n).comp_iff]
    exact ih

lemma completed (hg : ∀ n, ((f n).map r.F).Good)
    {a : ℝ} (ha : Tendsto (fun n => deg (r.F.obj (X n))) atTop (𝓝 a)) :
    ∃ Y : r.arith.C, Bundle Y ∧ deg Y = a ∧
      ∃ k : ∀ n, Step d (r.F.obj (X n)) Y, (∀ n, (k n).Good) ∧
        ∀ n, ((f n).map r.F).comp (k (n+1)) = k n := by
  let w n i := ((path X f (Nat.zero_le n)).map (Fam.ev A u i)).loss
  obtain ⟨D, he, hw⟩ := r.diagonal X (fun _ _ h => (path_good r X f hg h).linked)
    ha w (fun n => by
      have t := loss r (path X f (Nat.zero_le n))
      rwa [Step.loss_zero _ |>.mpr (path_good r X f hg _)] at t)
  choose k hk using fun n => realize (d := d) (X := X n) (Y := D.obj)
    (fun i => if h : n ≤ D.m i then (path X f h).map (Fam.ev A u i) else 0)
  have comp (n) : ((f n).map r.F).comp ((k (n+1)).map r.F) = (k n).map r.F := by
    rw [← Step.map_comp]
    apply map_congr
    filter_upwards [D.large.eventually (eventually_ge_atTop (n+1))] with i hi
    rw [Step.map_comp, hk, hk, _root_.dite_eq_left hi, _root_.dite_eq_left (Nat.le_of_succ_le hi),
      path_next X f hi, Step.map_comp]
  refine ⟨_, inferInstance, he, fun n => (k n).map r.F, ?_, comp⟩
  intro n
  induction n with
  | zero =>
    rw [← Step.loss_zero]
    refine tendsto_nhds_unique (loss r _) (hw.congr fun i => ?_)
    rw [hk, _root_.dite_eq_left (Nat.zero_le _)]
  | succ n ih => exact (hg n).comp_iff.mp ((comp n).symm ▸ ih)

end

/-! ## Representing a chain -/

lemma lift {X Y : r.arith.C} [Bundle Y] (f : Step d X Y)
    (T : Fam A u) (i : X ≅ r.F.obj T) :
    ∃ (U : Fam A u) (j : Y ≅ r.F.obj U) (g : Step d T U),
       (step d i).comp (g.map r.F) = f.comp (step d j) := by
  cases d with
  | inc =>
    obtain ⟨U, g, e, h⟩ := r.represent_out (i.inv ≫ f)
    refine ⟨U, e.symm, g, ?_⟩
    change i.hom ≫ r.F.map g = f ≫ e.inv
    rw [← cancel_mono e.hom, Category.assoc, h, Iso.hom_inv_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  | dec =>
    obtain ⟨U, g, e, h⟩ := r.represent_in (f ≫ i.hom)
    refine ⟨U, e.symm, g, ?_⟩
    change r.F.map g ≫ i.inv = e.hom ≫ f
    rw [h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma complete (X : ℕ → r.arith.C) [∀ n, Bundle (X n)] (f : ∀ n, Step d (X n) (X (n+1)))
    (hg : ∀ n, (f n).Good) {a : ℝ} (ha : Tendsto (fun n => deg (X n)) atTop (𝓝 a)) :
    ∃ Y : r.arith.C, Bundle Y ∧ deg Y = a ∧
      ∃ k : ∀ n, Step d (X n) Y, (∀ n, (k n).Good) ∧
        ∀ n, (f n).comp (k (n+1)) = k n := by
  obtain ⟨T, ⟨i⟩⟩ := r.represent (X 0)
  choose U j g' h using fun n => lift r (f n)
  let p : ∀ n, Σ W, X n ≅ r.F.obj W := Nat.rec ⟨T, i.symm⟩ fun n x => ⟨_, j n x.1 x.2⟩
  let s n := step d (p n).2
  let g (n) : Step d (p n).1 (p (n+1)).1 := g' n _ (p n).2
  have hs n : (s n).Good := Step.good_step _
  have fac n : (s n).comp ((g n).map r.F) = (f n).comp (s (n+1)) := h n _ _
  obtain ⟨Y, b, e, k, hk, c⟩ := completed r _ g (fun n => (hs n).comp_iff.mp (by
    rw [fac, (hg n).comp_iff]; exact hs _)) (ha.congr fun n => deg_iso (p n).2)
  refine ⟨Y, b, e, fun n => (s n).comp (k n), fun n => (hs n).comp_iff.mpr (hk n), fun n => ?_⟩
  rw [← Step.assoc, ← fac, Step.assoc, c]

end Chain

public theorem Receipt.chainComplete {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}
    [CountablyIncomplete u] [∀ i, FrameCompat (A i)] (r : Receipt A u) :
    ChainComplete r.arith := by
  constructor
  · intro X _ f hf a h
    obtain ⟨Y, b, e, g, hg, comp⟩ := Chain.complete (d := .inc) r X f hf h
    exact ⟨Y, b, e, g, comp, hg⟩
  · intro X _ f hf a h
    obtain ⟨Y, b, e, g, hg, comp⟩ := Chain.complete (d := .dec) r X f hf h
    exact ⟨Y, b, e, g, comp, hg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
