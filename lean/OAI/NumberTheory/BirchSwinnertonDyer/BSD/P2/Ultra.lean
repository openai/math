module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Convergence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JetsUL
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Continuity
public import OAI.NumberTheory.BirchSwinnertonDyer.OnRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorTransport

/-!
Rank ultralimit of wires: tables and sharpness of tensor squares;
entropy inequality of rectangular readouts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat Transport Filter Topology

section

open Score

variable {I : Type*} {L : I → Type*} [∀ i, CompleteLattice (L i)]
  [∀ i, MetricSpace (L i)] [∀ i, LengthLattice (L i)] [∀ i, CompleteSpace (L i)]
variable {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
variable {φ : BoundedLatticeHom (∀ i, L i) K} {α : Type*}
variable {x : α → ∀ i, Score (L i)} {y : α → Score K}

lemma EntropyLaw.limit {l : Filter I} [l.NeBot]
    (hs : ∀ z, Tendsto (fun i => size (z i)) l (𝓝 (size (φ z))))
    (h : ∀ a, Tracks φ (x a) (y a))
    (b : ∀ᶠ i in l, EntropyLaw (fun a => x a i)) :
    EntropyLaw y := by
  exact EntropyLaw.limit_scaled (fun _ => 1) (fun _ => zero_le_one)
    (fun z => by simpa only [one_mul] using hs z) h b

end

namespace PairSheet

attribute [local instance 2000] Preorder.smallCategory
variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
  [∀ i, Length (C i)]

def convergesUltra (U : Ultra C) (W : ∀ i, PairSheet (C i))
    (hb : ∀ p, U.Bounded (fun i => (W i).obj p))
    {s} (h : U.ScaledBy s) (nn : ∀ i, 0 ≤ s i) :
    Converges U.u W (Sheet.ultra U W hb) s where
  nn := nn
  cut D := U.cutHom ((Sheet.ultra U W hb).obj D)
  sizes D := h.tendsto_size ((Sheet.ultra U W hb).obj D)
  push {D E} le x :=
    U.cut_push ((Sheet.ultra U W hb).obj E) ((Sheet.ultra U W hb).obj D) (fun i => (W i).incl le) x

def convergesStd (W : ∀ i, PairSheet (C i)) {u : Ultrafilter I}
    (hb : ∀ p, (Ultra.std C u).Bounded (fun i => (W i).obj p)) :
    Converges u W (Sheet.ultra _ W hb) :=
  convergesUltra _ W hb Ultra.std_scaledBy (fun _ => zero_le_one)

end PairSheet


namespace Wire

attribute [local instance 2000] Preorder.smallCategory

variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]

section Helpers
variable {D : Type*} [Category* D] [Abelian D] {R : Transport C D}

def cutLat {X Y} (x : R.Rep X Y) :
    BoundedLatticeHom (∀ i, Subobject (X i)) (Subobject Y) where
  toFun := x.cut
  map_top' := (x.sub_cut _).unique x.top
  map_bot' := (x.sub_cut _).unique x.bot
  map_inf' A B := (x.sub_cut _).unique ((x.sub_cut A).inf (x.sub_cut B))
  map_sup' A B := (x.sub_cut _).unique ((x.sub_cut A).sup (x.sub_cut B))

variable [∀ i, MonoidalCategory (C i)] [MonoidalCategory D]
  [R.P.IsMonoidal] [R.F.Monoidal]


lemma cylinder_sub {J : Type*} [Finite J]
    {X : J → (i : I) → C i} {Y : J → D} (x : ∀ j, R.Rep (X j) (Y j))
    {j s t} (h : (x j).Sub s t) :
    (Rep.tpi x).Sub
      (fun i => Subobject.cylinder (fun j => X j i) j (s i))
      (Subobject.cylinder Y j t) := by
  classical
  simp_rw [Subobject.cylinder_def]
  apply Rep.tensorAll
  intro k
  by_cases e : k = j
  · subst k; simpa
  · simpa [e] using (x k).top

end Helpers

variable [∀ i, Length (C i)]
variable (W : ∀ i, Wire (C i)) {u : Ultrafilter I}
variable (hb : ∀ p, (Ultra.std C u).Bounded (fun i => (W i).obj p))

abbrev stdUL : Wire (Ultra.std C u).UL := Sheet.ultra _ W hb

def ulRep (p) :
    (Ultra.std C u).Rep (fun i => (W i).obj p) ((stdUL W hb).obj p) :=
  (Ultra.std C u).refl ((stdUL W hb).obj p)

lemma ultra_rep_incl {p q : Pole} (h : q ≤ p) :
    (ulRep W hb q).Hom (ulRep W hb p) (fun i => (W i).incl h) ((stdUL W hb).incl h) :=
  (Ultra.std C u).hom_arrow _ _ _

variable [∀ i, MonoidalCategory (C i)] [∀ i, TensorExact (C i)]
  [∀ i, Length.Multiplicative (C i)]

def squareRep (D : Pole × Pole) :
    (Ultra.std C u).Rep (fun i => (W i).square.obj D) ((stdUL W hb).square.obj D) :=
  (ulRep W hb D.1).tensor (ulRep W hb D.2)

lemma ultra_square_incl {D E : Pole × Pole} (h : E ≤ D) :
    (squareRep W hb E).Hom (squareRep W hb D) (fun i => (W i).square.incl h)
      ((stdUL W hb).square.incl h) :=
  (ultra_rep_incl W hb h.1).tensor (ultra_rep_incl W hb h.2)

def convergesSquare :
    PairSheet.Converges u (fun i => (W i).square) (stdUL W hb).square where
  nn _ := zero_le_one
  cut D := cutLat (squareRep W hb D)
  sizes D x := ((squareRep W hb D).sub_cut x).weighted_tendsto_size Ultra.std_scaledBy
  push {D E} le x :=
    ((squareRep W hb D).sub_cut _).unique
      (((squareRep W hb E).sub_cut x).push (ultra_square_incl W hb le))

lemma ultra_square_table (D : Pole × Pole) :
    Tendsto (fun i => (W i).square.table D) u
      (𝓝 ((stdUL W hb).square.table D)) :=
  (convergesSquare W hb).tables D


variable [Length.Complete (Ultra.std C u).UL] [∀ i, Length.Complete (C i)] {r : ℝ}

lemma ultra_square_sharp_of_tendsto {s : I → ℝ} (hs : Tendsto s u (𝓝 r))
    (h : ∀ᶠ i in u, (W i).square.IsSharp (s i)) :
    (stdUL W hb).square.IsSharp r :=
  (convergesSquare W hb).sharp (by simpa) h

lemma ultra_square_sharp (h : ∀ᶠ i in u, (W i).square.IsSharp r) :
    (stdUL W hb).square.IsSharp r :=
  ultra_square_sharp_of_tendsto W hb tendsto_const_nhds h


variable [∀ i, SymmetricCategory (C i)]
variable {J σ : Type*} [Finite J]
variable (j : (i : I) → ∀ p, σ → Score (Subobject ((W i).obj p)))
variable (k : ∀ p, σ → Score (Subobject ((stdUL W hb).obj p)))
variable (R : J → Pole)

lemma ultra_entropy
    (e : ∀ a x t, (((stdUL W hb).readout (R a) (k (R a))) x).level t =
      (Ultra.std C u).cut _ (fun i => (((W i).readout (R a) (j i (R a))) x).level t))
    (h : ∀ᶠ i in u, EntropyLaw ((W i).onRect (j i) R)) :
    EntropyLaw ((stdUL W hb).onRect k R) := by
  let z := Rep.tpi (fun a => ulRep W hb (R a))
  apply EntropyLaw.limit (φ := cutLat z) (fun A => (z.sub_cut A).std_tendsto_size) _ h
  rintro ⟨a,x⟩
  apply Score.Tracks.of_exact
  intro t
  simp only [onRect_apply, Score.level_cylinder, e]
  have hs := (Ultra.std C u).sub_cut ((stdUL W hb).obj (R a))
    (fun i => (((W i).readout (R a) (j i (R a))) x).level t)
  exact (cylinder_sub (fun a => ulRep W hb (R a)) (j:=a) hs).unique (z.sub_cut _)

end Wire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
