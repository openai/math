module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Echo

/-!
# Unary assembly after transfer
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

/-! ### Linear relations after transfer -/

section

open Point

variable {ι : Type} {src : ι → Point} {u : Ultrafilter ι} {weight : ι → ℝ≥0∞}
variable {κ : ι → Cardinal.{0}} (T : Transfer src u weight κ)
variable {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]
variable (R : ∀ i, V i → W i → Prop)

/-- Existence criterion with a homogeneous constraint. -/
theorem transfer_witness
    (smul : ∀ i v w, R i v w → ∀ c : (src i).R, R i (c • v) (c • w)) (z : T.Obj V)
    (h : ∀ᶠ ω in T.env, ∃ w, R (T.idx ω) (T.rep z ω) w) :
    ∃ y : T.Obj W, ∀ᶠ ω in T.env, R (T.idx ω) (T.rep z ω) (T.rep y ω) := by
  refine T.solve (fun i ↦ {p | R i p.1 p.2}) (Eventually.of_forall ?_) z h
  intro i c p hp
  exact smul i _ _ hp ((src i).of c)

/-- A linear constraint is still respected by target ring scalars.
The premises allow empty relations as well. -/
theorem transfer_smul
    (smul : ∀ i v w, R i v w → ∀ c : (src i).R, R i (c • v) (c • w))
    (add : ∀ i v w v' w', R i v w → R i v' w' → R i (v + v') (w + w'))
    {x : T.Obj V} {y : T.Obj W}
    (h : ∀ᶠ ω in T.env, R (T.idx ω) (T.rep x ω) (T.rep y ω))
    (r : T.target.R) : ∀ᶠ ω in T.env, R (T.idx ω) (T.rep (r • x) ω) (T.rep (r • y) ω) := by
  induction r using Point.R.induction with
  | gen m =>
    refine T.preserve (fun i ↦ {p | R i p.1 p.2}) (Eventually.of_forall ?_) m
      (x := (x, y)) h
    intro i c p hp
    exact smul i _ _ hp ((src i).of c)
  | zero =>
    rw [zero_smul T.target.R x, zero_smul T.target.R y]
    filter_upwards [h, T.rep_zero (X := V), T.rep_zero (X := W)] with ω hh hx hy
    rw [hx, hy]
    simpa only [zero_smul] using smul _ _ _ hh 0
  | neg r ih =>
    rw [neg_smul, neg_smul]
    filter_upwards [ih, T.rep_neg (r • x), T.rep_neg (r • y)] with ω hh hx hy
    rw [hx, hy]
    simpa only [neg_one_smul] using smul _ _ _ hh (-1)
  | add r q hr hq =>
    rw [add_smul, add_smul]
    filter_upwards [hr, hq, T.rep_add (r • x) (q • x), T.rep_add (r • y) (q • y)] with ω a b hx hy
    rw [hx, hy]
    exact add _ _ _ _ _ a b

end

/-! ### Unary assembly after transfer -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P]
variable {I J : ℕ → Type} {X : World P S}

namespace System

variable {A : System X}
variable {x : ℕ} {d : Plan P S I} {e : Plan P S J} {C : Deck I J P}
variable {z z' : A.ambient I} {w w' : A.ambient J}

theorem Echo.add (h : A.Echo x e C z w) (h' : A.Echo x e C z' w') :
    A.Echo x e C (z + z') (w + w') := by
  filter_upwards [h, h', X.T.rep_add z z', X.T.rep_add w w'] with ω a b c d
  rw [c, d]
  exact fun j ↦ (a j).add (b j)

theorem Echo.smul (h : A.Echo x e C z w) (r : X.T.target.R) :
    A.Echo x e C (r • z) (r • w) :=
  transfer_smul X.T (W := fun n ↦ J n → (A.stage n).V)
    (fun n z w ↦ ∀ j, (A.stage n).Echo x (e n j) (C n j) z (w j))
    (fun _ _ _ h c j ↦ (h j).smul c)
    (fun _ _ _ _ _ h h' j ↦ (h j).add (h' j)) h r

variable [PartialOrder S] [Turn S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

omit [IsOrderedAddMonoid S] in
theorem Read.echo (h : A.Read x d e C z w) (he : X.s.Tall e)
    (hc : X.s.Deals x d e C) : A.Echo x e C z w := by
  filter_upwards [h, X.pull he, X.pull hc] with ω h he hc j
  exact (h j).echo (he j).1 (hc j)

namespace OK

variable (ok : A.OK)
include ok

theorem read (hd : X.s.Tall d) (he : X.s.Tall e) (hc : X.s.Deals x d e C)
    (hz : z ∈ A.w d) (hw : w ∈ A.w e) (h : A.Echo x e C z w) :
    A.Read x d e C z w := by
  filter_upwards [X.pull hd, X.pull he, X.pull hc, mem_w.mp hz, mem_w.mp hw, h]
    with ω hd he hc hz hw h j
  exact (ok.stage _).read (fun i ↦ (hd i).1) (he j).1 (hc j) hz (hw j) (h j)

theorem echo_exists (hd : X.s.Tall d) (he : X.s.Tall e) (hc : X.s.Deals x d e C)
    (hz : z ∈ A.w d) : ∃ w ∈ A.w e, A.Echo x e C z w := by
  let R := fun n z (w : J n → (A.stage n).V) ↦
    ∀ j, w j ∈ (A.stage n).W (e n j) ∧ (A.stage n).Echo x (e n j) (C n j) z (w j)
  obtain ⟨w, h⟩ := transfer_witness X.T R
    (fun _ _ _ h c j ↦ ⟨Submodule.smul_mem _ c (h j).1, (h j).2.smul c⟩) z (by
      filter_upwards [X.pull hd, X.pull he, X.pull hc, mem_w.mp hz] with ω hd he hc hz
      exact Classical.skolem.mp fun j ↦
        (ok.stage _).echo_exists (fun i ↦ (hd i).1) (he j) (hc j) hz)
  exact ⟨w, mem_w.mpr (h.mono fun _ h j ↦ (h j).1), h.mono fun _ h j ↦ (h j).2⟩

theorem echo_unique (he : X.s.Tall e)
    (hc : ∀ᶠ n in Scale.uf.f, ∀ j, X.s.Critical x (e n j) (C n j).marks)
    (hw : w ∈ A.w e) (hw' : w' ∈ A.w e) (h : A.Echo x e C z w)
    (h' : A.Echo x e C z w') : w = w' := by
  apply X.T.ext
  filter_upwards [X.pull he, X.pull hc, mem_w.mp hw, mem_w.mp hw', h, h']
    with ω he hc hw hw' h h'
  exact funext fun j ↦ (ok.stage _).echo_unique (he j) (hc j) (hw j) (hw' j) (h j) (h' j)

theorem echo_linear (he : X.s.Tall e)
    (hc : ∀ᶠ n in Scale.uf.f, ∀ j, X.s.Critical x (e n j) (C n j).marks)
    (h : ∀ z ∈ A.w d, ∃ w ∈ A.w e, A.Echo x e C z w) :
    ∃ f : A.w d →ₗ[X.T.target.R] A.w e, ∀ z : A.w d, A.Echo x e C z.1 (f z).1 := by
  have h' (z : A.w d) : ∃ w : A.w e, A.Echo x e C z.1 w.1 := by
    obtain ⟨w, hw, H⟩ := h z.1 z.2
    exact ⟨⟨w, hw⟩, H⟩
  choose f hf using h'
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, hf⟩
  · intro z z'
    exact Subtype.ext (ok.echo_unique he hc (f _).2 (f z + f z').2 (hf _) ((hf _).add (hf _)))
  · intro r z
    exact Subtype.ext (ok.echo_unique he hc (f _).2 (r • f z).2 (hf _) ((hf _).smul r))

/-- Assembly gives a linear map after transfer, characterized by read. -/
theorem assemble (hd : X.s.Tall d) (he : X.s.Tall e) (hc : X.s.Deals x d e C) :
    ∃ f : A.w d →ₗ[X.T.target.R] A.w e, ∀ (z : A.w d) (w : A.w e),
      A.Read x d e C z.1 w.1 ↔ f z = w := by
  have crit : ∀ᶠ n in Scale.uf.f, ∀ j, X.s.Critical x (e n j) (C n j).marks :=
    hc.mono fun _ h j ↦ (h j).1
  obtain ⟨f, hf⟩ := ok.echo_linear he crit (fun _ ↦ ok.echo_exists hd he hc)
  refine ⟨f, fun z w ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact Subtype.ext (ok.echo_unique he crit (f z).2 w.2 (hf z) (h.echo he hc))
  rintro rfl
  exact ok.read hd he hc z.2 (f z).2 (hf z)

end OK
end System

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
