module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.TensorLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pipe.Contract

/-!
# Packet interface

Boundary to the geometric packet construction for the period-orbit
argument. The [geometric input](P6/PoGeo/RipeProof.lean)
shows that under `ToricRule`, every eligible realization has a twist
that is a subquotient of a ripe realization.

We need enough realizations `X` with property `Ripe`: we can prescribe
any finite array of column jets and get a packet. Each column has a seed
and an arithmetic pipe to `X`. We can further tensor-shift all of them
by Tate factors in range (provided by badges).

This file also supplies the tag pipe for tensor shifts, used on both
sides of this interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Plate Ad.Door Common.TruncPath P6.PoGeo Filter Matrix
open scoped TensorProduct Topology

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace Plate.Rzn

def leaf (X : Rzn V) : Leaf V where
  mono := 1
  gal := X.ρ

lemma Hom.leaf {X : Rzn V} {Y : Rzn W} {f} (h : X.Hom Y f) : X.leaf.Hom Y.leaf f :=
  ⟨fun _ ↦ rfl, h.gal⟩

end Plate.Rzn

namespace Ad.Door.Seed
variable (S : Seed L t a ι)

/-- Arithmetic leaf from a seed: monodromy is the given action of
turn (inverse transport). The Galois action given on an open subgroup
is extended by identity elsewhere. -/
def leaf : Leaf (ι → ℚ) := Leaf.mat (S.M t.turn) S.gal

lemma leaf_mono (x) : S.leaf.mono x = VHS.extendMat ℚ (S.M t.turn) *ᵥ x := rfl

lemma leaf_gal (g : L.G) (x) :
    BC.col ℚ ℚ_[2] ι (S.leaf.gal g.val x) =
      VHS.extendMat ℚ_[2] (S.gal g) *ᵥ BC.col ℚ ℚ_[2] ι x :=
  Leaf.col_gal_mat_coe (S.M t.turn) S.gal g x

/-- Flag at the limit. -/
def far (i : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (ι → ℚ)) := Leaf.flag S.limit i

/-- Actual flag. -/
def near (τ : ℂ) (i : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (ι → ℚ)) :=
  Leaf.flag (S.F (t.mark τ)) i

lemma mem_far (i : ℤ) (x) : x ∈ S.far i ↔ BC.col ℚ ℂ ι x ∈ S.limit i := Iff.rfl

lemma mem_near (τ : ℂ) (i : ℤ) (x) :
    x ∈ S.near τ i ↔ BC.col ℚ ℂ ι x ∈ S.F (t.mark τ) i := Iff.rfl

private lemma lim_anti : Antitone S.limit := by
  obtain ⟨_, hg⟩ := S.cusp.frames_limit
  exact hg.antitone

lemma far_antitone : Antitone S.far := Leaf.flag_antitone S.lim_anti

lemma near_antitone (τ : ℂ) : Antitone (S.near τ) :=
  Leaf.flag_antitone (S.ortho _).toFrames.antitone

end Ad.Door.Seed

namespace P6.PoGeo
namespace Pipe
variable (S : Seed L t a ι) (T : Seed L t a κ)

/-- Separate coordinates of a Kronecker product. -/
@[no_expose] def unknot : Pipe (S.tensor T).leaf (S.leaf.tensor T.leaf) :=
  Knit.raw (S.M t.turn) S.gal (T.M t.turn) T.gal

lemma hits_unknot_far (i : ℤ) :
    (unknot S T).hits ((S.tensor T).far i) = overlay S.far T.far i := by
  have e : (S.tensor T).limit = VHS.tensorFil S.limit T.limit :=
    VHS.System.tensor_limit S.toSystem T.toSystem S.cusp T.cusp
  rw [Seed.far, e]
  exact Knit.hits_raw (S.M t.turn) S.gal (T.M t.turn) T.gal S.lim_anti T.limit i

lemma hits_unknot_near (τ : ℂ) (i : ℤ) :
    (unknot S T).hits ((S.tensor T).near τ i) = overlay (S.near τ) (T.near τ) i :=
  Knit.hits_raw (S.M t.turn) S.gal (T.M t.turn) T.gal
    (S.ortho (t.mark τ)).toFrames.antitone (T.F (t.mark τ)) i

variable {T} {b : ℤ}
variable (p : Pipe T.leaf (Leaf.tate b))

/-- Extend a tag to the tensor product. -/
@[no_expose] def tag (S : Seed L t a ι) (p : Pipe T.leaf (Leaf.tate b)) :
    Pipe (S.tensor T).leaf (S.leaf.twist b) :=
  (unknot S T).thenPipe (Endcap.strip _ p)

lemma hits_tag_far {j : ℤ} (hp : p.Edge T.far j) (i : ℤ) :
    (tag S p).hits ((S.tensor T).far i) = S.far (i-j) := by
  rw [tag, hits_thenPipe, hits_unknot_far]
  exact Endcap.hits_strip _ p S.far_antitone T.far_antitone hp i

lemma hits_tag_near {j : ℤ} {τ : ℂ} (hp : p.Edge (T.near τ) j) (i : ℤ) :
    (tag S p).hits ((S.tensor T).near τ i) = S.near τ (i-j) := by
  rw [tag, hits_thenPipe, hits_unknot_near]
  exact Endcap.hits_strip _ p (S.near_antitone τ) (T.near_antitone τ) hp i

end Pipe

/-- Tate detection rule allowed in packet construction. -/
def ToricRule : Prop :=
  ∀ {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Seed L t a ι), S.Generates →
    ∀ {b : ℤ} (p : Pipe S.leaf (Leaf.tate b)), p.Edge S.far 0 → b = 0

/-- One column. -/
structure Column (X : Rzn V) (n : ℕ) (L : Latch) (t : Tip L.U) (a : Arc t.base L.one)
    (v w : ℂ ⊗[ℚ] V) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  S : Seed L t a ι
  sp : Pipe S.leaf X.leaf
  top : S.far (-(n:ℤ)) = ⊤
  bot : S.far ((n:ℤ)+1) = ⊥
  upper i : sp.hits (S.far i) ≤ X.F i
  c : ℂ → ℂ ⊗[ℚ] V
  dc : ℂ → ℂ ⊗[ℚ] V
  zero : c 0 = v
  dzero : dc 0 = w
  deriv (e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ) :
    ∀ᶠ z in 𝓝 0, HasDerivAt (fun s ↦ e (c s)) (e (dc z)) z
  plume (e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ) :
    (∀ x ∈ X.D, e x ∈ alg) → Plume (fun s ↦ e (c s))
  reads : ∀ᶠ τ in high,
    sp.hits (S.near τ n) = ℂ ∙ c (qexp τ) ∧
    dc (qexp τ) ∈ sp.hits (S.near τ ((n:ℤ)-1))

attribute [instance] Column.fin Column.dec

/-- Twist partners. -/
structure Prompt (S : Seed L t a ι) (n : ℕ) : Prop where
  gen : S.Generates
  badges (b : ℤ) (hb : b ≠ 0) (hn : |b| ≤ n) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (T : Seed L t a κ)
      (p : Pipe T.leaf (Leaf.tate b)),
      p.Edge T.far (-b) ∧ (∀ᶠ τ in high, p.Edge (T.near τ) (-b)) ∧
        (S.tensor T).Generates

/-- A packet with its badge guarantee: we can twist the seeds,
or the tensor-product of any distinct pair of columns, up
to the full index range. -/
structure Packet (X : Rzn V) (n : ℕ) {J : Type}
    (v w : J → ℂ ⊗[ℚ] V) where
  L : Latch
  t : Tip L.U
  a : Arc t.base L.one
  cols (j : J) : Column X n L t a (v j) (w j)
  one (j : J) : Prompt (cols j).S n
  two (j k : J) (h : j ≠ k) : Prompt ((cols j).S.tensor (cols k).S) (2*n)

/-- A realization supporting packets for arbitrary de Rham jets. -/
def Ripe (X : Rzn V) : Prop :=
  3 ≤ Module.finrank ℚ V ∧
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (J : Type) [Finite J]
      (v w : J → ℂ ⊗[ℚ] V),
      (∀ j, v j ∈ X.D) → (∀ j, w j ∈ X.D) →
      (∀ j, v j ≠ 0) → Nonempty (Packet X n v w)

end P6.PoGeo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
