module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Balmy
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season

/-!
An annulus corridor with two endpoints, a test width W and three slot
thicknesses. Use `false` for the h₁,h₃ endpoint, `true` for h₂.

`Span` (width and slot crossing) is a pointwise numerical condition.
`Corner` (admissible climate) can be tested at any Era index.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Filter

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

structure Island (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  v : Vesper l y
  z : Bool → v.a.End
  venue : Bool → Venue l y
  W : ℝ
  h₁ : ℝ
  h₂ : ℝ
  h₃ : ℝ

namespace Island
variable (d : Island l y)

def mining : ℝ := d.v.a.c

def T (e : Bool) : Terrain l y := d.v.atVenue (d.venue e)

structure Span : Prop where
  mine : 1 ≤ d.mining
  wide : 1 ≤ d.W
  pos : 0 < d.h₃
  lt32 : d.h₃ < d.h₂
  lt21 : d.h₂ < d.h₁
  close : ∃ q, (chart p).Close (d.z false) (d.z true) q ∧
    d.W < (q - d.mining) * (d.h₁ - d.h₂) ∧
    d.W < (q - d.mining) * (d.h₂ - d.h₃)

variable {I J : Type}

structure Corner (U : UFrame I) (f : Face) (u : I → Island l y) : Prop where
  balmy : Vesper.Balmy U f (v ∘ u) (Terrain.Fits f)
  stays (e : Bool) : Vesper.Stays U f (v ∘ u) (fun i => (u i).z e) (fun i => (u i).venue e)
  season (e : Bool) : Terrain.Season U f (fun i => (u i).T e)

variable {U : UFrame I} {V : UFrame J} {f g : Face} {u : I → Island l y}

lemma Corner.reindex (h : Corner U f u) (r : V.Reindex U) :
    Corner V f (u ∘ r) where
  balmy := h.balmy.reindex r
  stays e := r.tendsto.eventually (h.stays e)
  season e := (h.season e).reindex r

private lemma shrinks (s : g ⊆ f) {v : I → Vesper l y} {z : Vesper.Ends v}
    {w : I → Venue l y} (h : Vesper.Stays U f v z w) :
    Vesper.Stays U g v z w :=
  Eventually.mono h fun _ k _ i => k _ (Finset.image_subset_image s i)

lemma Corner.mono (h : Corner U f u) (s : g ⊆ f) : Corner U g u where
  balmy := {
    tunes := fun _ i => h.balmy.tunes _ (Finset.image_subset_image s i)
    trap := by
      intro _ _ e z hz
      obtain ⟨w,t,j,k,n⟩ := h.balmy.trap e z hz
      exact ⟨w, t, ⟨shrinks s j.stays, j.climate.mono s⟩, k.mono s, n⟩
  }
  stays e := shrinks s (h.stays e)
  season e := (h.season e).mono s

end Island
end OAI.NumberTheory.Langlands.ArithmeticShtukas
