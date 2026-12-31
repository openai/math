module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Serial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ward

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-!
# Reading a burst in color

Criterion for a marking gap. The trigger here is at a safe-chamber
price; it need not be the diagonal price used for wages.
-/

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L} {c : Cup r}
variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

open Arch

variable [Finite Λ] {j : U.Branch V} {H : Flight z w j g} {m : S.Move}
  {q : r.o.D.Obj → ℂ}

/-- The socket arrow is fixed by the wake; this certificate may use
any witness that it is an isomorphism. -/
@[expose] def Strikes (c : Cup r) (W : Wake H r.a r.o r.η)
    (p : SSP.Prize Λ g base core) (hm : Snug L m) : Prop :=
  ∃ e, Socket W e ∧ ∃ bond, Spark r.η e p hm c.j c.d c.u bond

lemma serve [WardAPI] [S.Pulls] [U.CI] [V.CI]
    {W : Wake H r.a r.o r.η}
    {hm : Snug L m} (t : Zone F) (flint : Flint W p hm t q)
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {o : Aperture w F d}
    (ant : Antenna H a o) (ha : a.Opens r.a) (ho : o.Opens r.o)
    (h : c.Clear) (hs : Strikes c W p hm) :
    Burst r.o q c.d c.u := by
  obtain ⟨_,he,_,spark⟩ := hs
  obtain ⟨t,ht⟩ := t
  exact ward_burst W flint ant ha ho (fun i => lt_of_lt_of_le one_pos (ht i))
    he spark (h.upgrade ⟨t,ht⟩) (h.pin _)

/-- A complementary weight on payouts. -/
@[expose] def Watermark {D E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Bill.Index → E →ₗ[ℝ] (D → ℝ)) : Prop :=
  ∃ u X k, k ≠ 0 ∧ ∀ i, f i u X = if i 0 = 0 then k else 0

lemma Copies.watermark {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E →ₗ[ℝ] (r.o.D.Obj → ℝ)}
    {f : Bill.Index → E →ₗ[ℝ] (c.C.Obj → ℝ)}
    (hc : Copies c v f) (hb : Burst r.o q c.d c.u)
    (re : ∃ u, ∀ X, v u X = (q X).re) (im : ∃ u, ∀ X, v u X = (q X).im) :
    Watermark f := by
  obtain ⟨X,k,hk,h⟩ := hb
  by_cases d : k.re = 0
  · obtain ⟨u,hu⟩ := im
    refine ⟨u,X,k.im,fun e => hk (Complex.ext d e),fun i => ?_⟩
    obtain ⟨Y,⟨e⟩,t⟩ := h i
    rw [hc i u X Y e, hu, t]
    split <;> rfl
  · obtain ⟨u,hu⟩ := re
    refine ⟨u,X,k.re,d,fun i => ?_⟩
    obtain ⟨Y,⟨e⟩,t⟩ := h i
    rw [hc i u X Y e, hu, t]
    split <;> rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
