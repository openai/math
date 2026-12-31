module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd

/-!
# Tate PP test for FIN

A graph of finitely many spaces
(twist sections) with maps; test any vertex tuple whose discrepancy on
each edge is in the sum of three spaces. Is the test trivial, i.e.,
must every such tuple already be a sum at each vertex?

This file defines the grammar and point transfer, and shows triviality
is invariant under a doubled iso (in fact any nonempty power).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace FIN

structure Rack (R : Type) [Ring R] {V E : Type} (x y : E → V) where
  v : V → Ob R
  h : V → Ob R
  s : V → Ob R
  e : E → Ob R
  l : E → Ob R
  r : E → Ob R
  k : E → Ob R
  vh : ∀ i, h i →ₗ[R] v i
  vs : ∀ i, s i →ₗ[R] v i
  el : ∀ i, l i →ₗ[R] e i
  er : ∀ i, r i →ₗ[R] e i
  ek : ∀ i, k i →ₗ[R] e i
  evx : ∀ i, v (x i) →ₗ[R] e i
  evy : ∀ i, v (y i) →ₗ[R] e i

namespace Rack

variable {V E R S : Type} [Ring R] [Ring S] {x y : E → V}
variable (D : Rack R x y) (D' : Rack S x y)

/-- Triviality of a Tate test. -/
def Trivial : Prop :=
  ∀ a : ∀ i, D.v i,
    (∀ i : E, ∃ l r k, D.evy i (a (y i)) - D.evx i (a (x i)) =
      D.el i l + D.er i r + D.ek i k) →
    ∀ i : V, ∃ h s, a i = D.vh i h + D.vs i s

structure Iso where
  v : ∀ i, D.v i ≃+ D'.v i
  h : ∀ i, D.h i ≃+ D'.h i
  s : ∀ i, D.s i ≃+ D'.s i
  e : ∀ i, D.e i ≃+ D'.e i
  l : ∀ i, D.l i ≃+ D'.l i
  r : ∀ i, D.r i ≃+ D'.r i
  k : ∀ i, D.k i ≃+ D'.k i
  vh (i z) : v i (D.vh i z) = D'.vh i (h i z)
  vs (i z) : v i (D.vs i z) = D'.vs i (s i z)
  el (i z) : e i (D.el i z) = D'.el i (l i z)
  er (i z) : e i (D.er i z) = D'.er i (r i z)
  ek (i z) : e i (D.ek i z) = D'.ek i (k i z)
  evx (i z) : e i (D.evx i z) = D'.evx i (v (x i) z)
  evy (i z) : e i (D.evy i z) = D'.evy i (v (y i) z)

namespace Iso

variable {D D'} (f : D.Iso D')
include f

def symm : D'.Iso D where
  v i := (f.v i).symm
  h i := (f.h i).symm
  s i := (f.s i).symm
  e i := (f.e i).symm
  l i := (f.l i).symm
  r i := (f.r i).symm
  k i := (f.k i).symm
  vh _ _ := (f.v _).injective (by rw [f.vh]; simp)
  vs _ _ := (f.v _).injective (by rw [f.vs]; simp)
  el _ _ := (f.e _).injective (by rw [f.el]; simp)
  er _ _ := (f.e _).injective (by rw [f.er]; simp)
  ek _ _ := (f.e _).injective (by rw [f.ek]; simp)
  evx _ _ := (f.e _).injective (by rw [f.evx]; simp)
  evy _ _ := (f.e _).injective (by rw [f.evy]; simp)

lemma trivial (h : D'.Trivial) : D.Trivial := by
  intro a e i
  have e' (j : E) : ∃ l r k,
      D'.evy j (f.v _ (a (y j))) - D'.evx j (f.v _ (a (x j))) =
      D'.el j l + D'.er j r + D'.ek j k := by
    obtain ⟨l,r,k,hj⟩ := e j
    exact ⟨f.l j l, f.r j r, f.k j k, by rw [← f.evy, ← f.evx, ← map_sub, hj, map_add, map_add,
      f.el, f.er, f.ek]⟩
  obtain ⟨b,c,eq⟩ := h (fun j => f.v j (a j)) e' i
  exact ⟨(f.h i).symm b, (f.s i).symm c, (f.v i).injective (by
    rw [map_add, f.vh, f.vs, eq]; simp)⟩

end Iso

@[instance_reducible]
def power (ι : Type) : Rack R x y where
  v i := Ob.of _ (ι → D.v i)
  h i := Ob.of _ (ι → D.h i)
  s i := Ob.of _ (ι → D.s i)
  e i := Ob.of _ (ι → D.e i)
  l i := Ob.of _ (ι → D.l i)
  r i := Ob.of _ (ι → D.r i)
  k i := Ob.of _ (ι → D.k i)
  vh i := LinearMap.pi (fun j => D.vh i ∘ₗ LinearMap.proj j)
  vs i := LinearMap.pi (fun j => D.vs i ∘ₗ LinearMap.proj j)
  el i := LinearMap.pi (fun j => D.el i ∘ₗ LinearMap.proj j)
  er i := LinearMap.pi (fun j => D.er i ∘ₗ LinearMap.proj j)
  ek i := LinearMap.pi (fun j => D.ek i ∘ₗ LinearMap.proj j)
  evx i := LinearMap.pi (fun j => D.evx i ∘ₗ LinearMap.proj j)
  evy i := LinearMap.pi (fun j => D.evy i ∘ₗ LinearMap.proj j)

lemma power_trivial (ι : Type) [Nonempty ι] : (D.power ι).Trivial ↔ D.Trivial := by
  constructor
  · intro h a e i
    obtain ⟨b,c,eq⟩ := h (fun i _ => a i) (by
      intro k
      obtain ⟨b,c,d,eq⟩ := e k
      exact ⟨fun _ => b, fun _ => c, fun _ => d, funext fun _ => eq⟩) i
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact ⟨b j, c j, congrFun eq j⟩
  · intro h a e i
    have aux (j : ι) : ∃ b c, a i j = D.vh i b + D.vs i c := by
      refine h (fun i => a i j) ?_ i
      intro k
      obtain ⟨b,c,d,eq⟩ := e k
      exact ⟨b j, c j, d j, congrFun eq j⟩
    choose b c eq using aux
    exact ⟨b,c, funext eq⟩

variable {D D'} in
lemma Iso.trivial_iff {ι κ : Type} [Nonempty ι] [Nonempty κ]
    (f : (D.power ι).Iso (D'.power κ)) : D.Trivial ↔ D'.Trivial := by
  rw [← power_trivial D ι, ← power_trivial D' κ]
  exact ⟨f.symm.trivial, f.trivial⟩

end Rack
end FIN

namespace Point.Transfer

open FIN
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
  {κ : I → Cardinal.{0}} {V E : Type} {x y : E → V}

@[instance_reducible]
def rack (P : Transfer src u s κ) (D : ∀ i, Rack (src i).R x y) : Rack P.target.R x y where
  v j := Ob.of _ (P.Obj fun i => (D i).v j)
  h j := Ob.of _ (P.Obj fun i => (D i).h j)
  s j := Ob.of _ (P.Obj fun i => (D i).s j)
  e j := Ob.of _ (P.Obj fun i => (D i).e j)
  l j := Ob.of _ (P.Obj fun i => (D i).l j)
  r j := Ob.of _ (P.Obj fun i => (D i).r j)
  k j := Ob.of _ (P.Obj fun i => (D i).k j)
  vh j := P.lin fun i => (D i).vh j
  vs j := P.lin fun i => (D i).vs j
  el j := P.lin fun i => (D i).el j
  er j := P.lin fun i => (D i).er j
  ek j := P.lin fun i => (D i).ek j
  evx j := P.lin fun i => (D i).evx j
  evy j := P.lin fun i => (D i).evy j

end Point.Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP
