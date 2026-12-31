module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Tester.Relation
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Stencil.Blocks

/-! # Combining transfer, motion and block cancellation -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Stencil.Chart
open PowerSeries Grid Tester

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {x : Ω} {S : Stencil K x} {m : ℕ}
  (G : S.Chart (none : Row m S.r))
  [Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω]
  (hx : Transcendental K x)
  {M : Type} [Field M] {j : PS Ω →+* M}
  {T : Type} [Field T] [Algebra (RatFunc M) T]

local notation "J" => Row m S.r
local notation "L" => J × Fin S.d
local notation "Q" => Fin (m*S.r+1) × Fin S.d
local notation "idΩ" => AlgHom.id K Ω
local notation "v" => IsScalarTower.toAlgHom K Ω (Polynomial Ω)

def path (p : PS Ω) := line Ω * const Ω p

private lemma mapEqn {A B F : Type} [CommRing A] [CommRing B] [Fintype F] {d n : ℕ}
    (f : A →+* B) {x : A} {b : Fin d → A} {c : F → A} {q : Fin n × Fin d → A}
    (e : sectionEqn x b c q = 0) :
    sectionEqn (f x) (fun i => f (b i)) (fun i => f (c i)) (fun i => f (q i)) = 0 := by
  simpa [sectionEqn,dot,mon] using congrArg f e

private lemma permutes (U : Screen j T) (g : T ≃ₐ[RatFunc M] T) (q : Q → PS Ω)
    (d : L → family Ω) (e : ∀ a, G.error hx v a (d a) (fun i => path (q i)) = 0) :
    let σ a := G.move hx v a (d a)
    ∃ w : Equiv.Perm L, ∀ a y, S.Reads y →
      g (U.showFamily (σ a y)) = U.showFamily (σ (w a) y) := by
  intro σ
  let f := U.showFamily
  let := (f.comp (algebraMap K _)).toAlgebra
  let t : family Ω →ₐ[K] T := { f with commutes' := fun _ => rfl }
  let τ a := t.comp (σ a)
  have fixed y : g (f (const Ω y)) = f (const Ω y) := by unfold f; rw [U.here,g.commutes]

  have cen y : g (f (C (v y))) = f (C (v y)) := by
    simpa [const] using fixed (C y)
  have hk y : g (algebraMap K T y) = algebraMap K T y := by
    change g (f (algebraMap K _ _)) = f (algebraMap K _ _)
    rw [algebraMap_apply, ← (v).commutes]; exact cen _
  let r : T →ₐ[K] T := { g.toAlgHom.toRingHom with commutes' := hk }
  have cancel {a b y} (h : τ a y = τ b y) : G.roots a y = G.roots b y := by
    apply (v).injective
    change v _ = v _
    rw [← G.start hx v a (d a) y, ← G.start hx v b (d b) y]
    exact congrArg constantCoeff (U.inj h)
  refine S.permutes τ (fun a b h => G.sep (Prod.ext (cancel (congrArg Prod.fst h))
    (funext fun _ => cancel (congrFun (congrArg Prod.snd h) _))))
    (show Fintype.card J * S.d ≤ Fintype.card L by
      rw [Fintype.card_prod,Fintype.card_fin]) (fun j : J => f (C (v (G.c j)))) Fintype.card_pos ?_
    (fun i => f (X * path (q i))) ?_ r (fun _ => cen _) ?_
  · simp [Row,Slots,Nat.add_mul]
    omega
  · exact fun a => mapEqn f (G.curve hx v a (e a))
  · intro i
    have hz : g (f X) = f X := by simpa [const] using fixed X
    have hl : g (f (line Ω)) = f (line Ω) := by unfold f; rw [U.time,g.commutes]
    change g _ = _
    simp only [path,map_mul,hz,hl,fixed]

private lemma finish {a : L} {q : Q → family Ω} {d : family Ω}
    (e : G.error hx v a d q = 0)
    (t : Ω) (z : PS Ω) (e' : G.error hx idΩ a z (fun i => atPt t (q i)) = 0) :
    (atPt t).comp (G.move hx v a d).toRingHom = (G.move hx idΩ a z).toRingHom := by
  let p : Polynomial Ω →ₐ[K] Ω :=
    { Polynomial.evalRingHom t with commutes' := fun y =>
        (show Polynomial.eval t _ = _ by rw [← (v).commutes]; exact Polynomial.eval_C) }
  have hp (y) : p (v y) = idΩ y := Polynomial.eval_C
  have dz := G.unique hx idΩ a (G.transport hx v a p idΩ hp e) e'
  rw [← dz]
  exact RingHom.ext (G.map_move hx v a p idΩ hp d)

variable [CharZero M] [IsAlgClosed M] [IsAlgClosed T]
  {R : Subring K} {A : Deck Ω} {n : ℕ} {I : Type} [Fintype I]


lemma compare (P : Pool R) (h : A.Covers (R.map (algebraMap K Ω)))
    {y : I → Ω} (b : Based A (R.map (algebraMap K Ω)) y) (r : ∀ i, S.Reads (y i))
    (z : (A.cech (R.map (algebraMap K Ω))).H n) (U : Screen j T)
    (d : L → PS Ω) (q : Q → PS Ω) (e : ∀ a, G.error hx idΩ a (d a) q = 0) :
    ∑ a, probe j (h.germ z) (G.move hx idΩ a (d a)).toRingHom =
      ∑ a, probe j (h.germ z) (G.move hx idΩ a 0).toRingHom := by
  choose p k using fun a => G.single hx v a (fun i => path (q i))
  have main := relation (P.map _) h b z U (fun a => (G.move hx v a (p a)).toRingHom)
    (by
      rintro a _ ⟨w,_,rfl⟩
      simp [const,algebraMap_apply])
    (by
      intro g
      obtain ⟨w,s⟩ := G.permutes hx U g q p k
      exact ⟨w,fun a i => s a _ (r i)⟩)
  refine Eq.trans (Finset.sum_congr rfl ?_) (main.trans (Finset.sum_congr rfl ?_))
  · intro a _
    rw [G.finish hx (k a) 1 (d a) (by simpa [path] using e a)]
  · intro a _
    rw [G.finish hx (k a) 0 0 (by simp [path,error])]

end Stencil.Chart

namespace Tester
open scoped IntermediateField
open PowerSeries

variable {K Ω M : Type} [Field K] [Field Ω] [Algebra K Ω] {x : Ω} [Field M]
  [Infinite K] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K⟮x⟯ Ω]
  [CharZero M] [IsAlgClosed M]
  {R : Subring K} {n m : ℕ} {j : PS Ω →+* M}

theorem pencil (P : Pool R) (hx : Transcendental K x) (hm : m ≠ 0)
    (hj : Function.Injective j) (α : H (R.map (algebraMap K Ω)) n)
    {E : Type*} [AddCommGroup E] (f : H (((R.map (algebraMap K Ω))).map (base j)) n →+ E)
    (kill : ∀ p, m • f (probe j α p) = 0) :
    ∃ p : Ω →ₐ[K] PS Ω, p x = C x + X ∧
      f (probe j α p.toRingHom) = f (probe j α C) := by
  obtain ⟨A,h,z,rfl⟩ := H.represent α
  obtain ⟨I,_,y,b⟩ := basis h
  obtain ⟨S,r⟩ := Stencil.create (K := K) (x := x) y
  obtain ⟨G⟩ := S.chart hx (none : Stencil.Row m S.r)
  obtain ⟨T,_,_,_,U⟩ := screen j hj
  obtain ⟨U⟩ := U
  have : Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω := Flow.etale
  let g := G.move hx (AlgHom.id K Ω)
  let a : Stencil.Row m S.r × Fin S.d := (none,S.main)
  have o : G.roots a = _ := G.origin
  have gx := G.move_x hx (AlgHom.id K Ω) a 1
  rw [← G.roots_x a,o,mul_one] at gx
  have gy : (g a 0).toRingHom = C := RingHom.ext fun y => by
    change g a 0 y = _
    unfold g
    rw [G.zero,o]; rfl
  refine ⟨g a 1,gx,?_⟩
  rw [← gy]
  refine G.collapse hx (Nat.cast_ne_zero.mpr hm)
    (fun a d => f (probe j (h.germ z) (g a d).toRingHom)) (fun _ _ => kill _)
    (fun d q e => ?_)
  rw [← map_sum, ← map_sum]
  exact congrArg f (G.compare hx P h b r z U d q e)

end Tester
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

