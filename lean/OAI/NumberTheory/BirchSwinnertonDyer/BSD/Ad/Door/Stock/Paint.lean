module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.StockCore

/-!
# Register frames

For each permutation register, frame and inverse. Entries in one finite palette
even as register varies through arbitrarily large finite G-sets. Supported along orbits.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock
open Module

variable {B : Latch} {t : Tip B.U} (S : Stock B t)
    {Z : Type} [Fintype Z] [DecidableEq Z]

structure Paint (π : S.G →* Equiv.Perm Z) where
  F : Matrix Z Z S.X.S
  H : Matrix Z Z S.X.S
  cancel : F * H = 1
  left (g i j) : S.deck g (F i j) = F (π g i) j
  right (g i j) : S.deck g (H i j) = H i (π g j)

private lemma exists_paint (π : S.G →* Equiv.Perm Z) : Nonempty (S.Paint π) := by
  classical
  obtain ⟨Y,e,he⟩ := Bark.realize B.minus.ardy (π.comp S.ρ)
    (S.continuous.mono fun _ h => by rw [MonoidHom.comp_apply,h,map_one])
  choose φ hφ using fun z => S.full Y (fun g => e (π g z)) (by intros; rw [map_mul,he]; rfl)
  have hd z g s : S.deck g (φ z s) = φ (π g z) s :=
    S.ext (by intros; rw [S.branch_deck,hφ,hφ,map_mul]; rfl)
  let d := finBasis B.R Y.S
  let u := (Y.crown d (B.probe t)).indexEquiv (Pi.basisFun ..)
  let b := d.reindex (u.trans e.symm)
  obtain ⟨v,hv⟩ := Y.exists_dual b
  refine ⟨⟨.of fun z i => φ z (b i),.of fun i z => φ z (v i),?_,fun _ _ _ => hd ..,
    fun _ _ _ => hd ..⟩⟩
  ext i j
  refine S.ext fun {a} p g => ?_
  simp only [Matrix.mul_apply,Matrix.of_apply,map_sum,map_mul,hφ,hv,Matrix.one_apply]
  simp

variable {S} {π : S.G →* Equiv.Perm Z}

structure Paint.Clean (P : S.Paint π) (pal : Set S.X.S) : Prop where
  F_mem (i j) : P.F i j ∈ pal
  H_mem (i j) : P.H i j ∈ pal
  supported (i j) : (¬∃ g, π g i = j) → P.F i j = 0 ∧ P.H i j = 0

open Matrix in
private lemma block {pal : Set S.X.S} (hz : 0 ∈ pal)
    {I : Type} [Fintype I] (Y : I → Type) [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (q : ∀ i, S.G →* Equiv.Perm (Y i))
    (P : ∀ i, S.Paint (q i)) (h : ∀ i, (P i).Clean pal)
    (e : Sigma Y ≃ Z) (he : ∀ g i x, π g (e ⟨i,x⟩) = e ⟨i,q i g x⟩) :
    ∃ P : S.Paint π, P.Clean pal := by
  classical
  let F := fun i => (P i).F
  let H := fun i => (P i).H
  let A := reindex e e (blockDiagonal' F)
  let B := reindex e e (blockDiagonal' H)
  have AB : A * B = 1 := by
    unfold A B
    rw [reindex_apply,reindex_apply,submatrix_mul_equiv,← blockDiagonal'_mul,
      show (fun i => F i * H i) = 1 from funext (fun i => (P i).cancel),
      blockDiagonal'_one]
    ext; simp [Matrix.one_apply]
  have check (u v : Z) :
      (∀ g, S.deck g (A u v) = A (π g u) v) ∧
      (∀ g, S.deck g (B u v) = B u (π g v)) ∧
      A u v ∈ pal ∧ B u v ∈ pal ∧
      ((¬∃ g, π g u = v) → A u v = 0 ∧ B u v = 0) := by
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective u
    obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective v
    simp only [A,B,reindex_apply,submatrix_apply,he,Equiv.symm_apply_apply]
    by_cases ij : i = j
    · subst j
      simp only [blockDiagonal'_apply_eq]
      refine ⟨fun g => (P i).left ..,fun g => (P i).right ..,(h i).F_mem ..,(h i).H_mem ..,
        fun ne => (h i).supported _ _ ?_⟩
      rintro ⟨g,hg⟩; exact ne ⟨g,by rw [hg]⟩
    · simp [blockDiagonal'_apply_ne _ _ _ ij, hz]
  exact ⟨⟨A,B,AB,fun g i j => (check i j).1 g, fun g i j => (check i j).2.1 g⟩,
    fun i j => (check i j).2.2.1, fun i j => (check i j).2.2.2.1,
    fun i j => (check i j).2.2.2.2⟩

variable (S)
open MulAction

lemma palette : ∃ pal : Set S.X.S, pal.Finite ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (π : S.G →* Equiv.Perm Z),
      ∃ P : S.Paint π, P.Clean pal := by
  classical
  let q (H : Subgroup S.G) := MulAction.toPermHom S.G (S.G ⧸ H)
  let P (H) := (S.exists_paint (q H)).some
  let pal := insert 0 (⋃ H, ⋃ i, ⋃ j, ({(P H).F i j, (P H).H i j} : Set S.X.S))
  have hp H : (P H).Clean pal := by
    refine ⟨fun i j => Or.inr (Set.mem_iUnion.mpr ⟨H,Set.mem_iUnion.mpr
      ⟨i,Set.mem_iUnion.mpr ⟨j,Or.inl rfl⟩⟩⟩),fun i j => Or.inr (Set.mem_iUnion.mpr
      ⟨H,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Or.inr rfl⟩⟩⟩),
      fun i j ne => (ne (exists_smul_eq S.G i j)).elim⟩
  refine ⟨pal,(Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion
    fun _ => (Set.finite_singleton _).insert _).insert _, ?_⟩
  intro Z _ _ π
  let := MulAction.compHom Z π
  let H (i : Quotient (orbitRel S.G Z)) := stabilizer S.G i.out
  let e := (selfEquivSigmaOrbitsQuotientStabilizer S.G Z).symm
  let fin (K : Subgroup S.G) : Fintype (S.G ⧸ K) := inferInstance
  let dec (K : Subgroup S.G) : DecidableEq (S.G ⧸ K) := inferInstance
  refine @block _ _ S Z _ _ π pal (Or.inl rfl) _ _ (fun i => S.G ⧸ H i)
    (fun i => fin (H i)) (fun i => dec (H i)) (fun i => q (H i))
    (fun i => P (H i)) (fun i => hp (H i)) e fun g i x => ?_
  exact (ofQuotientStabilizer_smul S.G i.out g x).symm

def dyes : Set S.X.S := S.palette.choose

lemma dyes_finite : S.dyes.Finite := S.palette.choose_spec.1

def paint (π : S.G →* Equiv.Perm Z) := (S.palette.choose_spec.2 π).choose

lemma clean (π : S.G →* Equiv.Perm Z) : (S.paint π).Clean S.dyes :=
  (S.palette.choose_spec.2 π).choose_spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock
