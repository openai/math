module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Badge
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Making reservations for packets

An ingredient parametrized by a latch and two jet-order parameters
is reservable if it has a flexible blueprint that can subsequently
be enrolled to achieve it. This packages the finite logistics,
leaving the packet construction to verify reservability for each
type of ingredient independently (no simultaneous descent).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Reserve

open Ad.Door Common.TruncPath Plate
open scoped TensorProduct

abbrev Ingredient : Type _ := ∀ (L : Latch) (t : Tip L.U),
  Arc t.base L.one → ℕ → ℕ → Prop

@[expose] def Plan (P : Ingredient) (r N : ℕ) : Prop :=
  ∃ (d : ℕ) (b : BaseLeaf d (AlgebraicClosure ℚ)) (p : Blueprint d (AlgebraicClosure ℚ)),
    p.atZero = b.square ∧
    ∀ (L : Latch) t a (bk : BaseLeaf d L.K) (f : Flower L d), f.Splits bk →
      bk.bc L.K.val.toRingHom = b → f.blue = p → P L t a r N

@[expose] def Reservable (P : Ingredient) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ N, Plan P r N

theorem latchPath (L : Latch) : PathConnectedSpace L.U := by
  have : IsPathConnected L.Uᶜᶜ :=
    L.minus.finite_compl.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  rwa [compl_compl, isPathConnected_iff_pathConnectedSpace] at this

private theorem fulfill {I : Type} [Finite I] (P : I → Ingredient)
    (r N : I → ℕ) (hp : ∀ i, Plan (P i) (r i) (N i)) :
    ∃ L t a, ∀ i, P i L t a (r i) (N i) := by
  classical
  cases nonempty_fintype I
  choose d b p hc hf using hp
  obtain ⟨L,f,he,hex⟩ := enroll p (Finset.univ.biUnion fun i ↦ (b i).g.coefficients)
  obtain ⟨t⟩ := (inferInstance : Nonempty (Tip L.U))
  have := latchPath L
  let a : Arc t.base L.one := .mk (PathConnectedSpace.somePath _ _)
  refine ⟨L,t,a,?_⟩
  intro i
  obtain ⟨bk,hk⟩ := (b i).descend L.K.val.toRingHom.injective (fun x hx ↦
    ⟨⟨x,hex x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩)⟩,rfl⟩)
  exact hf i L t a bk (f i) (by rw [(f i).splits_iff, hk, he, hc]) hk (he i)

abbrev Probe := ∀ (L : Latch) (t : Tip L.U), Arc t.base L.one → ℂ → Univ t.base

variable {V : Type} [AddCommGroup V] [Module ℚ V]

@[expose] def wish (u : Probe) (X : Rzn V) (n : ℕ) (v w : ℂ ⊗[ℚ] V) : Ingredient :=
  fun L t a r N ↦ ∃ c : Column X n L t a v w, Fertile c.S (u L t a) r N

@[expose] def shift (u : Probe) (m : ℕ) : Ingredient :=
  fun L t a r N ↦ ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (S : Seed L t a κ), Fertile S (u L t a) r N ∧ ToricExample S m

theorem ripe (rule : ToricRule) {X : Rzn V} {u : Probe} {n : ℕ}
    (hn : 1 ≤ n) (dim : 3 ≤ Module.finrank ℚ V)
    (hw : ∀ v ∈ X.D, ∀ w ∈ X.D, v ≠ 0 → Reservable (wish u X n v w))
    (hs : ∀ m, 0 < m → Reservable (shift u m)) :
    Ripe X := by
  refine ⟨dim,n,hn,?_⟩
  intro J _ v w hv hw' hne
  cases nonempty_fintype J
  obtain ⟨r,N,hp,st⟩ := stagger (fun j ↦ Plan (wish u X n (v j) (w j)))
    (fun j ↦ hw _ (hv j) _ (hw' j) (hne j))
  let K := Finset.univ.sup N
  obtain ⟨s,R,hq,st'⟩ := stagger (fun (i : Shift (2*n)) k ↦ Plan (shift u i) (k + 2*K))
    (fun i k hk ↦ hs i i.property.1 _ (by omega))
  let b i := s i + 2*K
  obtain ⟨L,t,a,h⟩ := fulfill
    (Sum.elim (fun j ↦ wish u X n (v j) (w j)) (fun i : Shift (2*n) ↦ shift u i))
    (Sum.elim r b) (Sum.elim N R) (Sum.rec hp hq)
  choose c hc using (show ∀ j, ∃ c : Column X n L t a (v j) (w j),
    Fertile c.S (u L t a) (r j) (N j) from fun j ↦ h (.inl j))
  have st'' i j (hne : i ≠ j) : R i ≤ b j ∨ R j ≤ b i := by
    have := st' i j hne
    dsimp [b]; omega
  have bd (j) : N j ≤ K := Finset.le_sup (Finset.mem_univ j)
  refine ⟨⟨L,t,a,c,fun j ↦ prompt_of_stagger rule st'' (fun i ↦ h (.inr i))
    (by omega) (hc j) (fun i ↦ by have := bd j; dsimp [b]; omega),?_⟩⟩
  intro j k hjk
  exact prompt_of_stagger rule st'' (fun i ↦ h (.inr i)) le_rfl
    ((hc j).pair (hc k) (st j k hjk))
    (fun i ↦ by have := bd j; have := bd k; dsimp [b]; omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Reserve
