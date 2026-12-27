module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.GCap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute

/-!
# Cap blocks

Wrapper around GCap for matrix observations in pressure certificates.
`CapBlock` is a scored matrix G with an extra alphabet label on the column
side. These blocks are closed under tensor product (adding column scores),
including taking product alphabets. Also closed under postcomposing with
integral split injections that are cheap on the archimedean side. No bound
on column scores is needed.

Build a table with a block, for displacement of the prescribed length
and any bounded row scores. For this step we require additionally that
the row shape is small (`log #Row = o(t)`). The table charge is
`z + Δ/J²` where z is the block charge and Δ a bound on row score spread.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter Row
open scoped NumberField Topology

namespace Row.Mat

variable {I S : Type} [CommRing S] {A B C D : Shape I}

/-- Has a left inverse. -/
def Retracts (g : Mat A B S) := ∃ f : Mat B A S, f ◆ g = 1

lemma Retracts.mm {f : Mat A B S} {g : Mat B C S} (hf : Retracts f) (hg : Retracts g) :
    Retracts (f ◆ g) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine ⟨s ◆ r, ?_⟩
  rw [mm_assoc, ← mm_assoc r, hr, one_mm, hs]

lemma Retracts.kron {f : Mat A B S} {g : Mat C D S} (hf : Retracts f) (hg : Retracts g) :
    Retracts (f ⍟ g) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  exact ⟨r ⍟ s, by rw [kron_mm, hr, hs, kron_one]⟩

lemma Retracts.reindex (e : Reindex A B) : Retracts (e.mat S) :=
  ⟨_, e.sx⟩

lemma Retracts.card_le [Nontrivial S] {g : Mat A B S} (hg : Retracts g) (i) :
    B.card i ≤ A.card i := by
  classical
  obtain ⟨f,h⟩ := hg
  have e : f i * g i = 1 := congrFun h i
  have l : Function.LeftInverse (f i).mulVecLin (g i).mulVecLin := by
    intro x
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, e, Matrix.mulVecLin_one]; rfl
  simpa [Shape.card] using LinearMap.finrank_le_finrank_of_injective l.injective

/-- Add a trivial alphabet label. -/
def blank (g : Mat A B S) : Mat A (Shape.const Unit * B) S :=
  fun i => Matrix.of fun r c => g i r c.2

omit [CommRing S] in
@[simp] lemma blank_apply (g : Mat A B S) (i r c) :
    g.blank i r c = g i r c.2 := rfl

lemma Retracts.blank {g : Mat A B S} (h : Retracts g) : Retracts g.blank := by
  rw [show g.blank = g ◆ (Reindex.unitL B).mat _ by
    ext; rw [mm_apply,Reindex.mm_mat_apply]; rfl]
  exact h.mm (.reindex _)

end Row.Mat

variable (F : Type) [Field F] [NumberField F] [Places F]

structure CapBlock (U J : ℝ) (Λ : Type) [Fintype Λ] (R : Shape Temp) where
  C : Shape Temp
  [nonempty (t) : Nonempty (C t)]
  g : Mat R (Shape.const Λ * C) (𝓞 F)
  p : ∀ t, C t → ℝ
  z : ℝ
  split : g.Retracts
  gauge : GCap U J g p z

attribute [instance] CapBlock.nonempty

namespace CapBlock

variable {F} {U J : ℝ} {Λ Λ' : Type} [Fintype Λ] [Fintype Λ']
variable {R R' C : Shape Temp}
variable (A : CapBlock F U J Λ R) (B : CapBlock F U J Λ' R')

def cheap (U J : ℝ) [∀ t, Nonempty (C t)]
    (g : Mat R (Shape.const Λ * C) (𝓞 F)) (p : ∀ t, C t → ℝ)
    (hs : g.Retracts) (hb : ∃ K, ∀ t r i (σ : IPlace F), σ.abs (g t r i) ≤ K) :
    CapBlock F U J Λ R where
  C := C
  g := g
  p := p
  z := 0
  split := hs
  gauge := GCap.cheap _ _ _ hb

def blank [∀ t, Nonempty (C t)] {g : Mat R C (𝓞 F)} {p : ∀ t, C t → ℝ} {z}
    (hs : g.Retracts) (h : GCap U J g.blank p z) :
    CapBlock F U J Unit R where
  C := C
  g := g.blank
  p := p
  z := z
  split := hs.blank
  gauge := h

/-- Pass the alphabet unchanged, up to renumbering the row, with a dummy column leg. -/
def wire (F : Type) [Field F] [NumberField F] [Places F] (U J : ℝ)
    (e : Reindex (Shape.const Λ) R) : CapBlock F U J Λ R :=
  cheap (C:=1) U J (((Reindex.unitR _).trans e).mat _) 0 (.reindex _) (by
    refine ⟨1, fun t r i σ => ?_⟩
    rw [Reindex.mat_apply]
    split <;> simp)

def post (f : Mat R' R (𝓞 F)) (hs : f.Retracts)
    (hb : ∃ K, ∀ t s (σ : IPlace F), ∑ r, σ.abs (f t s r) ≤ K) :
    CapBlock F U J Λ R' where
  C := A.C
  g := f ◆ A.g
  p := A.p
  z := A.z
  split := hs.mm A.split
  gauge := A.gauge.post hb

def shuffle : Reindex (Shape.const (Λ × Λ') * (A.C * B.C))
    ((Shape.const Λ * A.C) * (Shape.const Λ' * B.C)) :=
  fun _ => Equiv.prodProdProdComm ..

def tensor : CapBlock F U J (Λ × Λ') (R * R') where
  C := A.C * B.C
  nonempty t := inferInstanceAs (Nonempty (A.C t × B.C t))
  g := A.g ⍟ B.g ◆ (A.shuffle B).mat _
  p t i := A.p t i.1 + B.p t i.2
  z := A.z + B.z
  split := (A.split.kron B.split).mm (.reindex _)
  gauge := A.gauge.tensor B.gauge (by
    intro t r a i
    rw [Mat.mm_apply, Reindex.mm_mat_apply]
    rfl)

lemma tensor_g (t) (r : R t × R' t) (a : Λ × Λ') (i : A.C t × B.C t) :
    (A.tensor B).g t r (a,i) = A.g t r.1 (a.1,i.1) * B.g t r.2 (a.2,i.2) := by
  unfold tensor
  dsimp only
  rw [Mat.mm_apply, Reindex.mm_mat_apply]
  rfl

variable (m : ∀ t, R t → ℝ)

def device (t : Temp) : Table.Device F Λ where
  Col := A.C t
  Row := R t
  value a i r := A.g t r (a,i)
  integral _ _ _ v := by exact FPlace.abs_le_one v _
  split := by
    classical
    obtain ⟨f,h⟩ := A.split
    intro a i
    have e (a' i') := congrFun (congrFun (congrFun h t) (a,i)) (a',i')
    refine ⟨fun r => f t (a,i) r, fun _ v => FPlace.abs_le_one v _, ?_, ?_⟩
    · simpa [Matrix.mul_apply] using congrArg (fun x : 𝓞 F => (x : F)) (e a i)
    · intro a' i' h
      have he := e a' i'
      simp only [Mat.one_apply, Matrix.one_apply] at he
      split_ifs at he with e
      · exact (h (Prod.mk.inj e.symm)).elim
      · simpa [Matrix.mul_apply] using congrArg (fun x : 𝓞 F => (x : F)) he
  p i := U * J^3 * A.p t i
  m := m t

variable [Nonempty Λ]

lemma small
    (hR : Tendsto (fun t : Temp => Real.log (R.card t) / t) uTemp (𝓝 0)) :
    Tendsto (fun t => (A.device m t).size / t) uTemp (𝓝 0) := by
  have pos (t) : (1 : ℝ) ≤ A.C.card t := by
    exact_mod_cast Fintype.card_pos (α := A.C t)
  have hC : Tendsto (fun t : Temp => Real.log (A.C.card t) / t) uTemp (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
      (fun t => div_nonneg (Real.log_nonneg (pos t)) (by positivity)) ?_
    intro t
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (pos t))
    norm_cast
    refine (A.split.card_le t).trans' ?_
    rw [Shape.card_mul]
    exact Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Λ))
  change Tendsto (fun t : Temp => (Real.log (A.C.card t) + Real.log (R.card t)) / t) _ _
  simp_rw [add_div]
  simpa using hC.add hR

/-- Realize as a table with side of length `U J^4`, charging also for row scores.
Definitions: data = device, z plus spread tax, same block G, column scores
`U J^3 • p`. -/
def table
    (hU : 0 < U) (hJ : 0 < J)
    {side : Base} (hs : ‖side‖ = U * J^4)
    (hR : Tendsto (fun t : Temp => Real.log (R.card t) / t) uTemp (𝓝 0))
    (hb : ∃ B, ∀ᶠ t in (uTemp : Filter Temp), ∀ r, |m t r| ≤ B)
    {Δ : ℝ} (hm : ∀ᶠ t in (uTemp : Filter Temp), ∀ r r', m t r - m t r' ≤ Δ) :
    Table F Λ where
  side := side
  pos := by rw [hs]; positivity
  data := A.device m
  bounded := hb
  small := A.small _ hR
  charge := A.z + Δ / J^2
  certified ε he := by
    obtain ⟨K,h⟩ := A.gauge _ he
    refine ⟨K,?_⟩
    filter_upwards [h,hm] with t ht hm
    rw [hs,add_right_comm]
    exact Gauge.test (A.device m t) (by positivity) (by positivity) ht hm

end CapBlock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
