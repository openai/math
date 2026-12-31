module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
import OAI.NumberTheory.Langlands.AllowLoop
import OAI.NumberTheory.Langlands.ED.Scalar.GenericTarget
import OAI.NumberTheory.Langlands.ED.RowLaws
import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.Bind
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.Pencil.PencilEstimate
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# Generic evaluation on the base itself

Unspectated version, for P2 `fc:fm:symbol`. No strictness required, so
can pivot with one ground-field scalar. Then apply the loop argument as usual.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections FundamentalCurve Division
open scoped Ac

variable {k : Type} [Field k]

private theorem square_param {C : Ac} [Abel C] [Measured C]
    (σ : k → (X : C) → Mor X X) [KAction σ]
    {ι : Type} (n : ι → ι) (X : ι → C)
    (a b : (i : ι) → Mor (X i) (X (n i)))
    (hm : ∀ i, (bip.lift (a i) (b i)).Monic)
    (hc : ∀ i, a i ≫ₐ b (n i) = b i ≫ₐ a (n i))
    (i : ι) (he : len C (X i) = len C (X (n i))) :
    Set.Countable {c | ¬ (a i + (σ c _ ≫ₐ b i)).IsIso} := by
  have hv (Y : C) (c d : k) (h : c ≠ d) : (σ c Y - σ d Y).Monic := by
    have h' := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map (KEnd.scalar σ Y)
    rw [map_sub] at h'
    have u := h'.map KEnd.hom
    rw [map_sub] at u
    exact (Mor.isUnit_iff _ |>.mp u).monic
  have nat : ∀ {Y Z} c (f : Mor Y Z), σ c Y ≫ₐ f = f ≫ₐ σ c Z := fun c f => KAction.nat c f
  let r j c := a j + (σ c _ ≫ₐ b j)
  have rc j c d : r j c ≫ₐ r (n j) d = r j d ≫ₐ r (n j) c := by
    dsimp only [r]
    have ty (v : k) :
        a j ≫ₐ σ v _ ≫ₐ b (n j) = (σ v _ ≫ₐ b j) ≫ₐ a (n j) := by
      rw [← Mor.seq_assoc, ← nat, Mor.seq_assoc, hc, Mor.seq_assoc]
    have tc (v w : k) :
        (σ v _ ≫ₐ b j) ≫ₐ σ w _ ≫ₐ b (n j) =
          (σ v _ ≫ₐ σ w _) ≫ₐ b j ≫ₐ b (n j) := by
      rw [Mor.seq_assoc, ← Mor.seq_assoc (b j), ← nat, Mor.seq_assoc, Mor.seq_assoc]
    simp only [Mor.add_seq, Mor.seq_add, ty, tc]
    rw [nat c (σ d _), add_add_add_comm]
  let w : ℕ → ι := Nat.rec i (fun _ => n)
  let s (j : ℕ) (u : Fin 2) : Mor (X (w j)) (X (w (j+1))) :=
    if u = 0 then a (w j) else b (w j)
  have hs (j) : JointMono (s j) := by
    intro x hx
    have ha : a (w j) x = 0 := hx 0
    have hb : b (w j) x = 0 := hx 1
    apply hm (w j)
    simp [ha, hb]
  have est := Pencil.estimate (len C) (E := X ∘ w) (fun j => r (w j))
    (fun j => rc (w j)) s hs (fun _ c => σ c _) (fun _ => hv _)
    (fun j c d => nat d (σ c _))
    (fun j c => by
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      change _ = (a _ ≫ₐ aid _) + (b _ ≫ₐ σ c _)
      rw [Mor.seq_aid, ← nat])
  have sum : Summable (fun c => (len C).sb (r i c).ker) :=
    summable_of_sum_le (fun _ => (len C).sb_nonneg _) est
  apply sum.countable_support.mono
  intro c h e
  apply h
  change (r i c).IsIso
  have monic : (r i c).Monic := by
    rw [Mor.monic_iff_ker, ← (len_faithful C).sb_eq_zero]; exact e
  apply monic.isIso
  apply (len_faithful C).epic_of_rk
  rw [(len C).rk_monic monic, he]

variable [Division] [Laws] [PencilExtension.{0}] [Algebra K0 k] [Uncountable k]
  {R : Arith} {s : Scalar R} {d : Type} [Fintype d] {A : Diagram d R.B}

private def ratClass (R : Arith) : Arith.ArrowClass R where
  allows := Arith.Bundle.Rat
  integral _ _ _ h := h.rat
  seq _ _ _ _ _ h k := h.seq k
  add _ _ _ _ h k := h.add k
  tensor _ _ _ _ _ _ h k := h.tensor k

open Laws

public theorem Horizontal.portrait (ha : s.Horizontal A) (hs : s.Valid)
    (t : k →+* R.k) (he : ∀ a : K0, R.kEnd (t (algebraMap K0 k a)) = s a) :
    ∃ (g : Gauge A (A 0)) (B : CommAlgCat.{0} k) (ρ : B →ₐ[k] R.End t (R.gen (A 0)))
      (p : Framed k d B),
      g.e 0 = IsoA.refl _ ∧
      g.Reads p (fun b => KEnd.hom (ρ b)) ∧
      (∀ W, Arith.Bundle.Rat (A W) (A 0) (g.e W).hom) ∧
      Function.Injective ρ ∧
      ∀ b, Arith.Bundle.Rat (A 0) (A 0) (KEnd.hom (ρ b)) := by
  let z := R.genericScalar t
  let pivot (W : Width d) (x) (c) :=
    R.gen.map (A.map (sqS W x)) + (z c _ ≫ₐ R.gen.map (A.map (sqT W x)))

  have co (W) (x) : Set.Countable {c | ¬ (pivot W x c).IsIso} := by
    apply square_param z (· + twice x) (fun W => R.gen (A W))
      (fun W => R.gen.map (A.map (sqS W x))) (fun W => R.gen.map (A.map (sqT W x)))
    · intro i
      exact (ha.pencil.sq_short hs.effective Upper.univ s.preserves_gen.exact
        (Set.mem_univ i) x).monic
    · intro i
      rw [← AF.map_seq, ← AF.map_seq, ← ha.pencil.comp trivial trivial trivial,
          ← ha.pencil.comp trivial trivial trivial]
      congr 2
      exact symbol_injective (by
        simp only [symbol_comp, symbol_sqS, symbol_sqT]; rw [mul_comm])
    · exact (ha.rank hs W).trans (ha.rank hs _).symm
  obtain ⟨c, h⟩ : ∃ c, ∀ W x, (pivot W x c).IsIso := by
    by_contra! e
    refine Set.not_countable_univ
      ((Set.countable_iUnion fun W => Set.countable_iUnion (co W)).mono ?_)
    intro c _
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq] using e c
  let p : Pivoting (A.post R.gen) :=
   { z := fun W => z c _
     step := fun W x => (h W x).iso
     natural := fun _ => KAction.nat ..
     pivot := fun _ _ => rfl
     map_comp := by
       intro W V U a b
       change R.gen.map (A.map _) = _
       rw [ha.pencil.comp trivial trivial trivial, AF.map_seq]; rfl }

  have hs' (a : K0) :
      R.genericScalar t (algebraMap K0 k a) _ =
      R.gen.map (A.map (a • Division.id 0)) := by
    rw [Arith.genericScalar, he, ha.pencil.scalar 0 trivial, s.preserves_gen.linear]; rfl
  have hz (W) : Arith.Bundle.Rat (A W) (A W) (z c _) := by
    dsimp [z]
    erw [← Arith.Bundle.map_scalar]
    exact (ratClass R).allows_map ..
  have hp (W x) : Arith.Bundle.Rat (A (W + twice x)) (A W) (p.step W x).inv := by
    have : Arith.Bundle.Rat (A W) (A (W + twice x)) (p.step W x).hom :=
      Arith.Bundle.Rat.add ((ratClass R).allows_map ..) ((hz W).seq ((ratClass R).allows_map ..))
    exact this.inv
  have hi : (ratClass R).Both (A 0) (A 0) (IsoA.refl _) := by
    exact ⟨Arith.Bundle.rat_aid _, Arith.Bundle.rat_aid _⟩
  obtain ⟨g, B, ρ, u, e, hg, hr, hinj, hb, _⟩ := p.allow_loop t
    (fun W => ha.pencil.id W trivial)
    (fun a b => ha.pencil.add trivial trivial a b) hs' hz hp hi
  exact ⟨g, B, ρ, u, e, hr, fun W => (hg W).1, hinj, hb⟩

end OAI.NumberTheory.Langlands.ED.Scalar
