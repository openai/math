module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Alias
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chimes

/-!
# Pixel: resolving cuffed positions

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma gentle_letter {l : LieQuotient K} {F : Profile K} (h : GentleAt l F) :
    Letter l F := by
  obtain ⟨_,H,L,h⟩ := h
  let C := max 1 (H * exp L)
  have one : 1 ≤ C := le_max_left ..
  have high : H * exp L ≤ C := le_max_right ..
  have ch : H ≤ C := le_trans (le_mul_of_one_le_right h.height_nonneg
    (one_le_exp (zero_le_one.trans h.one_le_lip))) high
  have e {x : ℝ} (p : 0 ≤ x) : C ≤ C * exp (C * x) :=
    le_mul_of_one_le_right (zero_le_one.trans one)
      (one_le_exp (mul_nonneg (zero_le_one.trans one) p))
  refine ⟨C,one,h.continuous,fun x => ?_,?_⟩
  · rw [abs_of_nonneg (F.nonneg _)]
    exact (h.height x).trans (ch.trans (e (abs_nonneg _)))
  intro x y X hh
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (high.trans (e (by positivity))) (by positivity))
  rw [abs_sub_comm (F _), abs_sub_comm x.1.toAdd]
  rcases hh with s|s
  · simpa [sub_eq_add_neg, add_comm] using h.lip x (x⁻¹*y) X s
  · simpa [sub_eq_add_neg] using h.lip' x (y*x⁻¹) X s

def Sync (l : LieQuotient K) (c : ℝ) (x y : TimeGroup K) : Prop :=
  ∀ f, Letter l f → cuffed c f x = cuffed c f y

variable {l : LieQuotient K} {q : Nat.Primes} {c d : ℝ} {x y a b : TimeGroup K}

lemma Sync.equal (h : Sync l c x a) :
    cuff (x.1.toAdd - c) = cuff (a.1.toAdd - c) := by
  simpa [cuffed] using h _ (Letter.const l 1)

lemma Sync.map [HaveEdgeGeometry] (h : Sync l c x a)
    (p : 0 < cuff (x.1.toAdd - c)) :
    TimeGroup.map l.proj x = TimeGroup.map l.proj a := by
  by_contra ne
  obtain ⟨F,f,_,hit,miss⟩ :=
    (HaveEdgeGeometry.geom K).urysohnAt l isCompact_singleton
      isClosed_singleton.isOpen_compl (singleton_subset_iff.mpr (show
        TimeGroup.map l.proj x ∈ ({TimeGroup.map l.proj a} : Set _)ᶜ from ne))
  have z : 0 < cuffed c F a := by
    rw [← h _ (gentle_letter f), cuffed, hit x rfl, mul_one]; exact p
  exact miss a (pos_of_mul_pos_right z (cuff_nonneg _)) rfl

lemma Alias.right_hit (o : Alias (pier q) a b) {w : ℕ}
    (t : y.1.toAdd - x.1.toAdd = w * logPrime q)
    (i : TimeGroup.map l.proj x = TimeGroup.map l.proj a)
    (j : TimeGroup.map l.proj y = TimeGroup.map l.proj b) :
    Wind.Hit l q w (x⁻¹ * y) := by
  obtain ⟨z,r,h⟩ := alias_iff.mp o
  refine ⟨?_, z,r,_,h,by rw [map_mul, map_mul, map_inv,map_inv,i,j]⟩
  change exp _ = _
  rw [show (x⁻¹ * y).1.toAdd = y.1.toAdd - x.1.toAdd by simp; ring,
    t,exp_nat_mul,logPrime,exp_log]
  exact_mod_cast q.prop.pos

lemma Alias.symm (o : Alias (pier q) a b) : Alias (pier q) b a := by
  obtain ⟨z,r,h⟩ := o; exact ⟨z,r,h.symm⟩

lemma Alias.left_hit (o : Alias (pier q) a b) {w : ℕ}
    (t : y.1.toAdd - x.1.toAdd = w * logPrime q)
    (i : TimeGroup.map l.proj x = TimeGroup.map l.proj a)
    (j : TimeGroup.map l.proj y = TimeGroup.map l.proj b) :
    Wind.Hit l q w (y / x) := by
  rw [div_eq_mul_inv, ← inv_inv y]
  apply o.inv.symm.right_hit
  · simp; linarith
  · rw [map_inv,map_inv,j]
  · rw [map_inv,map_inv,i]

lemma resolve [HaveEdgeGeometry] (tall : 4 < logPrime q)
    (i : Sync l c x a) (j : Sync l d y b) (pa : InPort q c a) (pb : InPort q d b)
    (align : ∃ w : ℤ, d = c + w * logPrime q) (o : Alias (pier q) a b) :
    cuff (x.1.toAdd - c) = cuff (y.1.toAdd - d) ∧
    ∀ w : ℕ, 0 < cuff (x.1.toAdd - c) → d = c + w * logPrime q →
      Wind.Hit l q w (y / x) ∧ Wind.Hit l q w (x⁻¹ * y) := by
  have phase := o.phase tall pa pb align
  have e : cuff (x.1.toAdd - c) = cuff (y.1.toAdd - d) := by
    rw [i.equal,j.equal]
    rcases phase with h|⟨h,g⟩
    · rw [h]
    · rw [h,g]
  refine ⟨e, fun w p h => ?_⟩
  have ma := i.map p
  have mb := j.map (p.trans_eq e)
  have t : y.1.toAdd - x.1.toAdd = w * logPrime q := by
    rw [show x.1 = a.1 from (congrArg Prod.fst ma :),
      show y.1 = b.1 from (congrArg Prod.fst mb :)]
    rcases phase with s|⟨s,_⟩
    · linarith
    · exact (p.ne' (i.equal.trans s)).elim
  exact ⟨o.left_hit t ma mb, o.right_hit t ma mb⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
