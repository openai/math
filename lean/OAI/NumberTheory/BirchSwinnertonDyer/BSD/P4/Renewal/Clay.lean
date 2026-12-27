module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Quenched
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Based
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LES
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.NoEscape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
# The economics of quenched families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}

/-- Signed series, with the **even-minus-odd** sign. -/
def Alt (f : ℤ → ℝ) (x : ℝ) : Prop :=
  ∃ a b, HasSum (fun n : Idx 0 => f n) a ∧ HasSum (fun n : Idx 1 => f n) b ∧ a - b = x

namespace Alt

variable {f g : ℤ → ℝ}

lemma unique (h : Alt f x) (k : Alt f y) : x = y := by
  obtain ⟨_,_,e,o,rfl⟩ := h
  obtain ⟨_,_,e',o',rfl⟩ := k
  rw [e.unique e', o.unique o']

lemma congr (h : Alt f x) (eq : ∀ n, f n = g n) : Alt g x :=
  (funext eq) ▸ h

lemma summable (h : Alt f x) (i : ZMod 2) : Summable (fun n : Idx i => f n) := by
  obtain ⟨_,_,e,o,_⟩ := h
  rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
  · exact e.summable
  · exact o.summable

lemma zero : Alt (fun _ => 0) 0 :=
  ⟨_, _, hasSum_zero, hasSum_zero, sub_self _⟩

lemma add (h : Alt f x) (k : Alt g y) : Alt (fun n => f n + g n) (x+y) := by
  obtain ⟨_,_,e,o,rfl⟩ := h
  obtain ⟨_,_,e',o',rfl⟩ := k
  exact ⟨_, _, e.add e', o.add o', by abel⟩

lemma neg (h : Alt f x) : Alt (fun n => -f n) (-x) := by
  obtain ⟨_,_,e,o,rfl⟩ := h
  exact ⟨_, _, e.neg, o.neg, by abel⟩

private def jump (i j : ZMod 2) (h : i+1 = j) : Idx i ≃ Idx j where
  toFun n := ⟨n+1, by simp [n.property, h]⟩
  invFun n := ⟨n-1, by simp [n.property, ←h]⟩
  left_inv n := Subtype.ext (add_sub_cancel_right ..)
  right_inv n := Subtype.ext (sub_add_cancel ..)

lemma prev (h : Alt f x) : Alt (fun n => f (n-1)) (-x) := by
  obtain ⟨_,_,e,o,rfl⟩ := h
  exact ⟨_, _, (jump 1 0 rfl).symm.hasSum_iff.mpr o,
    (jump 0 1 rfl).symm.hasSum_iff.mpr e, by abel⟩

lemma next (h : Alt f x) : Alt (fun n => f (n+1)) (-x) := by
  obtain ⟨_,_,e,o,rfl⟩ := h
  exact ⟨_, _, (jump 0 1 rfl).hasSum_iff.mpr o,
    (jump 1 0 rfl).hasSum_iff.mpr e, by abel⟩

end Alt

variable {A B C : ℤ → P.RAb}

/-- Killed by powers of p degreewise, of finite length even on summing, with
price the **odd-minus-even** signed sum of lengths (ν sign). -/
structure Clay (p : ℕ) (A : ℤ → P.RAb) (x : ℝ) : Prop where
  kill (n) : Quenched p (A n)
  fin (n) : (A n).entropy ≠ ⊤
  alt : Alt (fun n => (A n).entropy.toReal) (-x)

lemma power_quenched {X Y : P.RAb} {f : X ⟶ Y} (h : PowerIso p f) :
    Quenched p X ↔ Quenched p Y := by
  obtain ⟨b,g,s,t⟩ := h
  constructor
  · rintro ⟨a,w⟩
    have u : p^a • f = 0 := by simpa using congrArg (· ≫ f) w
    exact ⟨a+b, by rw [pow_add, mul_smul, ← t, ← Preadditive.comp_nsmul, u, comp_zero]⟩
  · rintro ⟨a,w⟩
    have u : p^a • g = 0 := by simpa using congrArg (· ≫ g) w
    exact ⟨a+b, by rw [pow_add, mul_smul, ← s, ← Preadditive.comp_nsmul, u, comp_zero]⟩

/-- The extension lemma for power-bounded objects. -/
lemma quenched_ses {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSES f g) (a : Quenched p X) (c : Quenched p Z) :
    Quenched p Y := by
  have := h.mono
  exact (power_quenched (PowerIso.mono h.toExactPair c)).mp a

namespace Clay

lemma unique (a : Clay p A x) (b : Clay p A y) : x = y :=
  neg_injective (a.alt.unique b.alt)

lemma prev (a : Clay p A x) : Clay p (fun n => A (n-1)) (-x) :=
  ⟨fun _ => a.kill _, fun _ => a.fin _, a.alt.prev⟩

lemma next (a : Clay p A x) : Clay p (fun n => A (n+1)) (-x) :=
  ⟨fun _ => a.kill _, fun _ => a.fin _, a.alt.next⟩

lemma iso (a : Clay p A x) (e : ∀ n, A n ≅ B n) : Clay p B x where
  kill n := (a.kill n).of_epi (e n).hom
  fin n := RAb.entropy_iso (e n) ▸ (a.fin n)
  alt := a.alt.congr (fun n => congrArg _ (RAb.entropy_iso (e n)))

private lemma sub (a : Clay p A x) (kill : ∀ n, Quenched p (B n))
    (le : ∀ n, (B n).entropy ≤ (A n).entropy) :
    ∃ y, Clay p B y := by
  have s i : Summable (fun n : Idx i => (B n).entropy.toReal) :=
    .of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_mono (a.fin _) (le _)) (a.alt.summable i)
  exact ⟨_, kill, fun _ => ne_top_of_le_ne_top (a.fin _) (le _),
    _, _, (s 0).hasSum, (s 1).hasSum, (neg_neg _).symm⟩

lemma of_epi (a : Clay p A x) (f : ∀ n, A n ⟶ B n) [∀ n, Epi (f n)] :
    ∃ y, Clay p B y :=
  a.sub (fun n => (a.kill n).of_epi (f n)) (fun n => elen_le_of_epi (f n))

lemma of_mono (a : Clay p A x) (f : ∀ n, B n ⟶ A n) [∀ n, Mono (f n)] :
    ∃ y, Clay p B y :=
  a.sub (fun n => (a.kill n).of_mono (f n)) (fun n => elen_le_of_mono (f n))

lemma ses (a : Clay p A x) (c : Clay p C y)
    {f : ∀ n, A n ⟶ B n} {g : ∀ n, B n ⟶ C n} (e : ∀ n, IsSES (f n) (g n)) :
    Clay p B (x+y) where
  kill n := quenched_ses (e n) (a.kill n) (c.kill n)
  fin n := by
    rw [RAb.entropy_exact (e n).shortExact]
    exact ENNReal.add_ne_top.mpr ⟨a.fin n, c.fin n⟩
  alt := by
    rw [neg_add]
    exact (a.alt.add c.alt).congr fun n => by
      rw [RAb.entropy_exact (e n).shortExact, ENNReal.toReal_add (a.fin n) (c.fin n)]

variable [P.Saturated]

lemma of_tot (kill : ∀ n, Quenched p (A n)) (fin : ∀ i, (tot A i).entropy ≠ ⊤) :
    Clay p A ((tot A 1).entropy.toReal - (tot A 0).entropy.toReal) := by
  simp only [entropy_tot] at fin ⊢
  have f n : (A n).entropy ≠ ⊤ :=
    ne_top_of_le_ne_top (fin n) (ENNReal.le_tsum (f := fun i : Idx n => (A i).entropy) ⟨n,rfl⟩)
  rw [ENNReal.tsum_toReal_eq (fun _ => f _), ENNReal.tsum_toReal_eq (fun _ => f _)]
  exact ⟨kill, f, _, _, (ENNReal.summable_toReal (fin _)).hasSum,
    (ENNReal.summable_toReal (fin _)).hasSum, (neg_sub ..).symm⟩

lemma finite_tot (a : Clay p A x) (i) : (tot A i).entropy ≠ ⊤ := by
  rw [entropy_tot]
  have s : Summable (fun n : Idx i => ((A n).entropy.toNNReal : ℝ)) := a.alt.summable i
  simpa only [ENNReal.coe_toNNReal (a.fin _)] using
    (ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr s)

lemma price (a : Clay p A x) :
    (tot A 1).entropy.toReal - (tot A 0).entropy.toReal = x :=
  (of_tot a.kill a.finite_tot).unique a

end Clay
namespace Clay

private lemma ses_image {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ExactPair f g) : IsSES (image.ι f) (factorThruImage g) := by
  refine ⟨?_, inferInstance, inferInstance⟩
  rwa [← exactPair_epi_comp_iff (factorThruImage f), image.fac,
    ← exactPair_comp_mono_iff (image.ι g), image.fac]

lemma exact (a : Clay p A x) (c : Clay p C y)
    {f : ∀ n, A n ⟶ B n} {g : ∀ n, B n ⟶ C n} (e : ∀ n, ExactPair (f n) (g n)) :
    ∃ z, Clay p B z := by
  obtain ⟨_, l⟩ := a.of_epi (fun n => factorThruImage (f n))
  obtain ⟨_, r⟩ := c.of_mono (fun n => image.ι (g n))
  exact ⟨_, l.ses r fun n => ses_image (e n)⟩

lemma les_add {z : ℝ} (a : Clay p A x) (c : Clay p C y) (b : Clay p B z)
    {f : ∀ n, A n ⟶ B n} {g : ∀ n, B n ⟶ C n} (e : LES f g) :
    x+y = z := by
  obtain ⟨l,h⟩ := a.of_epi (fun n => factorThruImage (f n))
  obtain ⟨m,k⟩ := b.of_epi (fun n => factorThruImage (g n))
  obtain ⟨r,u⟩ := c.of_epi (fun n => factorThruImage (e.δ n))
  have eq := a.next.unique (u.ses h.next (fun n => ses_image (e.exact₁ n)))
  rw [c.unique (k.ses u fun n => ses_image (e.exact₃ n)),
      b.unique (h.ses k fun n => ses_image (e.exact₂ n))]
  linarith

/-- Change backwards or forwards by a quenched finite cone. -/
lemma les_iff (c : Clay p C y)
    {f : ∀ n, A n ⟶ B n} {g : ∀ n, B n ⟶ C n} (e : LES f g) :
    Clay p A x ↔ Clay p B (x+y) := by
  constructor
  · intro a
    obtain ⟨z,b⟩ := a.exact c e.exact₂
    rwa [a.les_add c b e]
  · intro b
    obtain ⟨z,a⟩ := c.prev.exact b (fun n => e.exact₁' _ _ (sub_add_cancel n 1))
    rwa [← add_right_cancel (a.les_add c b e)]

open HomologicalComplex

/-- Price cohomology on terms. -/
lemma coho {X : CochainComplex P.RAb ℤ} (h : Clay p X.X x) :
    Clay p (X.homology ·) x := by
  obtain ⟨a,Z⟩ := h.of_mono (fun n => X.iCycles n)
  obtain ⟨b,H⟩ := Z.of_epi (fun n => X.homologyπ n)
  obtain ⟨c,I⟩ := h.of_epi (fun n => factorThruImage (X.toCycles n (n+1)))
  have t : x = a+c :=
    h.unique (Z.ses I (fun n => show IsSES (X.iCycles n) (factorThruImage _) from by
      refine ⟨?_,inferInstance,inferInstance⟩
      rw [← exactPair_comp_mono_iff (image.ι _), image.fac,
        ← exactPair_comp_mono_iff (X.iCycles (n+1)), toCycles_i]
      exact .of_isKernel _ (X.cyclesIsKernel _ _ (by simp))))
  have s : -a = c + -b :=
    Z.next.unique (I.ses H.next (fun n => show IsSES (image.ι _) (X.homologyπ (n+1)) from by
      refine ⟨?_,inferInstance,inferInstance⟩
      rw [← exactPair_epi_comp_iff (factorThruImage _), image.fac]
      exact .of_isCokernel _ (X.homologyIsCokernel _ _ (by simp))))
  rwa [show x=b by linarith]

end Clay

lemma Clay.zero {A : ℤ → P.RAb} (z : ∀ n, IsZero (A n)) : Clay p A 0 where
  kill n := .zero (z n)
  fin n := by rw [RAb.entropy_eq_zero.mpr (z n)]; simp
  alt := by
    rw [neg_zero]
    exact Alt.zero.congr (fun n => by rw [RAb.entropy_eq_zero.mpr (z n)]; simp)

variable {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i}

lemma Clay.power (h : Clay p C x) (e : LES f g) (n) : PowerIso p (f n) :=
  .exact (e.exact₁' _ _ (sub_add_cancel n 1)) (e.exact₂ n) (h.kill _) (h.kill _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal
