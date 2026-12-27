module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Moves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Nib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ProbeImpl

/-!
# Witt probes, persistence, and transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open scoped RealInnerProductSpace
open NumberField Font Twist

variable {p : Nat.Primes} {D : Type}
variable {A B C : BandAlg (CPlus p)} {l : Listener D A} {l' : Listener D B}
  {l'' : Listener D C} {d e q : Plane}

section
variable (x : D → Ink p) (P : Page) (U : Cell) (i : ℕ) (b : ℝ)

lemma DigitProbe.nonempty : Nonempty (DigitProbe x P U i b) := by
  exact DigitProbe.nonempty_impl ..

def digitProbe : DigitProbe x P U i b := Classical.choice (DigitProbe.nonempty ..)

lemma ClosedTest.digit : ClosedTest (fun {A : BandAlg (CPlus p)} (l : Listener D A) =>
    Deep b ((A.fontProj P U (l.font x)).digit i)) :=
  let z := digitProbe x P U i b
  (hear z.word (z.w*b)).congr (fun _ => z.deep le_rfl)

lemma ClosedTest.depth : ClosedTest (fun {A : BandAlg (CPlus p)} (l : Listener D A) =>
    Depth i b (A.fontProj P U (l.font x))) :=
  all (fun _ => all (fun _ => digit ..))

end

variable {P : Page} {U : Cell} {m : ℕ} {a b t : ℝ}

namespace Listener

variable {x : D → Ink p}

lemma Refines.depth (h : l'.Refines l) (hx : Depth m b (A.fontProj P U (l.font x))) :
    Depth m b (B.fontProj P U (l'.font x)) := h.test (ClosedTest.depth ..) hx

lemma Refines.gDepth (h : l'.Refines l) (hx : A.GDepth P q m b (l.font x)) :
    B.GDepth P q m b (l'.font x) := by
  intro _ lt
  obtain ⟨U,m,g⟩ := hx _ lt
  exact ⟨U,m,h.depth g⟩

lemma Moves.depth (h : Moves d l l') (bound : ∀ q ∈ U, ⟪d,q⟫ ≤ t)
    (hx : Depth m b (A.fontProj P U (l.font x))) :
    Depth m (b-t) (B.fontProj P U (l'.font x)) := by
  intro i hi
  let z := digitProbe x P U i (max b (b-t))
  apply (z.deep (le_max_right ..)).mp
  exact z.move h bound ((z.deep (le_max_left ..)).mpr (hx i hi))

lemma Moves.gDepth (h : Moves d l l') (hx : A.GDepth P q m b (l.font x)) :
    B.GDepth P q m (b - ⟪d,q⟫) (l'.font x) :=
  germ_step (F := fun c V => Depth m c (A.fontProj P V (l.font x)))
    (fun _ _ _ => Depth.refine_cell) (fun _ _ _ => h.depth) hx

end Listener

variable {K : Type} [Field K] [NumberField K] {σ : K →+* CPlus p} {j : ℤ}


namespace Ink.Nib

variable {ι : Type*} {k : ℕ} {c : Twist (Ink p) K} {x : Twist (Font p A) K}

lemma cell (h : Ink.Nib j σ m b k c) (M : Module.Basis ι ℤ (𝓞 K)) :
    Tint j σ m b (A.twistProj P U x) ↔
    ∀ i, Depth k b (A.fontProj P U (coeff M i (base _ c * x))) := by
  rw [h.coeff_tint M, ← A.twistProj_base_mul]
  simp only [BandAlg.coeff_twistProj]

lemma germ (h : Ink.Nib j σ m b k c) (M : Module.Basis ι ℤ (𝓞 K)) :
    A.GTint P q j σ m b x ↔
    ∀ i, A.GDepth P q k b (coeff M i (base _ c * x)) := by
  constructor
  · intro hx i a lt
    obtain ⟨V,m,g⟩ := hx a lt
    exact ⟨V,m, ((h.mono lt.le).cell M).mp g i⟩
  · intro hx a lt
    apply cells_exists
    let := Module.Finite.finite_basis M
    simp only [(h.mono lt.le).cell M, Filter.eventually_all]
    exact fun i => (hx i).cells lt

lemma twist (h : Ink.Nib j σ m b k c) (M : Module.Basis ι ℤ (𝓞 K))
    (x : D → Twist (Ink p) K) :
    Tint j σ m b (A.twistProj P U (l.twist x)) ↔
    ∀ i, Depth k b (A.fontProj P U (l.font (fun d => coeff M i (c * x d)))) := by
  rw [h.cell M, ← Listener.twist_mul_const]
  simp only [Listener.coeff_twist]


lemma germ_twist (h : Ink.Nib j σ m b k c) (M : Module.Basis ι ℤ (𝓞 K))
    (x : D → Twist (Ink p) K) :
    A.GTint P q j σ m b (l.twist x) ↔
    ∀ i, A.GDepth P q k b (l.font (fun d => coeff M i (c * x d))) := by
  rw [h.germ M, ← Listener.twist_mul_const]
  simp only [Listener.coeff_twist]

end Ink.Nib

section
variable (x : D → Twist (Ink p) K) (P : Page) (U : Cell) (j : ℤ)
  (σ : K →+* CPlus p) (m : ℕ) (b : ℝ)

lemma ClosedTest.tint : ClosedTest (fun {A : BandAlg (CPlus p)} (l : Listener D A) =>
    Tint j σ m b (A.twistProj P U (l.twist x))) := by
  obtain ⟨k,c,h⟩ := Ink.exists_some_nib j σ m b
  exact of_iff (all (fun i => depth (fun d => coeff (RingOfIntegers.basis K) i (c*x d)) P U k b))
    (fun _ => h.twist _ _)

lemma ClosedTest.tag : ClosedTest (fun {A : BandAlg (CPlus p)} (l : Listener D A) =>
    Tag j σ m (A.twistProj P U (l.twist x))) := by
  simp only [tag_iff_tint]; exact all (fun _ => tint ..)

end

namespace Listener

variable {x : D → Twist (Ink p) K}

lemma Refines.tint (h : l'.Refines l) (hx : Tint j σ m b (A.twistProj P U (l.twist x))) :
    Tint j σ m b (B.twistProj P U (l'.twist x)) := h.test (ClosedTest.tint ..) hx

lemma Refines.tag (h : l'.Refines l) (hx : Tag j σ m (A.twistProj P U (l.twist x))) :
    Tag j σ m (B.twistProj P U (l'.twist x)) := h.test (ClosedTest.tag ..) hx

lemma Refines.gTint (h : l'.Refines l) (hx : A.GTint P q j σ m b (l.twist x)) :
    B.GTint P q j σ m b (l'.twist x) := by
  intro _ lt
  obtain ⟨U,m,g⟩ := hx _ lt
  exact ⟨U,m,h.tint g⟩

lemma Moves.tint (h : Moves d l l') (bound : ∀ q ∈ U, ⟪d,q⟫ ≤ t)
    (hx : Tint j σ m b (A.twistProj P U (l.twist x))) :
    Tint j σ m (b-t) (B.twistProj P U (l'.twist x)) := by
  obtain ⟨k,c,g⟩ := Ink.exists_some_nib j σ m (max b (b-t))
  rw [(g.mono (le_max_left ..)).twist (RingOfIntegers.basis K)] at hx
  rw [(g.mono (le_max_right ..)).twist (RingOfIntegers.basis K)]
  exact fun i => h.depth bound (hx i)


lemma Moves.gTint (h : Moves d l l') (hx : A.GTint P q j σ m b (l.twist x)) :
    B.GTint P q j σ m (b - ⟪d,q⟫) (l'.twist x) :=
  germ_step (F := fun c V => Tint j σ m c (A.twistProj P V (l.twist x)))
    (fun _ _ _ => Tint.refine_cell) (fun _ _ _ => h.tint) hx

lemma Moves.tag (h : Moves d l l') (bound : ∀ q ∈ U, ⟪d,q⟫ ≤ t)
    (hx : Tag j σ m (A.twistProj P U (l.twist x))) :
    Tag j σ m (B.twistProj P U (l'.twist x)) := by
  rw [tag_iff_tint]
  intro a
  rw [← add_sub_cancel_right a t]
  exact h.tint bound hx.tint

lemma Moves.tag_collar (h : Moves d l l') (side : Moves e l'' l')
    (bound : ∀ q ∈ U, ⟪d+e,q⟫ ≤ b)
    (hx : Tag j σ m (A.twistProj P U (l.twist x))) :
    Tag j σ m (B.twistProj P U (l'.twist x)) := by
  rw [tag_iff_tint]
  intro a
  rw [← B.twistPrism_proj]
  refine collar_step _ _ (Tint j σ m a) (0-a) (fun _ _ => Tint.add) bound ?_ ?_
  · intro V le t' ht
    exact (h.tag ht (hx.refine_cell le)).tint
  · intro V le ht
    rw [← sub_sub_cancel 0 a, B.twistPrism_proj]
    exact side.tint ht .zero_bound

end Listener


namespace BandAlg

variable {y : Twist (Font p A) K}

lemma GTint.shift (ha : 0 ≤ a) :
    A.GTint P q j σ m (a+b) (Ink.shade p a • y) ↔ A.GTint P q j σ m b y := by
  constructor
  · intro h c lt
    obtain ⟨U,m,h⟩ := h (a+c) (by linarith)
    rw [map_smul, Tint.shift ha] at h
    exact ⟨U,m,h⟩
  · intro h c lt
    obtain ⟨U,m,h⟩ := h (c-a) (by linarith)
    rw [← Tint.shift ha, add_sub_cancel, ← map_smul] at h
    exact ⟨U,m,h⟩

lemma GTint.beta_mul :
    A.GTint P q j σ (m+1) b (base _ (Ink.beta j σ) * y) ↔ A.GTint P q j σ m b y := by
  simp [GTint, twistProj_base_mul, tint_beta_mul]

end BandAlg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
