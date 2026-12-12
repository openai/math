module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.RankOne

/-!
# Blip thermal test
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice
variable [M : World] [Arith M] {I : Type} [DecidableEq I] [Fintype I]
variable {i j : I} {k : ★ℝ} {w d : I → ℤ}

structure DigitBand (k : ★ℝ) (i j : I) (d w : I → ℤ) (P : GL I (★ℂ)) (z : ★ℂ)
    (v : Matrix I Unit (★ℤ)) : Prop where
  price : MaxEntry (Subpower k) (v.map zReal)
  gaugeLogBounds (l) : 0 < w l → v l () = 0
  grade : d j = 0
  weight : w j = 0
  eye (l) : P⁻¹.val j l = if l = j then 1 else 0
  lead : v j () = 1
  waves (l) : d l < 0 → (P⁻¹.val * sea v) l () = 0
  slot : (P⁻¹.val * sea v) i () = z

variable {P : GL I (★ℂ)} {z : ★ℂ} {v : Matrix I Unit (★ℤ)}

lemma DigitBand.trailing (r : DigitBand k i j d w P z v) : (P⁻¹.val * sea v) j () = 1 := by
  simp only [Matrix.mul_apply,r.eye,ite_mul,one_mul,zero_mul]
  simp [sea,r.lead]

lemma DigitBand.gauge [Giant k] (r : DigitBand k i j d w P z v) :
    Inherit (Subpower k) 1 (weightGauge k w) (v.map zReal) := by
  refine ⟨(MumfordTate.gaugeLogBounds Giant.huge w).gaze r.price ?_, Grid.eye _ j, ?_, ?_⟩
  · rintro l ⟨⟩ n; by_contra! e; exact n (by rw [map_apply,r.gaugeLogBounds _ e, _root_.map_zero])
  · ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply,eye_apply,r.lead]
  unfold ComparisonGauge
  rw [inv_one, Units.val_one, Matrix.one_mul,weightGauge, weightDiag_val]
  rintro ⟨⟩ l
  rw [mul_diagonal, eye_apply]
  split
  · subst l
    simp only [Pi.neg_apply,r.weight,neg_zero]
    simpa using Holds.one
  rw [zero_mul]; exact .zero

lemma DigitBand.split [Giant k] (r : DigitBand k i j d w P z v) :
    SplitMono (Poly k) (ModuleFlag.jump 0) (push P.val (FlagInterpolation.std d)) (sea v) := by
  refine slot_split j r.grade r.waves (by rw [r.trailing]; exact one_ne_zero)
    (by rw [r.trailing,inv_one];exact .one) ?_
  rintro ⟨⟩ l
  simp only [Matrix.mul_apply,eye_apply,ite_mul,one_mul,zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte,r.eye]
  split
  · exact .one
  · exact .zero

def bell (B : ℕ) (a b : Bool) : Case Unit := ⟨.jump (tolling B a b),.jump 0,1⟩

variable {B : ℕ} {a b : Bool}

lemma bell_cost [Giant k] : (bell B a b).Costs k (B+1) := by
  have h : (Case.marker Unit).Costs k (B+1) := Case.costs_marker
  refine ⟨?_,h.dormant,h.gauge⟩
  change Fits _ (ModuleFlag.jump _)
  have : -(↑(B+1 : ℕ) : ℤ) ≤ tolling B a b ∧ ¬ (↑(B+1 : ℕ) : ℤ)+1 ≤ tolling B a b := by
    unfold tolling; split <;> omega
  exact ⟨(ModuleFlag.jump_good _).1, ite_eq_left this.1, ite_eq_right this.2⟩

def saucer (k : ★ℝ) (ne : i ≠ j) (d w : I → ℤ) (P : GL I (★ℂ)) (B : ℕ) (y : ★ℂ) :
    Case I := ⟨push P.val (flagDifference ne B y),push P.val (FlagInterpolation.std d), weightGauge k w⟩

variable [BandRules M] {β : ★ℝ} {n : ℕ} {N : ℕ → ℕ} {T : ValuedLattice (sLog k)} {J : Band}

lemma test_pull [FrameIx I] (ne : i ≠ j)
    (r : DigitBand k i j d w P (polarity z b) v) (m : Measure k β n N T)
    (hd : InScale B d)
    (cost : Both (Cost k B) (weightGauge k w))
    (wide : Wide k (N (B+1)) J)
    {y} (near : Holds (Surf k) (y - polarity z a))
    (nz : z ≠ 0)
    (g : Both (Poly (swell k β)) P)
    (cz : Holds (Poly (swell k β)) z)
    (iz : Holds (Poly (swell k β)) (2*z)⁻¹) :
    ValuedLattice.pull (J.zMap v) (m.run J (saucer k ne d w P B y)) =
      m.run J (bell B a b) := by
  have := m.giant
  have := m.swell_giant
  have : Giant (sExp k) := ⟨m.huge.exp⟩
  have c t : (saucer k ne d w P B t).Costs k (B+1) :=
    ⟨(flagDifference_fits _ _).push (Units.isUnit _), (hd.fits.push (Units.isUnit _)).mono (by omega),
      cost.relax (.cost (by push_cast;linarith))⟩
  rw [m.stable wide.valid (c y).good (c (polarity z a)).good ?_]
  · exact m.into wide bell_cost (c _)
      ⟨r.price, blip_split ne g nz cz iz a b r.slot r.trailing, r.split,r.gauge⟩
  refine ⟨?_,⟨1,by norm_num,.refl _⟩,.refl _⟩
  have h : Holds (Poly (swell k β)) (polarity z a) := by cases a; exact cz; exact cz.neg
  exact (blip_blur ne (g.relax m.gap_end.poly) (h.relax m.gap_end.poly) near
    ((mist_cost m.huge.exp 0).trans BoundLE.poly)).relax (mist_cost m.huge.exp _)

lemma bell_gt (m : BandSelector k β n N T) (wide : Wide k (N (B+1)) J)
    (h : a ≠ b) :
    size (m.run J (bell B a b)) < size (m.run J (bell B a a)) := by
  have := m.giant
  have e : 0 < m.η := by
    apply lt_of_lt_of_le _ m.η_lo
    rw [sub_pos,trim_of_limited m.limited, ← map_one realEmbed]
    exact realEmbed.monotone'.strictMono_of_injective realEmbed.toRingHom.injective m.upper
  rw [m.size wide bell_cost,m.size wide bell_cost]
  simp [Case.score,bell,tolling,h,Case.ht_jump]
  linarith

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
