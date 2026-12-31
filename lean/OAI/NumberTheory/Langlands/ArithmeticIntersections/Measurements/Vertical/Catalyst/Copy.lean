module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Outer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord
import OAI.NumberTheory.Langlands.CatalystWire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
# Raw sufficiency for copying an approximate bit

From a compact approximate bit with arbitrarily high vertical accuracy,
recover the *literal* record.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

noncomputable section

open Oscillator Literal Filter
open scoped NNRat

namespace Catalyst

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {w v : World D}
variable {X Y : Raw p Ls} {x : Book N} {e : Set L} {t b d W S : ℝ}


private theorem pascal {R : Type} [CommRing R] (x y : R) (m n : ℕ) :
    ∃ r s, x^m * r + y^n * s = (x+y)^(m+n) ∧
      ∀ C : Colors R, C.has x 1 → C.has y 1 → C.has r n ∧ C.has s m := by
  induction m generalizing n with
  | zero =>
    exact ⟨(x+y)^n,0,by simp,fun C hx hy => ⟨C.pow (C.add hx hy) _, C.zero _⟩⟩
  | succ m ih =>
    induction n with
    | zero =>
      exact ⟨0,(x+y)^(m+1),by simp,fun C hx hy => ⟨C.zero _, C.pow (C.add hx hy) _⟩⟩
    | succ n ih' =>
      obtain ⟨r,s,e,h⟩ := ih (n+1)
      obtain ⟨r',s',e',h'⟩ := ih'
      refine ⟨r + r'*y, s*x + s', ?_, fun C hx hy =>
        ⟨C.add (h C hx hy).1 (C.mul (h' C hx hy).1 hy),
         C.add (C.mul (h C hx hy).2 hx) (h' C hx hy).2⟩⟩
      linear_combination x * e + y * e'

private def noise (e : Set L) (Z : Signal p L) : Signal p L :=
  (bit eᶜ - bit e) * (Z - bit e)


section

open MvPolynomial
variable [Process] [Helpers] [GateAPI] [Nontrivial N]

private abbrev cell (e : Set L) (j : Bool) := if j then e else eᶜ

private theorem repair
    {c : LocalScene p N} {K : Kit c.s p N L} {P : Probe c.D.data L}
    {Z : Signal p L} {B : ℝ} (hB : 0 < B) (hg : K.Good)
    (he : ∀ j, Bank c P K t 0 (bit (cell e j)))
    (hn : Bank c P K t B (noise e Z)) :
    ∃ R : Waves c.s p L, Available c P K ⟨(0,t),0,R⟩ ∧
      ∀ j, Available c P K
        ⟨(0,t),B,letter e j - R * power c.frame 1 (if j then Z else 1-Z)⟩ := by
  let V (i : Option Bool) := i.elim (noise e Z) (fun j => bit (cell e j))
  have bank (i) : Bank c P K t 0 (V i) := by
    cases i
    · exact ⟨hn.1, hn.2.lower hB.le⟩
    · exact he _
  let X (j : Bool) : Poly p (Option Bool) := .X (some j)
  let y : Poly p (Option Bool) := .X none
  let x := X true + X false - y
  let k := c.frame.k
  choose r s eq cs using fun i => pascal x y (k i) (k i)
  have col (i) (C) (hx : ∀ j, Colors.has C (MvPolynomial.X j) 1) :=
    cs i C (C.sub (C.add (hx _) (hx _)) (hx _)) (hx _)
  have fit : Fits c 1 r :=
    Eventually.of_forall fun i C hx => ⟨k i, by simp [k], (col i C hx).1⟩
  refine ⟨ink r V, fit.available hg le_rfl bank (by simp), fun j => ?_⟩
  let W i := s i * X j - r i * X (!j)
  have fitw : Fits c 2 W := by
    refine Eventually.of_forall fun i C hx => ⟨k i + 1, ?_, C.sub
      (C.mul (col i C hx).2 (hx _)) (C.mul (col i C hx).1 (hx _))⟩
    have : (1 : ℝ) ≤ k i := by exact_mod_cast c.frame.k_pos i
    push_cast
    change _ ≤ 2 * (k i : ℝ)
    linarith
  have hw := fitw.available hg le_rfl bank (b := 0) (by simp)
  have ha := hw.mul (hn.2.step 1)
  rw [zero_add, NNRat.cast_one, one_mul] at ha
  suffices hh : letter e j - ink r V * power c.frame 1 (if j then Z else 1-Z) =
      ink W V * power c.frame 1 (noise e Z) by rwa [hh]
  funext l i
  let f := bind₁ (fun u => V u l)
  have fx (j) : f (X j) = bit (cell e j) l := by simp [f,X,V]
  have fy : f y = noise e Z l := by simp [f,y,V]

  have sx : f x = 1 - noise e Z l := by
    dsimp only [x]
    rw [map_sub, map_add, fx, fx, fy]
    by_cases h : l ∈ e <;> simp [cell,bit,h]
  have id := congrArg f (eq i)
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_add, sx, fy,
    sub_add_cancel, one_pow] at id
  change bit (cell e j) l - f (r i) * (if j then Z else 1-Z) l ^ c.frame.len 1 i =
    f (W i) * noise e Z l ^ c.frame.len 1 i
  rw [Frame.len_one]
  dsimp only [W]
  rw [map_sub, map_mul, map_mul, fx, fx]
  by_cases h : l ∈ cell e j
  · have h' : l ∉ cell e (!j) := by cases j <;> simpa [cell] using h
    have val : (if j then Z else 1-Z) l = 1 - noise e Z l := by
      cases j <;> simp [cell] at h <;> simp [noise,bit,h]
    rw [val]
    simp only [bit, ite_eq_left h, ite_eq_right h', mul_one, mul_zero, sub_zero]
    dsimp only [k] at id
    linear_combination -id
  · have h' : l ∈ cell e (!j) := by cases j <;> simpa [cell] using h
    have val : (if j then Z else 1-Z) l = noise e Z l := by
      cases j <;> simp [cell] at h <;> simp [noise,bit,h]
    rw [val]
    simp only [bit, ite_eq_right h, ite_eq_left h']
    ring

end

variable [Process] [Helpers] [GateAPI] [AddTheorem] [Nontrivial N]
variable [Assembly.CoreLaw D.rawData]

open Assembly.Data in
private theorem copy (he : w.Holds (0,t) e)
    (h : ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r →
      ∃ v, w.Cost v r ∧ v.Live t (Raw.bit κ e) ∧ ∃ Z : Raw p Ls,
        v.Compact Z ∧ v.Val t (Z - Raw.bit κ e) b ∧ v.Read x Z 0) :
    w.Holds x e := by
  intro r hr
  let ε := r/4
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B,hB,buy⟩ := wire_copy (p := p) (0,t) x hε
  obtain ⟨v,hv,bitlive,Z,hZ,hdiff,hread⟩ := h (B+1) (by linarith) ε hε
  suffices goal : v.Afford (D.record x e) ε from
    goal.reflect hv World.legal_record r (by dsimp [ε]; linarith)
  have ee := he.extend hv.le
  have be : v.Val t (Raw.bit κ e) 0 := ⟨bitlive,ee.read⟩
  have bc : v.Val t (Raw.bit κ eᶜ) 0 := by rw [Raw.bit_compl]; exact val_one.sub be
  have neg : v.Read x (1-Z) 0 := by
    rw [sub_eq_add_neg]; exact read_add compact_one hZ.neg World.read_one hread.neg
  let Y : Raw p Ls := fun n => noise (κ n ⁻¹' e) (Z n)
  have hy : v.Val t Y (B+1) := by
    simpa only [zero_add] using! (bc.sub be).mul hdiff
  have yn := World.Read.full hy.2 hy.1 B (by linarith)

  refine World.Afford.of_market ?_
  have hi : -(ε/2) < 0 := by linarith
  filter_upwards [v.market_good, (hread _ hi 1).market_step, (neg _ hi 1).market_step,
    bitlive.liveAt.market, (show v.Live _ _ from bc.1).liveAt.market,
    ee.has_full.market_full, ee.compl.has_full.market_full,
    (show v.Live _ _ from hy.1).liveAt.market, yn.market_full]
    with i gi av ac l l' s s' ly sy
  have banks (j : Bool) : Bank (D.c i.n) (D.bg i.n) i.k t 0 (bit (cell (κ i.n ⁻¹' e) j)) := by
    cases j
    · exact ⟨l',s'⟩
    · exact ⟨l,s⟩
  obtain ⟨R,hR,z⟩ := repair (Z := Z i.n) hB gi banks ⟨ly,sy⟩
  refine buy _ _ _ _ R _ hR z ?_
  rw [Offer.step, NNRat.cast_one, one_mul] at av ac
  rintro (_|_)
  · exact ac
  · exact av

/-- Raw addition, conditional addition and copying from component laws. -/
theorem plusLaw : PlusLaw D where
  read_add := read_add
  conditional he _ _ hx hy _ h h' := conditional he hx hy h h'
  copy he _ := copy he

end Catalyst
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
