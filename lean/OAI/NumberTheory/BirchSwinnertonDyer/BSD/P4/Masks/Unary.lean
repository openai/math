module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart.Act
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Literal collision and suppression

Fixed program level. Points of each table are assumed good at this level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
open P2 P3.Jets Count Filter SharedCat

section
variable {ι : Type}

/-- A table at one level and one slot of a program. -/
structure Plate (A : Program ι) (F : Level) (i : ι) (I : Type) extends Table (A.P i) (A.a i) I where
  good (j : I) : (A.P i).GoodPoint (pt j) F
  pos (j : I) : 0 < dep j

variable [Fintype ι] [DecidableEq ι] {A : Program ι} {F : Level} {i : ι} {I : Type}

def Plate.chart (P : Plate A F i I) (u : Factorial) (z : Place F) :
    Chart (A.run u F z) I :=
  ⟨fun j => A.localJet u F z i _ (P.good j), P.dep⟩
end

variable {A : Program Unit} {u : Factorial} {F : Level} {z : Place F}
variable {K : Type} [NormedField K] {e : Qbar →+* K}

abbrev cols (A : Program Unit) (n : ℕ) := Col (A.P ()) (A.a ()) n.factorial

def un_addr (A : Program Unit) (n : ℕ) : Canvas.Box A.P A.a n ≃ cols A n where
  toFun x := x ()
  invFun j _ := j
  left_inv _ := rfl
  right_inv _ := rfl

lemma un_addr_split (A : Program Unit) (n) (r d) :
    un_addr A n ((Canvas.split A.P A.a () n).symm (r,d)) = r :=
  rfl

namespace Plate
variable {I J : Type}
variable (P : Plate A F () I) (Q : Plate A F () J)

namespace with_press
variable {p : Press A u F z e (cols A)} (hp : p.addr = un_addr A)
include hp

lemma jet {c} {x} (hx : p.Fee x c) (i : I) (h : ℝ) {s}
    (he : ∀ᶠ n in u.f, ∀ j, JetZero (A.P ()) (A.a ()) e n.factorial (P.pt i) s (x n j)) :
    p.Im x h c ≤ ((P.chart u z).jet i).van h s := by
  refine Press.Im_jet hx (P.good i) h (he.mono fun n hn j d => ?_)
  simp only [hp]
  exact hn j

lemma small {x} (hx : p.Fee x 0) (i : I) (h : ℝ) {δ : ℕ → ℝ}
    (hd : Tendsto δ u.f (nhds 0)) {s D} (hs : 0 ≤ s) (hD : 0 ≤ D)
    (he : ∀ᶠ n in u.f, ∀ j, P.SmallJet e n.factorial D (δ n) i s (x n j)) :
    p.Im x h ≤ ((P.chart u z).jet i).modJet h s D := by
  unfold Table.SmallJet at he
  obtain ⟨y,hy⟩ := pull_choices he
  have hsml : p.Fee y (-D) := Press.fee_of_exp hd (hy.mono fun _ hn j => (hn j).1)
  have hy0 := hsml.mono (neg_nonpos.mpr hD)
  refine (Press.Im_split hx hy0 h).trans (sup_le ?_ ?_)
  · exact le_trans (jet P hp (hx.sub hy0) i h (hy.mono fun _ hn j => (hn j).2))
      (Run.Jet.van_le_mod _ _ _ hs hD)
  · exact (Press.Im_small hD hsml h).trans (Run.Jet.tail_le_mod _ _ _ hs hD)

lemma hits {i j d} (hit : P.CollisionOver e i (Q.pt j) (Q.dep j) d) :
    (P.chart u z).Hits (Q.chart u z) i j d := by
  obtain ⟨hr,D,hD,s,hs,le,h⟩ := hit
  obtain ⟨x,δ,hd,hx,hx0,rank⟩ :=
    p.frame _ _ (fun ε hε => (h ε hε).filter_mono u.toFilter_le)
  refine ⟨s,hs,D,hD,le.le,fun h => le_trans ?_
    (small P hp hx0 i h hd hs.le hD.le (hx.mono fun _ hn k => (hn k).2.2))⟩
  have le := jet Q hp hx0 j h (hx.mono fun _ hn k => (hn k).2.1)
  refine (Run.ext_image _ fun d => eq_of_le_of_size_le (Run.image_mono _ d le) ?_).ge
  rw [Run.Jet.size_van, max_eq_left hr, max_mul_of_nonneg _ _ (len_nonneg _), zero_mul]
  exact max_le (size_nonneg _) (rank h d)

lemma suppressed {D f B C r} (hD : 0 ≤ D) (hf : 0 ≤ f)
    (supp : P.Suppressed Q.toTable e D f B C r) (h d : ℝ) :
    (1-r) * len ((A.run u F z).slot h d) ≤ size ((A.run u F z).image d
      ((P.chart u z).modif h B f D ⊓ (Q.chart u z).modif h C f D)) := by
  obtain ⟨x,δ,hd,hx,hx0,rank⟩ :=
    p.frame _ _ (fun ε hε => (supp ε hε).filter_mono u.toFilter_le)
  refine (rank h d).trans (size_mono ((A.run u F z).image_mono d (le_inf ?_ ?_)))
  · exact le_iInf₂ fun i hi => small P hp hx0 i h hd (mul_nonneg (P.pos i).le hf) hD
      (hx.mono fun _ hn k => (hn k).2.1 i hi)
  · exact le_iInf₂ fun i hi => small Q hp hx0 i h hd (mul_nonneg (Q.pos i).le hf) hD
      (hx.mono fun _ hn k => (hn k).2.2 i hi)

end with_press

variable {x : AbsPlace} (hx : x.res F = z) (u)
include hx

lemma hits {i j d} (hit : P.Collides x.abs i (Q.pt j) (Q.dep j) d) :
    (P.chart u z).Hits (Q.chart u z) i j d := by
  obtain ⟨K,_,_,e,he,h⟩ := hit
  obtain ⟨p,hp⟩ := Press.exists_addr (u := u) (un_addr A) x hx he
  exact with_press.hits P Q hp h

lemma tracks {B C d c η} (tr : P.Coupled Q.toTable x.abs B C d c η) :
    (P.chart u z).Tracks (Q.chart u z) B C d c η := by
  obtain ⟨K,_,_,e,he,D,hD,f,hf,le,r,r',hr,h,h'⟩ := tr
  obtain ⟨p,hp⟩ := Press.exists_addr (u := u) (un_addr A) x hx he
  refine ⟨f,hf,D,hD,le.le, fun y d => le_trans ?_
    (add_le_add (with_press.suppressed P Q hp hD.le hf.le h y d)
      (with_press.suppressed P Q hp hD.le hf.le h' y d))⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (len_nonneg _)

end Plate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
