module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Stave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Low

/-!
# From grooves to coupons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter _root_.Topology Topology


namespace Coupon
open Esis Edge Polar
open scoped Common.Analytic

variable {X Y : QP ℚ}

/-- Points over the standard embedding, as all-points. -/
def overPt (x : X.pt here) : X.space.All := ⟨here, x⟩

theorem surj_all : Function.Surjective (overPt (X := X)) := by
  rintro ⟨r,x⟩
  obtain rfl : r = here := Subsingleton.elim ..
  exact ⟨x,rfl⟩

theorem points_all (f : X ⟶ Y) (x : X.pt here) :
    points f (overPt x) = overPt (f.pt here x) := rfl

variable {D t : ℕ} [NeZero D]
  {B : Scene (X.pt here)} {b : Book D t B} {fam : Family X b}
  {a : Token D t} (R : fam.Groove a)

def octave (i : Fin (t+1)) : Octave X where
  cut := R.cut i
  shine :=
    glint (R.cut i (false,0)) (R.cut i (false,1))
      (R.cut i (true,0)) (R.cut i (true,1)) (R.iso i false) *
    glint (R.cut i (false,2)) (R.cut i (false,3))
      (R.cut i (true,2)) (R.cut i (true,3)) (R.iso i true)
  bright _ := mul_ne_zero (glint_ne _ _ _ _ _ _) (glint_ne _ _ _ _ _ _)
  reg x := by
    unfold keyScale block
    rw [← div_mul_div_comm]
    exact (reg_glint _ _ _ _ _ _).mul (reg_glint _ _ _ _ _ _)

def choir : Choir X (t+1) := ⟨octave R, R.cross⟩

theorem choir_clear (y : fam.mint.space.All) :
    (choir R).Clear (points fam.enter y) := by
  obtain ⟨y,rfl⟩ := surj_all y
  exact fun i s => R.away i s y

theorem clear_spin (g : Swirl D t) (y : fam.mint.space.All) :
    (choir R).Clear (points (fam.enter ≫ fam.spin g) y) := by
  rw [← fam.twirl_enter, points_comp]
  exact choir_clear R _

theorem unit_value (i : Fin (t+1)) (y : fam.mint.pt here) :
    (octave R i).shine (overPt (fam.enter.pt here y)) = ufn (fam.unit a i) y := by
  obtain ⟨f,hu,h⟩ := R.spec i y
  have hv (s) : overPt (fam.enter.pt here y) ∉ veil (R.cut i s) := R.away i s y
  rw [hu]
  exact congrArg₂ (· * ·)
    (glint_read _ _ _ _ (R.iso i false) (hv _) (hv _) (hv _) (hv _) _ (h false))
    (glint_read _ _ _ _ (R.iso i true) (hv _) (hv _) (hv _) (hv _) _ (h true))

def tune (g : Swirl D t) : Fin (t+1) → Tune fam.mint :=
  (choir R).tune (clear_spin R g)

theorem tune_value (g : Swirl D t) (i : Fin (t+1)) (y : fam.mint.pt here) :
    (tune R g i).val (overPt y) = ufn (fam.unit a i) ((fam.twirl g).pt here y) := by
  change (octave R i).shine (points (fam.enter ≫ fam.spin g) (overPt y)) = _
  rw [← fam.twirl_enter, points_comp, Function.comp_apply, points_all, points_all]
  exact unit_value R i _

/-- A set stable under variation of the upper half-plane parameter. -/
def Lasting (b : Book D t B) (S : Set X.space.All) : Prop :=
  ∀ M (τ σ : ℂ) x, 0 < τ.im → 0 < σ.im →
    overPt (b.ch M (τ,x)) ∈ S → overPt (b.ch M (σ,x)) ∈ S

theorem lasting (c : Score (t+1)) (v) (g : Swirl D t) :
    Lasting b (points (fam.spin g) ⁻¹' (choir R).D c v) :=
  fun M τ σ x hτ hσ h i hi => R.persist i (c i) g M τ σ x hτ hσ (h i hi)

/-- Denseness criterion for book chart method. -/
def MobileBook (b : Book D t B) (p : X ⟶ Y) (c : Y.space.AffChart) : Prop :=
  ∀ S, Lasting b S → Mobile p c S

variable {p : X ⟶ Y} {c : Y.space.AffChart}

theorem concert (h : MobileBook b p c) :
    Concert Swirl.sign fam.enter (Adequate p c (t+1)) (choir R) fam.spin where
  mul := fam.spin_mul
  solid g := {
    iso := inferInstance
    clear := clear_spin R g
    good d v := shroud_adequate _ (R.cross d) _ (h _ (lasting R d v g)) _
  }
  mirror i s := by
    obtain ⟨g,hg,hχ,h⟩ := R.reflect i s
    refine ⟨g,hg,hχ,?_⟩
    intro x hx
    obtain ⟨x,rfl⟩ := surj_all x
    rw [points_all,h x hx]

theorem play (h : MobileBook b p c) :
    tilt Swirl.sign (fun g =>
      (Tone.aces fam.mint).stamp (melody (tune R g))) ∈
      LinearMap.range (Bolt.ok_rest fam.enter (Adequate p c (t+1))).map :=
  ⟨_, (concert R h).realizes⟩

omit [NeZero D] in
theorem MobileBook.base (h : MobileBook b p c)
    (full : ∀ y, y ∈ c.region) (dd : IsDedekindDomain c.S) :
    Fabric.Base p c where
  full := full
  dedekind := dd
  dense r hr x := by
    rw [mem_closure_iff_frequently]
    exact (h Set.univ (fun _ _ _ _ _ _ _ => trivial) r hr x trivial).mono (fun _ k => k.2)

end Coupon


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
