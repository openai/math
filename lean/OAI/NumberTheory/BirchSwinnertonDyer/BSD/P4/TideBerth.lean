module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Descend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack

/-!
# Canonical step berth

Always at *archimedean* wide poles, so as to inherit integrality,
with all choices explicit from the pointwise gauges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory CategoryTheory.Preadditive Wide

universe v u₀

variable {V : Type}

namespace Wide

/-- Decrease pole at one place to satisfy a prescribed degree lower-end test. -/
def toLow (a : Pole V) (w : V) (x : ℝ) : Pole V :=
  a.update w (min ((x - deg a) + a w) (a w))

theorem low_toLow (a : Pole V) (w : V) (x : ℝ) : deg (toLow a w x) ≤ x := by
  rw [toLow, deg_update, ← le_sub_iff_add_le', sub_le_iff_le_add]
  exact min_le_left _ _

theorem bump_toLow (a : Pole V) (w : V) (x : ℝ) : Bump w (toLow a w x) a :=
  .of_update (min_le_right ..)

end Wide

variable [Nontrivial V] {v : V} {C : Type u₀} [Category.{v} C] [Preadditive C]

namespace XTide

variable (X : XTide v C) {q r : ℝ} {a : Pole V}
    (h : q ≤ r) (hq : (X.X q).High a) (hr : (X.X r).High a)

abbrev lower (q) (a : Pole V) (w : V) := toLow a w (X.X q).floor


abbrev probeEnd (q) (a : Pole V) (w : V) := -(X.lower q a w) w

def undetect (w : V) :
    SplitMono ((X.X q).read w (X.probeEnd q a w) hq le_rfl) :=
  (X.frame q).detect (low_toLow a w _) hq (bump_toLow ..)

/-- Detection gives a retraction on sections from one on a probe band. -/
def probeCore (w : V)
    (s : SplitMono (X.alphaBand h w (-a w) (X.probeEnd q a w))) :
    SplitMono (X.alpha h hq hr) where
  retraction := (X.X r).read w _ hr le_rfl ≫ s.retraction ≫ (X.undetect hq w).retraction
  id := by
    rw [X.alpha_read_assoc, s.id_assoc]
    exact (X.undetect hq w).id

def archBack (k l : ℝ) : SplitMono (X.alphaBand h v k l) where
  retraction := X.port.betaBand r k l ≫ inv (X.port.betaBand q k l)
  id := by simp

def archProbe : SplitMono (X.alpha h hq hr) :=
  X.probeCore h hq hr v (X.archBack h _ _)

end XTide

/- Cokernel projection chosen from probe. -/
namespace XTide.Kernel
variable (P : Pack C) {A B : C} {f : A ⟶ B} (s : SplitMono f)

def residual : B ⟶ B := 𝟙 _ - s.retraction ≫ f


@[reassoc]
theorem vanishes : f ≫ residual s = 0 := by simp [residual, comp_sub]

theorem idem : residual s ≫ residual s = residual s := by
  conv_lhs => lhs; unfold residual
  simp [sub_comp, vanishes]

abbrev K := P.im (residual s) (idem s)
def π : B ⟶ K P s := P.proj (residual s) (idem s)

def splitting : Splitting f (π P s) where
  r := s.retraction
  s := P.incl _ _
  s_p := P.incl_proj _ _
  i_r := s.id
  zero := by
    rw [π, ← cancel_mono (P.incl _ _), Category.assoc,
      P.proj_incl, vanishes, Limits.zero_comp]
  total := by rw [π, P.proj_incl, residual]; abel

end XTide.Kernel


namespace XTide
variable (X : XTide v C) (P : Pack C) {q r : ℝ}

def berthPole (q r) := Finsupp.single v (max (X.X q).ceil (X.X r).ceil)

theorem high_left (q r) : (X.X q).High (X.berthPole q r) := by
  rw [berthPole, Wide.Data.High, deg_single]
  exact le_max_left _ _

theorem high_right (q r) : (X.X r).High (X.berthPole q r) := by
  rw [berthPole, Wide.Data.High, deg_single]
  exact le_max_right _ _

abbrev berthProbe (h : q ≤ r) := X.archProbe h (X.high_left q r) (X.high_right q r)

def berth (h : q ≤ r) : X.toTide.Berth h where
  pole := X.berthPole q r
  hq := X.high_left q r
  hr := X.high_right q r
  K := Kernel.K P (X.berthProbe h)
  π := Kernel.π P (X.berthProbe h)
  splits := ⟨Kernel.splitting P _⟩

def berthSplitting (h : q ≤ r) :
    Splitting (X.alpha h (X.high_left q r) (X.high_right q r)) (X.berth P h).π :=
  Kernel.splitting P _

end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
