module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Checkpoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt

/-!
# G archive: drawing with translations

Our fields are stored with real representatives. The tests involve
them and their derivatives. We'll also want a real representative
for each test. By transfer, derivatives over ℝ work nicely; for
instance we can measure a first variation on a line family by
varying in a real line parameter.

This file is a toolkit for conveniently constructing all those
representatives. A minor subtlety: the real tests need to allow
*arbitrarily* large arguments (in time, or cyclic variables).
We extend the calculus of `DrawsAt` to allow translating through
such large periods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Ultra AxK
open scoped FastInstances Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

section

variable [Zoom] {A B C R S T : Type}
  [Prices A] [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
  {x : A} {d : Hy R}

structure Focus [Sub A] [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
    (x : A) (d : Hy R) (f : A → B) (g : Hy (R → S)) : Prop where
  draw : DrawsAt f (fun y => g (y + d)) x

namespace Focus

section Basic

variable [AddCommGroup A] [Module K A] [Arcs A] [Cart A] [RepsCart A R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] {f : A → B} {g : Hy (R → S)}

theorem congr (h : Focus x d f g) {g' : Hy (R → S)}
    (he : ∀ y : Hy R, Reads x (y - d) → Ev (g' y = g y)) :
    Focus x d f g' :=
  ⟨h.draw.congr_raw fun y hy => he (y+d) (by simpa using hy)⟩

theorem ident :
    Focus x d (fun x => x) (fun x => x - d) :=
  ⟨by simp only [add_sub_cancel_right]; exact .id⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]

theorem deriv [TransferTheory] {v : A → A} {w : Hy (R → R)}
    (h : Focus x d f g) (hv : Focus x d v w) :
    Focus x d (fun y => difZ f y (v y)) (fun y => fderiv ℝ g y (w y)) :=
  ⟨by simpa only [fderiv_comp_add_right] using h.draw.difZ_apply hv.draw⟩

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]
  {i : B → C} {j : Hy (S → T)}

theorem over {e : Hy S} (p : Focus (f x) e i j)
    (h : Focus x d f (fun y => g y - e)) :
    Focus x d (fun y => i (f y)) (fun y => j (g y)) :=
  ⟨by simpa only [sub_add_cancel] using p.draw.comp h.draw⟩

theorem comp (p : Focus (f x) 0 i j) (h : Focus x d f g) :
    Focus x d (fun y => i (f y)) (fun y => j (g y)) :=
  p.over (by simpa using h)

end Basic

section

variable [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
  {f f' : A → B} {g g' : Hy (R → S)}

section
variable [AddCommGroup A] [PriceGroup A]

theorem reads {y : Hy R} (h : Focus x d f g) (hy : Reads x (y - d)) :
    Reads (f x) (g y) := by simpa only [sub_add_cancel] using h.draw.reads hy

theorem reads0 {y : Hy R} (h : Focus x 0 f g) (hy : Reads x y) :
    Reads (f x) (g y) := h.reads (by simpa using hy)

end

variable [Sub A]

theorem of_matches (h : Matches f g) : Focus x 0 f g := by
  refine ⟨?_⟩
  simp only [add_zero]
  exact ⟨Set.univ, ⟨0,Set.subset_univ _⟩, h.models, h.tame⟩

theorem const [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]
    {a : B} {b : Hy S} (h : Reads a b) :
    Focus x d (fun _ => a) (fun _ => b) := ⟨.const h⟩

theorem one [One B] [One S] [RepsOne B S] :
    Focus x d (fun _ => (1 : B)) (fun _ => 1) := ⟨.one⟩

section
variable [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]

theorem pair {p : A → C} {q : Hy (R → T)} (h : Focus x d f g) (k : Focus x d p q) :
    Focus x d (fun y => (f y, p y)) (fun y => (g y, q y)) :=
  ⟨h.draw.pair k.draw⟩

end

variable [AddCommGroup B] [RepsGroup B S]

theorem zero : Focus x d (fun _ => (0 : B)) (fun _ => 0) := ⟨.zero⟩

theorem add (h : Focus x d f g) (k : Focus x d f' g') :
    Focus x d (fun y => f y + f' y) (fun y => g y + g' y) :=
  ⟨h.draw.add k.draw⟩

theorem neg (h : Focus x d f g) :
    Focus x d (fun y => -f y) (fun y => -g y) :=
  ⟨h.draw.neg⟩

theorem sub (h : Focus x d f g) (k : Focus x d f' g') :
    Focus x d (fun y => f y - f' y) (fun y => g y - g' y) :=
  ⟨h.draw.sub k.draw⟩

theorem sum {ι : Type*} {s : Finset ι} {f : A → ι → B} {g : Hy (R → ι → S)}
    (h : ∀ i ∈ s, Focus x d (fun x => f x i) (fun x => g x i)) :
    Focus x d (fun x => ∑ i ∈ s, f x i) (fun x => ∑ i ∈ s, g x i) :=
  ⟨.sum fun i hi => (h i hi).draw⟩

end

section
variable [Sub A]

section
variable [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]

section
variable [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]
  {f : A → B × C} {g : Hy (R → S × T)}

theorem fst (h : Focus x d f g) :
    Focus x d (fun y => (f y).1) (fun y => (g y).1) :=
  ⟨h.draw.fst⟩

theorem snd (h : Focus x d f g) :
    Focus x d (fun y => (f y).2) (fun y => (g y).2) :=
  ⟨h.draw.snd⟩

end
section
variable {ι : Type} [Fintype ι] {f : A → ι → B} {g : Hy (R → ι → S)}

theorem pi (h : ∀ i, Focus x d (fun y => f y i) (fun y => g y i)) :
    Focus x d f g :=
  ⟨.pi fun i => (h i).draw⟩

theorem apply (h : Focus x d f g) (i : ι) :
    Focus x d (fun y => f y i) (fun y => g y i) :=
  ⟨h.draw.apply i⟩

end
section
variable {m n : Type} [Fintype m] [Fintype n]
  {f : A → Matrix m n B} {g : Hy (R → Matrix m n S)}

theorem mat (h : ∀ i j, Focus x d (fun y => f y i j) (fun y => g y i j)) :
    Focus x d f g :=
  ⟨.matrix fun i j => (h i j).draw⟩

theorem entry (h : Focus x d f g) (i : m) (j : n) :
    Focus x d (fun y => f y i j) (fun y => g y i j) :=
  ⟨h.draw.entry i j⟩

theorem row (h : Focus x d f g) (i : m) :
    Focus x d (fun y => f y i) (fun y => g y i) :=
  ⟨h.draw.apply i⟩

theorem transpose (h : Focus x d f g) :
    Focus x d (fun y => (f y)ᵀ) (fun y => (g y)ᵀ) :=
  ⟨h.draw.transpose⟩

end
end

section
variable [NormedRing S] [NormedAlgebra ℝ S] [Reps B S]
  {f f' : A → B} {g g' : Hy (R → S)}

theorem smul [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]
    [Module S T] [IsScalarTower ℝ S T] [IsBoundedSMul S T] [SMul B C] [RepsSMul B S C T]
    {p : A → C} {q : Hy (R → T)} (h : Focus x d f g) (k : Focus x d p q) :
    Focus x d (fun y => f y • p y) (fun y => g y • q y) :=
  ⟨h.draw.smul k.draw⟩

theorem mul [Mul B] [RepsMul B S] (h : Focus x d f g) (k : Focus x d f' g') :
    Focus x d (fun y => f y * f' y) (fun y => g y * g' y) :=
  ⟨h.draw.mul k.draw⟩

theorem pow [Monoid B] [RepsOne B S] [RepsMul B S] (h : Focus x d f g) (n : ℕ) :
    Focus x d (fun y => f y ^ n) (fun y => g y ^ n) :=
  ⟨h.draw.pow n⟩

end

section
variable {f : A → K} {g : Hy (R → ℝ)}

theorem sin (h : Focus x d f g) :
    Focus x d (fun y => K.sin (f y)) (fun y => Real.sin (g y)) :=
  ⟨h.draw.sin⟩

theorem cos (h : Focus x d f g) :
    Focus x d (fun y => K.cos (f y)) (fun y => Real.cos (g y)) :=
  ⟨h.draw.cos⟩

theorem ofK (h : Focus x d f g) :
    Focus x d (fun y => KC.ofK (f y)) (fun y => (g y : ℂ)) :=
  ⟨h.draw.ofK⟩

end
section
variable {f : A → KC} {g : Hy (R → ℂ)}

theorem re (h : Focus x d f g) :
    Focus x d (fun y => (f y).re) (fun y => (g y).re) :=
  ⟨h.draw.re⟩

theorem im (h : Focus x d f g) :
    Focus x d (fun y => (f y).im) (fun y => (g y).im) :=
  ⟨h.draw.im⟩

end

section
variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
  [NormedRing S] [NormedAlgebra ℝ S] [Reps B S] [Ring B] [RepsGroup B S] [RepsMul B S]

section
variable {f : A → Matrix m n B} {g : Hy (R → Matrix m n S)}
section
variable {f' : A → Matrix n k B} {g' : Hy (R → Matrix n k S)}

theorem mm (h : Focus x d f g) (k : Focus x d f' g') :
    Focus x d (fun y => f y * f' y) (fun y => g y * g' y) :=
  ⟨h.draw.matrix_mul k.draw⟩

end
section
variable {f' : A → n → B} {g' : Hy (R → n → S)}

theorem mv (h : Focus x d f g) (k : Focus x d f' g') :
    Focus x d (fun y => f y *ᵥ f' y) (fun y => g y *ᵥ g' y) :=
  ⟨h.draw.mulVec k.draw⟩

end
end

variable {f : A → m → B} {g : Hy (R → m → S)}

theorem dot {p : A → m → B} {q : Hy (R → m → S)}
    (h : Focus x d f g) (k : Focus x d p q) :
    Focus x d (fun y => f y ⬝ᵥ p y) (fun y => g y ⬝ᵥ q y) :=
  .sum fun i _ => (h.apply i).mul (k.apply i)

omit [RepsGroup B S] in
theorem outer {p : A → n → B} {q : Hy (R → n → S)}
    (h : Focus x d f g) (k : Focus x d p q) :
    Focus x d (fun y => Matrix.vecMulVec (f y) (p y))
      (fun y => Matrix.vecMulVec (g y) (q y)) :=
  .mat fun i j => (h.apply i).mul (k.apply j)

end
end

section
variable [AddCommGroup A] [Module K A] [Arcs A] [Cart A] [RepsCart A R]
section
variable {f f' : A → K} {g g' : Hy (R → ℝ)}

theorem inv (h : Focus x d f g) (hn : f x ≠ 0) :
    Focus x d (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) :=
  ⟨h.draw.inv hn⟩

theorem div (h : Focus x d f g) (k : Focus x d f' g') (hn : f' x ≠ 0) :
    Focus x d (fun y => f y / f' y) (fun y => g y / g' y) :=
  ⟨h.draw.div k.draw hn⟩

theorem sqrt (h : Focus x d f g) (hn : 0 < f x) :
    Focus x d (fun y => K.sqrt (f y)) (fun y => Real.sqrt (g y)) :=
  ⟨h.draw.sqrt hn⟩

end

variable {n : Type} [Fintype n] [DecidableEq n]
  {f : A → Matrix n n K} {g : Hy (R → Matrix n n ℝ)}

theorem matrix_inv (h : Focus x d f g) (hn : (f x).det ≠ 0) :
    Focus x d (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) :=
  ⟨h.draw.matrix_inv hn⟩

end

/-! ## Partial derivatives (with parameters) -/

private def pick (p : C → Prop) (x : C) : C := by
  classical
  exact if h : ∃ y, p y then h.choose else x

theorem dif_line {X Y : Type} [Add X] [SMul K X] [Add Y] [SMul K Y]
    [Sub C] [SMul K C] [Prices C]
    {f : X → C} {g : Y → C} {a v : X} {b w : Y}
    (h : f a = g b) (hl : ∀ t : K, f (a + t • v) = g (b + t • w)) :
    difZ f a v = difZ g b w := by
  have hh : HasDifZ f a v = HasDifZ g b w := by
    funext
    simp only [HasDifZ,h,hl]
  change pick _ _ = pick _ _
  rw [hh,h]

variable [AddCommGroup A] [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]

theorem diff [PriceGroup A] {f : A → B} {g : Hy (R → S)} (h : Focus x d f g)
    {y : Hy R} (hy : Reads x (y - d)) :
    Ev (DifferentiableAt ℝ g y) := by
  filter_upwards [(allJetAt_iff.mp (h.draw.jet hy) 1).1] with _ hh
  have hh' := hh.differentiableAt (by norm_num)
  simpa [differentiableAt_comp_add_right] using hh'

variable [Module K A] [Arcs A] [Cart A] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]

theorem right [TransferTheory] [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [RepsCart C T]
    {z : A × B} {dz : Hy (R × S)} {f : A × B → C} {g : Hy (R × S → T)}
    {v : A × B → B} {w : Hy (R × S → S)}
    (h : Focus z dz f g) (hv : Focus z dz v w) :
    Focus z dz
      (fun y => difZ (fun t => f (y.1,t)) y.2 (v y))
      (fun y => fderiv ℝ (fun t => g (y.1,t)) y.2 (w y)) := by
  have e (y : A × B) :
      difZ (fun t => f (y.1,t)) y.2 (v y) = difZ f y (0, v y) :=
    dif_line rfl (by cases y; simp)
  simp only [e]
  refine (h.deriv (.pair .zero hv)).congr fun y hy => ?_
  filter_upwards [h.diff hy] with _ hd
  have hg := hd.hasFDerivAt.comp (f := fun t => (y.1,t)) y.2
    ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2))
  exact DFunLike.congr_fun hg.fderiv (w y)

theorem sndArg {a : A} {da : Hy R} {b : B} {db : Hy S}
    {f : B → C} {g : Hy (S → T)} (h : Focus b db f g) :
    Focus (a,b) (da,db) (fun y => f y.2) (fun y => g y.2) :=
  h.over (f := Prod.snd) (g := Prod.snd) ident.snd

theorem fixRight {a : A} {da : Hy R} {b : B} {db s : Hy S}
    {f : A × B → C} {g : Hy (R × S → T)}
    (h : Focus (a,b) (da,db) f g) (hs : Reads b (s - db)) :
    Focus a da (fun p => f (p,b)) (fun p => g (p,s)) :=
  h.over (f := fun p => (p,b)) (g := fun p => (p,s)) (ident.pair (.const hs))

end Focus
end

/-! ## Variations

`push` is the family through the background with two
parameters for variations; `Swatch` means drawn on this family.
This lets us recognize the first and second variations.
-/

variable [Zoom]

class WashView (B S W T : Type) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [Reps B S] [Reps W T] [Tint W B] [Tint T S] : Prop where
  pack {a b : B} {r s : Hy S} : Reads a r → Reads b s →
    Reads (Tint.pack a b : W) (Tint.pack (Z := T) r s)
  split {A R : Type}
      [NormedAddCommGroup R] [NormedSpace ℝ R] [Prices A] [Sub A] [Reps A R]
      {x : A} {d : Hy R} {f : A → W} {g : Hy (R → T)} :
    Focus x d f g ↔
    Focus x d (fun y => Tint.re (f y)) (fun y => Tint.re (g y)) ∧
    Focus x d (fun y => Tint.im (f y)) (fun y => Tint.im (g y))

instance : WashView K ℝ KC ℂ where
  pack ha hb := ha.mk hb
  split := ⟨fun h => ⟨h.re,h.im⟩, fun h => ⟨.of_re_im h.1.draw h.2.draw⟩⟩

section

variable {B S W T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [Reps B S] [Reps W T] [Tint W B] [Tint T S] [WashView B S W T]

instance {ι : Type} [Fintype ι] : WashView (ι → B) (ι → S) (ι → W) (ι → T) where
  pack h k i := WashView.pack (W := W) (h.apply i) (k.apply i)
  split := ⟨fun h =>
    ⟨.pi fun i => (WashView.split.mp (h.apply i)).1,
     .pi fun i => (WashView.split.mp (h.apply i)).2⟩,
    fun h => .pi fun i => WashView.split.mpr ⟨h.1.apply i,h.2.apply i⟩⟩

instance {m n : Type} [Fintype m] [Fintype n] :
    WashView (Matrix m n B) (Matrix m n S) (Matrix m n W) (Matrix m n T) :=
  inferInstanceAs (WashView (m → n → B) (m → n → S) (m → n → W) (m → n → T))

instance {C D V U : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Reps C D] [Reps V U] [Tint V C] [Tint U D] [WashView C D V U] :
    WashView (B × C) (S × D) (W × V) (T × U) where
  pack h k :=
    (WashView.pack (W := W) h.fst k.fst).pair (WashView.pack (W := V) h.snd k.snd)
  split := ⟨fun h =>
    let h₁ := WashView.split.mp h.fst
    let h₂ := WashView.split.mp h.snd
    ⟨h₁.1.pair h₂.1,h₁.2.pair h₂.2⟩,
    fun h =>
      .pair (WashView.split.mpr ⟨h.1.fst,h.2.fst⟩)
        (WashView.split.mpr ⟨h.1.snd,h.2.snd⟩)⟩

def part {B W : Type} [Tint W B] (i : Bool) (z : W) : B :=
  bif i then Tint.re z else Tint.im z

variable {A R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [Prices A] [Sub A] [Reps A R]
  {x : A} {d : Hy R} {f : A → W} {g : Hy (R → T)}

theorem Focus.part (h : Focus x d f g) (i : Bool) :
    Focus x d (fun y => part i (f y)) (fun y => part i (g y)) := by
  cases i
  · exact (WashView.split.mp h).2
  · exact (WashView.split.mp h).1

theorem Focus.bar [AddCommGroup B] [RepsGroup B S] (h : Focus x d f g) :
    Focus x d (fun y => Tint.bar (f y)) (fun y => Tint.bar (g y)) := by
  rw [WashView.split (B := B) (S := S)] at h ⊢
  simpa only [Tint.re_bar,Tint.im_bar] using And.intro h.1 h.2.neg

theorem Focus.wash [AddCommGroup B] [RepsGroup B S] [Hue B W] [Hue S T]
    {f : A → B} {g : Hy (R → S)} (h : Focus x d f g) :
    Focus x d (fun y => Tint.wash (f y)) (fun y => Tint.wash (g y)) := by
  rw [WashView.split (B := B) (S := S)]
  simp only [Tint.re_wash,Tint.im_wash]
  exact ⟨h,.zero⟩

end

abbrev P := K × K
abbrev Pr := ℝ × ℝ

def push {L Y : Type} [Add Y] [SMul L Y] (u v w : Y) (p : L × L) : Y :=
  u + p.1 • v + p.2 • w

omit [Zoom] in
@[simp]
theorem push_zero {L Y : Type} [Semiring L] [AddCommMonoid Y] [Module L Y]
    (u v w : Y) : push u v w (0 : L × L) = u := by simp [push]

section

variable {A B R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [AddCommGroup B] [Module K B] [Reps B S] [RepsGroup B S] [RepsSMul K ℝ B S]
  {x : A} {d : Hy R} {f : A → B} {g : Hy (R → S)}

theorem Focus.push {v w : A → B} {v' w' : Hy (R → S)}
    (h : Focus x d f g) (hv : Focus x d v v') (hw : Focus x d w w') :
    Focus ((0:P),x) (0,d) (fun y => push f v w y.1 y.2) (fun y => push g v' w' y.1 y.2) := by
  have p : Focus ((0:P),x) (0,d) Prod.fst Prod.fst := by
    simpa using (ident (x := ((0:P),x)) (d := (0,d))).fst
  exact (h.sndArg.add (p.fst.smul hv.sndArg)).add (p.snd.smul hw.sndArg)

end

section
variable {R S : Type} [Add R] [SMul ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]

def varAt (f : R → S) (u v : R) : S :=
  fderiv ℝ (fun p : Pr => f (push u v v p)) 0 (1,0)

def pairAt (f : R → S) (u v w : R) : S :=
  fderiv ℝ (fun q => fderiv ℝ (fun p : Pr => f (push u v w p)) q (0,1)) 0 (1,0)

variable {T W : Type} [Hue R T] [Tint T R] [Hue S W] [Tint W S]

def var1R (f : R → S) (u : R) : T → W :=
  tint (varAt f u)

def var2R (f : R → S) (u : R) : T → T → W :=
  tint2 (pairAt f u)

end

section

variable {A B R S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [AddCommGroup A] [Module K A]
  [AddCommGroup R] [Module ℝ R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]

def Slice (f : A → B) (g : Hy (R → S)) (x : A) (y : Hy R)
    (v : A) (v' : Hy R) (w : A) (w' : Hy R) : Prop :=
  Focus (0:P) 0 (fun p => f (push x v w p)) (fun p => g (push y v' w' p))

variable [TransferTheory] {f : A → B} {g : Hy (R → S)} {x v w : A} {y v' w' : Hy R}

theorem Slice.var (h : Slice f g x y v v' v v') :
    Reads (difZ f x v) (varAt g y v') := by
  have hh : difZ f x v =
      difZ (fun p : P => f (push x v v p)) 0 (1,0) :=
    Focus.dif_line (by simp) (by simp [push])
  rw [hh]
  exact (Focus.deriv h (.const (.pair .one .zero))).reads0 .zero

theorem Slice.pair (h : Slice f g x y v v' w w') :
    Reads (difZ (fun z => difZ f z w) x v) (pairAt g y v' w') := by
  have a (p : P) : difZ (fun p => f (push x v w p)) p (0,1) =
      difZ f (push x v w p) w :=
    Focus.dif_line rfl (by simp [push,add_smul,add_assoc])
  have hh : difZ (fun z => difZ f z w) x v =
      difZ (fun q => difZ (fun p : P => f (push x v w p)) q (0,1)) 0 (1,0) :=
    Focus.dif_line (by rw [a, push_zero]) (fun t => by rw [a]; simp [push])
  rw [hh]
  exact ((Focus.deriv h (.const (.pair .zero .one))).deriv
    (.const (.pair .one .zero))).reads0 .zero

variable {Z T U V : Type} [Hue A Z] [Hue R T] [Tint Z A] [Tint T R]

def Swatch (f : A → B) (g : Hy (R → S)) (x : A) (y : Hy R)
    (a : Z) (a' : Hy T) (b : Z) (b' : Hy T) : Prop :=
  ∀ i j, Slice f g x y (part i a) (part i a') (part j b) (part j b')

variable {a b : Z} {a' b' : Hy T} [Hue B U] [Hue S V] [Tint U B] [Tint V S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Reps U V] [WashView B S U V]

theorem Swatch.var1 (h : Swatch f g x y a a' a a') :
    Reads (var1 f x a) (var1R g y a') :=
  WashView.pack (h true true).var (h false false).var

theorem Swatch.var2 (h : Swatch f g x y a a' b b') :
    Reads (var2 f x a b) (var2R g y a' b') :=
  WashView.pack
    ((h true true).pair.sub (h false false).pair)
    ((h false true).pair.add (h true false).pair)

end

/-! ## Some further operations for drawing -/

namespace Focus
variable {A R : Type} [Prices A] [Sub A] [NormedAddCommGroup R] [NormedSpace ℝ R]
  [Reps A R] {x : A} {d : Hy R}
  {B S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]

theorem finCons {n : ℕ} {f : A → B} {g : Hy (R → S)}
    {v : A → Fin n → B} {w : Hy (R → Fin n → S)}
    (h : Focus x d f g) (k : Focus x d v w) :
    Focus x d (fun y => (Fin.cons (f y) (v y) : Fin (n+1) → B))
      (fun y => (Fin.cons (g y) (w y) : Fin (n+1) → S)) := by
  refine .pi (Fin.cases ?_ ?_)
  · simpa only [Fin.cons_zero] using h
  · intro i
    simp only [Fin.cons_succ]
    exact k.apply i

theorem vec3 {av bv cv : A → B} {av' bv' cv' : Hy (R → S)}
    (hav : Focus x d av av')
    (hbv : Focus x d bv bv')
    (hcv : Focus x d cv cv') :
    Focus x d (fun y => vec3 (av y) (bv y) (cv y))
      (fun y => vec3 (av' y) (bv' y) (cv' y)) := by
  refine .pi fun i => ?_
  fin_cases i
  · exact hav
  · exact hbv
  · exact hcv

theorem vec4 {av bv cv dv : A → B} {av' bv' cv' dv' : Hy (R → S)}
    (hav : Focus x d av av')
    (hbv : Focus x d bv bv')
    (hcv : Focus x d cv cv')
    (hdv : Focus x d dv dv') :
    Focus x d (fun y => vec4 (av y) (bv y) (cv y) (dv y))
      (fun y => vec4 (av' y) (bv' y) (cv' y) (dv' y)) := by
  refine .pi fun i => ?_
  fin_cases i
  · exact hav
  · exact hbv
  · exact hcv
  · exact hdv

theorem two : Focus x d (fun _ => (2:K)) (fun _ => 2) :=
  .const (.ofNat 2)

theorem basis {n : Type} [Fintype n] [DecidableEq n] (i : n) :
    Focus x d (fun _ => Pi.single i 1 : A → n → K) (fun _ => Pi.single i 1) := by
  refine .pi fun j => ?_
  simp only [Pi.single_apply]
  split
  · exact .one
  · exact .zero

variable {m n : Type} [Fintype m] [Fintype n]

theorem ofMatrix {f : A → m → n → B} {g : Hy (R → m → n → S)}
    (h : Focus x d f g) :
    Focus x d (fun y => Matrix.of (f y)) (fun y => Matrix.of (g y)) := h

theorem trace [AddCommGroup B] [RepsGroup B S]
    {f : A → Matrix m m B} {g : Hy (R → Matrix m m S)} (h : Focus x d f g) :
    Focus x d (fun y => (f y).trace) (fun y => (g y).trace) :=
  .sum fun i _ => h.entry i i

end Focus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
