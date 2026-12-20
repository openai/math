module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Audition
public import OAI.NumberTheory.EllipticRank.XTR.Metric

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

open Tally

omit [Big G] in
theorem frame_mass (F : V.Frame) (i) :
    F.mass i = (F.low i).dim - (F.low i ⊓ F.high i).dim := by
  have t := Sub.dim_inf_add_sup (F.low i) (F.pre i)
  rw [sup_comm,F.join] at t
  have m : F.low i ⊓ F.pre i = F.low i ⊓ F.high i := by
    rw [← F.meet,← inf_assoc,inf_of_le_left (F.low_le_post i)]
  rw [m] at t
  unfold Frame.mass Frame.step
  linarith

omit [Big G] in
theorem corner (a b c d : V.Sub) (u : c ≤ a) (v : d ≤ b) :
    ((a ⊓ b) ⊓ (c ⊔ d)).dim = (c ⊓ b).dim + (a ⊓ d).dim - (c ⊓ d).dim := by
  rw [Flag.Rect.corner u v]
  have h := Sub.dim_inf_add_sup (c ⊓ b) (a ⊓ d)
  rw [inf_inf_inf_comm c b,inf_of_le_left u,inf_of_le_right v] at h
  linarith

abbrev Tile := Pitch ×ᵢ Pitch
abbrev row (i : Tile) := weight (ifst i)
abbrev col (i : Tile) := weight (isnd i)
abbrev after := Flag.above (grid receipt)

/-- Joint upper-rectangle mass. -/
def both (X Y : V.Flag) (a b : ℝˢ) := ((X.cut a) ⊓ (Y.cut b)).dim / V.dim

/-- Cell mass by inclusion-exclusion. -/
def portion (X Y : V.Flag) (i : Tile) :=
  both X Y (row i) (col i) -
  (both X Y (after (row i)) (col i) +
   both X Y (row i) (after (col i)) -
   both X Y (after (row i)) (after (col i)))

omit [Big G] in
@[legal] theorem legal_both : Legal (@both G k C V) := by
  unfold both; simp only [div_eq_mul_inv]; legal
omit [Big G] in
@[legal] theorem legal_portion : Legal (@portion G k C V) := by unfold portion; legal

variable {X Y : V.Flag}

theorem portion_eq (hx : X.On (grid G)) (hy : Y.On (grid G)) (i : Tile) :
    (Flag.Rect.frame hx hy).mass i / V.dim = portion X Y i := by
  rw [frame_mass]
  change ((_ : V.Sub).dim - ((X.cut (row i) ⊓ Y.cut (col i)) ⊓
    (X.after (row i) ⊔ Y.after (col i))).dim) / _ = _
  rw [corner _ _ _ _ Flag.after_le_cut Flag.after_le_cut,hx.after,hy.after,
    sub_div,sub_div,add_div]
  rfl

open Classical in
def priceTag (G : Scale) (b : Bit) (a : Key) (i : Tile) :=
  let x := G.res (row i)
  let y := G.res (col i)
  ((if b = off then max (x + sound G a) y else x) - y)^2

@[scoped trop_trigger row] theorem row_mod (i : Tile) : receipt.Mod (row i) :=
  Grain.weight_mod _
@[scoped trop_trigger col] theorem col_mod (i : Tile) : receipt.Mod (col i) :=
  Grain.weight_mod _

open Classical in
@[legal] theorem legal_priceTag : Legal (priceTag G) := by
  change Legal (fun b a i =>
    let x := G.res' (row i) (by trop)
    let y := G.res' (col i) (by trop)
    ((if b = off then max (x + sound G a) y else x) - y)^2)
  legal

/-- Apartment calculation of statistic. -/
theorem hear_calc (hx : X.On (grid G)) (hy : Y.On (grid G)) (b a) :
    hear b (sound G a) X Y / V.dim =
      Scale.sum (fun i : Tile => priceTag G b a i * portion X Y i) := by
  let F := Flag.Rect.frame hx hy
  have s : ∀ f : F.index → G.R, Legal f →
      (∀ i : Tile, f i = priceTag G b a i * F.mass i) →
      Scale.sum f / V.dim =
        Scale.sum (fun i : Tile => priceTag G b a i * portion X Y i) := by
    intro f l h
    change Scale.sum (fun i : Tile => f i) / _ = _
    focus_sum
    intro i; rw [h, mul_div_assoc,portion_eq]
  let x := Flag.Rect.left hx hy
  let y := Flag.Rect.right hx hy
  unfold hear
  split
  next h =>
    rw [Flag.tail_eq_val,((x.shift _ _).sup y).d_sq y]
    refine s _ (by legal) ?_
    intro i
    simp only [Frame.Code.res_sup,Frame.Code.res_shift,Scale.res_val,priceTag,ite_eq_left h]
    rfl
  next h =>
    rw [x.d_sq y]
    refine s _ (by legal) ?_
    intro i
    simp only [priceTag,ite_eq_right h]
    rfl

theorem priceTag_eq (b a i) :
    (priceTag G b a i).val =ₐ[receipt.v] (priceTag receipt b a i).val := by
  unfold priceTag sound
  dsimp only
  have sqstable : ∀ (x : G.R) (y : receipt.R), (x.val =ₐ[receipt.v] y.val) →
      ((x^2).val =ₐ[receipt.v] (y^2).val) := by
    intro x y h
    rw [Scale.R.val_pow, Scale.R.val_pow]
    have : receipt.Tiny (x.val^2 - y.val^2) := by rw [sq_sub_sq]; rtrop
    trop
  split <;> apply sqstable <;> rtrop

theorem cross {I : NSA.Obj.{0}} [Testable I] (μ : HMeasure I)
    [HMeasure.SlimSupport μ] [G.ModMass μ] [receipt.ModMass μ]
    {f : I → G.R} {g : I → receipt.R} (l : Legal f)
    (h : ∀ i, (f i).val =ₐ[receipt.v] (g i).val) :
    (reval μ f).val =ₐ[receipt.v] (reval μ g).val := by
  obtain ⟨y,e⟩ := l.approxRes
  trop [reval_approx μ (by legal) e,
    reval_approx μ (g := y) (f := g) (by legal) (fun i => by trop [e i,h i])]

variable {k' : HX.Sig receipt} {C' : HX receipt k'} {W : C'.Obj}

theorem cross_hear (hx : X.On (grid G)) (hy : Y.On (grid G))
    {X' Y' : W.Flag} (gx : X'.On (grid receipt)) (gy : Y'.On (grid receipt))
    (h : ∀ a b, (both X Y a b).val =ₐ[receipt.v] (both X' Y' a b).val)
    (b a) :
    (hear b (sound G a) X Y / V.dim).val =ₐ[receipt.v]
      (hear b (sound receipt a) X' Y' / W.dim).val := by
  have t (i) : (portion X Y i).val =ₐ[receipt.v] (portion X' Y' i).val := by
    unfold portion
    rtrop [h (row i) (col i), h (after (row i)) (col i),
      h (row i) (after (col i)), h (after (row i)) (after (col i))]
  rw [hear_calc hx hy,hear_calc gx gy]
  apply cross _ (by legal)
  intro i
  have stable : ∀ (x y : G.R) (s t : receipt.R), (x.val =ₐ[receipt.v] s.val) →
      (y.val =ₐ[receipt.v] t.val) → ((x*y).val =ₐ[receipt.v] (s*t).val) := by
    intro x y s u ex ey
    have : receipt.Tiny (x.val*y.val - s.val*u.val) := by
      rw [show x.val*y.val - s.val*u.val =
        (x.val-s.val)*y.val + s.val*(y.val-u.val) by ring]
      rtrop only [ex,ey]
    rtrop only [this]
  exact stable _ _ _ _ (priceTag_eq b a i) (t i)

/-- Match of rectangle masses through receipt transfers lane-averaged statistics. -/
theorem cross_report {X : Sheet p V} {Y : Sheet p W}
    (hx : ∀ v l, (X v l).On (grid G)) (hy : ∀ v l, (Y v l).On (grid receipt))
    (lx : Legal X) (ly : Legal Y)
    (h : ∀ v l w m a b, (both (X v l) (X w m) a b).val =ₐ[receipt.v]
      (both (Y v l) (Y w m) a b).val) (b a g v w) :
    (report X b a g v w / V.dim).val =ₐ[receipt.v]
      (report Y b a g v w / W.dim).val := by
  unfold report
  rw [div_eq_inv_mul,div_eq_inv_mul, ← ravg_mul _ (by legal), ← ravg_mul _ (by legal)]
  apply cross _ (by legal)
  intro
  rw [← div_eq_inv_mul, ← div_eq_inv_mul]
  exact cross_hear (hx ..) (hx ..) (hy ..) (hy ..) (h _ _ _ _) b a
