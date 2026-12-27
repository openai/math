module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Redepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Panel.Precision

/-!
# Squashing a prefix to zero

If a family of matrices has propagation of delay ≥ log 2 on nonnegative
depths, squashing all depths below a cutoff to depth zero still gives propagation
with the same delay label and twice the budget. The cutoff should have moderate
growth for format and parameter purposes. This is the source of the "gap" in
the low-degree long-window model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Real

variable {C : Type*} {I : Type}
namespace Squash

def depth (k d : ℤ) := if 0 ≤ d ∧ d < k then 0 else d

theorem nonneg {k d} (hd : 0 ≤ d) : 0 ≤ depth k d := by
  unfold depth; split <;> omega

theorem eq_zero {k d} (hd : 0 ≤ d) (hk : 0 < k) :
    depth k d = 0 ↔ d < k := by unfold depth; split <;> omega

theorem le (k d) : depth k d ≤ d := by unfold depth; split <;> omega

theorem dist (k d) : d ≤ depth k d + |k| := by unfold depth; simp only [abs_eq_max_neg]; split <;> omega

abbrev label (k : ℤ) : Redepth where
  d := depth k
  k := k
  near x := by
    dsimp [depth]
    simp only [abs_eq_max_neg]
    split <;> omega

variable (k : ℤ) (X : Shape)

abbrev shape : Shape := (label k).shape X

theorem shape_nonneg (h : X.Nonneg) : (shape k X).Nonneg :=
  fun x => nonneg (h x)

abbrev seq (k : ℤ) (A : DSeq C) : DSeq C :=
  ⟨shape k A.toShape,A.obj⟩

variable {u : I → ℝ}

theorem format {k : I → ℤ} {X : I → Shape}
    (hk : Moderate u (fun i => k i)) (hx : Format u X) :
    Format u (fun i => shape (k i) (X i)) :=
  Redepth.format (r := fun i => label (k i)) hk hx

theorem phi {l : Label} (h : log 2 ≤ l.a) {x y : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    l.phi x y ≤ (Panel.twice l).phi (depth k x) (depth k y) := by
  rw [Label.phi,Label.phi, l.s_of_nonneg (by exact_mod_cast hy),
    (Panel.twice l).s_of_nonneg (by exact_mod_cast nonneg (k := k) hy),
    neg_le_neg_iff]
  change max ((depth k x : ℝ) - exp (-l.a) * depth k y) 0 / (2 * l.K) ≤ _
  rw [show ∀ z : ℝ, z / (2*l.K) = z/2/l.K by intros; ring]
  apply div_le_div_of_nonneg_right _ l.pos.le
  rw [div_le_iff₀ zero_lt_two]
  refine max_le ?_ (by positivity)
  by_cases wx : x < k
  · have wy : 0 ≤ (depth k y : ℝ) := by exact_mod_cast nonneg hy
    rw [depth, _root_.ite_eq_left ⟨hx,wx⟩, Int.cast_zero]
    exact (sub_nonpos.mpr (by positivity)).trans (by positivity)
  rw [depth, _root_.ite_eq_right (by omega)]
  have g := le_max_left ((x:ℝ) - exp (-l.a) * y) 0
  rw [depth]; split
  next wy =>
    rw [Int.cast_zero, mul_zero, sub_zero]
    have he : exp (-l.a) ≤ 1/2 := by
      simpa [exp_neg, one_div, Real.exp_log zero_lt_two] using exp_le_exp.mpr (neg_le_neg h)
    have gy := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ y by exact_mod_cast hy)
    have : (y:ℝ) ≤ x := by exact_mod_cast show y ≤ x by omega
    linarith
  · linarith [le_max_right ((x:ℝ)-exp (-l.a) * y) 0]

variable [Category* C] [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R] {S : WSys.{0} C R} [S.Law]

abbrev mat {X Y : DSeq C} (F : Mat X Y) : Mat (seq k X) (seq k Y) := .of F.ent

theorem weight {z : I → R} {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    {k : I → ℤ} {l : I → Label} {w : I → ℝ}
    (hk : Moderate u (fun i => k i)) (hd : ∀ i, log 2 ≤ (l i).a)
    (hx : ∀ i, (X i).Nonneg) (hy : ∀ i, (Y i).Nonneg)
    (h : DWt S u l z w F) :
    DWt S u (fun i => Panel.twice (l i)) z w (fun i => mat (k i) (F i)) := by
  refine ⟨format hk h.source,format hk h.target, Panel.regular_twice h.regular,?_⟩
  let r (e : MEntry (fun i => seq (k i) (X i)) (fun i => seq (k i) (Y i))) :
    MEntry X Y := ⟨e.i,e.x,e.y⟩
  refine ((h.entries.reindex r).mono (Redepth.push hk hk)).of_le (fun e => ?_)
  exact add_le_add le_rfl (phi (k _) (hd _) (hx _ _) (hy _ _))


end Squash

variable [Category* C] [Preadditive C] [CostCat C] {u : I → ℝ}

/-! ## Propagator construction from depth-loss bounds -/

def level (m : ℝ) : Label :=
  Label.single 0 (1 + |m|) (by positivity)

theorem pw_of_drop {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    (hx : Format u (fun i => (X i).toShape))
    (hy : Format u (fun i => (Y i).toShape))
    (h : Weight (Entry.param u) (fun _ => 0)
      (fun e : MEntry X Y => F e.i e.y e.x))
    {m : I → ℝ} (hm : Moderate u m)
    (drop : ∀ i y x, F i y x ≠ 0 → ((X i).d x : ℝ) ≤ (Y i).d y + m i) :
    PWt u (fun i => level (m i)) (fun _ => 0) F := by
  refine ⟨hx,hy,⟨.const ..,.const ..,hm⟩,?_⟩
  let S := {e : MEntry X Y // F e.i e.y e.x ≠ 0}
  refine WSys.Good.of_support (Subtype.val : S → _) (fun _ he => ⟨⟨_,he⟩,rfl⟩) ?_
  apply of_weight
  refine (h.reindex Subtype.val).of_le_add (.const _ 1) (fun ⟨e,he⟩ => ?_)
  have hxy : (e.dx : ℝ) ≤ e.dy + m e.i := drop _ _ _ he
  simp [level,Label.single,Label.phi,Label.s]

  rw [div_le_iff₀ (by positivity), one_mul]
  exact max_le (by linarith [le_abs_self (m e.i)]) (by positivity)


theorem wiring {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (h : ∀ i, f i ≠ 0 → ∃ e, f i = eqToHom e) : Weight u (fun _ => 0) f := by
  have h0 {A B : C} (e : A = B) : ocost (eqToHom e) 0 = 0 := by
    subst B; exact ocost_id _ le_rfl
  refine weight_iff.mpr ⟨0, fun i _ _ => ?_⟩
  by_cases g : f i = 0
  · rw [g]; simp
  · obtain ⟨_,e⟩ := h i g
    rw [e]; simp [h0]

theorem pw_wire {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    (hx : Format u (fun i => (X i).toShape))
    (hy : Format u (fun i => (Y i).toShape))
    {m : I → ℝ} (hm : Moderate u m)
    (h : ∀ i y x, F i y x ≠ 0 → ((X i).d x : ℝ) ≤ (Y i).d y + m i ∧
      ∃ e, F i y x = eqToHom e) :
    PWt u (fun i => level (m i)) (fun _ => 0) F :=
  pw_of_drop hx hy (wiring fun _ he => (h _ _ _ he).2) hm fun _ _ _ he => (h _ _ _ he).1


namespace Panel
variable {u : Profile I}
variable {X Y : Panel C u}
theorem hom_level (f : X ⟶ Y) {m : I → ℝ} (hm : Moderate u m)
    (h : ∀ i y x, f.mat i y x ≠ 0 →
      ((X.seq i).d x : ℝ) ≤ (Y.seq i).d y + m i) :
    PWt u (fun i => level (m i)) (fun _ => 0) f.mat := by
  obtain ⟨_,hf⟩ := f.bound
  exact pw_of_drop X.format Y.format hf.entries_weak hm h

theorem hom_basic (f : X ⟶ Y)
    (h : ∀ i y x, f.mat i y x ≠ 0 → (X.seq i).d x ≤ (Y.seq i).d y) :
    PWt u (fun _ => Label.basic) (fun _ => 0) f.mat := by
  simpa [level,Label.basic] using hom_level f (.const _ 0)
    (fun i y x e => by simpa using h i y x e)

variable {k : I → ℤ} (hk : Moderate u (fun i => k i))

abbrev squash (X : Panel C u) (hk : Moderate u (fun i => k i)) :=
  of u (fun i => Squash.seq (k i) (X.seq i)) (Squash.format hk X.format)

abbrev bury (X : Panel C u) : X ⟶ X.squash hk :=
  mkHom (fun i => .of (Mat.id (X.seq i)).ent) (pw_wire X.format
    (X.squash hk).format hk.abs (by
      intro i y x
      obtain rfl|h := eq_or_ne x y
      · exact fun _ => ⟨by exact_mod_cast Squash.dist (k i) _,rfl,Mat.id_self _⟩
      · exact fun e => (e (Mat.id_ne h.symm)).elim))


abbrev liftOut (X : Panel C u) : X.squash hk ⟶ X :=
  mkHom (fun i => .of (Mat.id (X.seq i)).ent) (pw_wire (X.squash hk).format
    X.format (.const _ 0) (by
      intro i y x
      obtain rfl|h := eq_or_ne y x
      · exact fun _ => ⟨by rw [add_zero]; exact_mod_cast Squash.le (k i) _,rfl,Mat.id_self _⟩
      · exact fun e => (e (Mat.id_ne h)).elim))

variable (X)
@[reassoc (attr := simp)]
theorem bury_liftOut : X.bury hk ≫ X.liftOut hk = 𝟙 X :=
  mat_ext (fun i y x => congrArg (fun m => m.ent y x) (Mat.id_comp (Mat.id (X.seq i))))

@[reassoc (attr := simp)]
theorem liftOut_bury : X.liftOut hk ≫ X.bury hk = 𝟙 _ :=
  mat_ext (fun i y x => congrArg (fun m => m.ent y x) (Mat.id_comp (Mat.id (X.seq i))))

theorem comp_bury (g : Y ⟶ X) (i y x) :
    (g ≫ X.bury hk).mat i y x = g.mat i y x :=
  congrArg (fun m => m.ent y x) (Mat.comp_id (g.mat i))

theorem liftOut_comp (g : X ⟶ Y) (i y x) :
    (X.liftOut hk ≫ g).mat i y x = g.mat i y x :=
  congrArg (fun m => m.ent y x) (Mat.id_comp (g.mat i))

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
