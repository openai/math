module

public import OAI.NumberTheory.Langlands.Charts.Volume.Subst

@[expose] public section
noncomputable section

/-!
## Shifts on terms
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

variable (V)

def shiftSubst (t : ℝ) : V.Subst .id where
  image x := V.chart (H.shift x t)
  respects h := fun w => Maps.chart h (V.theory.shift h t w)

def shAction (t : ℝ) : V.Action .id := (V.shiftSubst t).extend

variable {V}

def sh (x : V.Term A) (t : ℝ) : V.Term A := (V.shAction t).run x

@[simp] theorem sh_chart (x : H A) (t : ℝ) :
    sh (V.chart x) t = V.chart (H.shift x t) :=
  (V.shiftSubst t).run_chart x

theorem sh_zero (x : V.Term A) : sh x 0 = x := by
  refine (V.shAction 0).compare_eq .id (fun a => ?_) x
  exact (sh_chart a 0).trans (chart_eq (V.theory.shift_zero a))

theorem sh_sh (x : V.Term A) (s t : ℝ) : sh (sh x s) t = sh x (s + t) := by
  refine ((V.shAction s).seq (V.shAction t)).compare_eq (V.shAction (s+t)) (fun a => ?_) x
  change sh (sh (V.chart a) s) t = sh _ _
  rw [sh_chart, sh_chart, sh_chart]
  exact chart_eq (V.theory.shift_shift ..)

theorem sh_mono {x y : V.Term A} {s t : ℝ} (h : x ≤ y) (k : s ≤ t) :
    sh x s ≤ sh y t := by
  apply ((V.shAction s).mono h).trans
  refine (V.shAction s).compare_le (V.shAction t) (fun a => ?_) y
  change sh (V.chart a) s ≤ sh _ _
  rw [sh_chart, sh_chart]
  exact maps_aid.mp (Maps.chart .rfl (V.theory.shift_mono _ k))

theorem sh_proj (p : A.Proj B) (x : V.Term A) (t : ℝ) :
    sh (proj p x) t = proj p (sh x t) :=
  (V.shAction t).run_proj p x

theorem sh_act (e : A.Iso B) (x : V.Term A) (t : ℝ) :
    sh (act e x) t = act e (sh x t) := sh_proj e.proj x t

theorem sh_res (h : A.Same B) (x : V.Term h.sum) (t : ℝ) :
    sh (res h x) t = res h (sh x t) := by
  have e := (V.shAction t).run_res h x
  erw [Base.distribute_id, act_refl] at e
  exact e

theorem sh_block (h : A.Same B) (x : V.Term A) (y : V.Term B) (t : ℝ) :
    sh (block h x y) t = block h (sh x t) (sh y t) := by
  have e := (V.shAction t).run_block h x y
  erw [Base.distribute_id, act_refl] at e
  exact e

theorem sh_sup (x y : V.Term A) (t : ℝ) : sh (x ⊔ y) t = sh x t ⊔ sh y t :=
  (V.shAction t).run_sup x y

theorem sh_inf (x y : V.Term A) (t : ℝ) : sh (x ⊓ y) t = sh x t ⊓ sh y t :=
  (V.shAction t).run_inf x y

/-! ### Affine transformation of volume -/

theorem Action.vol_grade_run {F : Base C} (S : V.Action F)
    (h : A.Same B) (x : V.Term h.sum) :
    vol (S.run x) = vol (S.run (proj (.fst h) x)) + vol (S.run (res h x)) := by
  rw [S.run_fst, S.run_res, ← vol_grade, vol_act]

/-- An affine volume formula need only be checked on chart projections. -/
theorem Action.vol_run {F : Base C} (S : V.Action F) (a b : ℝ)
    (base : ∀ {A B : Row C} (x : H A) (p : A.Proj B),
      vol (S.run (proj p (V.chart x))) = a * V.val x p + B.dim * b)
    (x : V.Term A) :
    vol (S.run x) = a * vol x + A.dim * b := by
  obtain ⟨p, rfl⟩ := x.exists_rep
  rw [vol_term, p.factor]
  rw [eq_sub_iff_add_eq'.mpr (S.vol_grade_run ..).symm, ← proj_seq, base, base,
    Pres.vol, Pres.equation, Row.dim_sum]
  ring

theorem vol_sh (x : V.Term A) (t : ℝ) : vol (sh x t) = vol x + A.dim * t := by
  rw [← one_mul (vol x)]
  refine (V.shAction t).vol_run 1 t ?_ x
  intro B D y p
  change vol (sh (proj p (V.chart y)) t) = _
  rw [sh_proj, sh_chart, vol_proj_chart, V.shift, one_mul]

end OAI.NumberTheory.Langlands.Charts.Volume

/-!
## The ordered tensor of terms

First define right whiskering by a chart as a substitution on terms.
Next, the role of the right chart is played by a variable: this gives left
whiskering by a term as a substitution, the **ordered tensor**.

It has good functoriality, shifts and associativity, and is commutative if one
of the factors is a chart. We need not analyze change-of-order maps between
presentations: all coherence questions are settled by the comparison principle
for substitutions.
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

@[instance_reducible] def Base.left (A : Row C) : Base C where
  toAF := tLeft A.obj
  grade g := A.grade * g
  active B := (A * B).active

@[instance_reducible] def Base.right (B : Row C) : Base C where
  toAF := tRight B.obj
  grade g := g * B.grade
  active A := (A * B).active

def rightSubst (V : H.Volume) (b : H B) : V.Subst (.right B) where
  image a := V.chart (H.mul a b)
  respects h := fun w => Maps.chart (h.mul .rfl) (V.theory.mul_left h b w)

def right (V : H.Volume) (b : H B) := (V.rightSubst b).extend

theorem right_chart (a : H A) (b : H B) :
    (V.right b).run (V.chart a) = V.chart (H.mul a b) :=
  (V.rightSubst b).run_chart a

def leftSubst (x : V.Term A) : V.Subst (.left A) where
  image b := (V.right b).run x
  respects h := by
    intro b b' g w
    refine (V.right b).compare (V.right b') (fun D => D.obj ◁ₐ g)
      (fun f => (wr_seq_wl f g).trans (wl_seq_wr f g).symm) ?_ x
    intro D d
    rw [right_chart, right_chart]
    exact Maps.chart ((Row.Same.refl D).mul h) (V.theory.mul_right h d w)

def left (x : V.Term A) := (leftSubst x).extend

/-- Ordered tensor. -/
def tensor (x : V.Term A) (y : V.Term B) : V.Term (A * B) := (left x).run y

theorem tensor_chart (x : V.Term A) (b : H B) :
    tensor x (V.chart b) = (V.right b).run x :=
  (leftSubst x).run_chart b

theorem chart_mul (a : H A) (b : H B) :
    V.chart (H.mul a b) = tensor (V.chart a) (V.chart b) := by
  rw [tensor_chart, right_chart]

theorem tensor_maps_left {x : V.Term A} {x' : V.Term D} {f} (h : Maps x f x') (y : V.Term B) :
    Maps (tensor x y) (f ▷ₐ B.obj) (tensor x' y) := by
  refine (left x).compare (left x') (fun E => f ▷ₐ E.obj)
    (fun g => (wl_seq_wr f g).trans (wr_seq_wl f g).symm) ?_ y
  intro E e
  change Maps (tensor x (V.chart e)) _ (tensor x' (V.chart e))
  rw [tensor_chart, tensor_chart]
  exact (V.right e).maps h

theorem tensor_maps_right (x : V.Term A) {y : V.Term B} {y' : V.Term E} {g} (k : Maps y g y') :
    Maps (tensor x y) (A.obj ◁ₐ g) (tensor x y') :=
  (left x).maps k

theorem Maps.tensor {x : V.Term A} {x' : V.Term D} {y : V.Term B} {y' : V.Term E} {f g}
    (h : Maps x f x') (k : Maps y g y') :
    Maps (tensor x y) (f ⊗ₐ g) (tensor x' y') := by
  rw [← wr_seq_wl]
  exact (tensor_maps_left h y).seq (tensor_maps_right x' k)

theorem tensor_mono {x x' : V.Term A} {y y' : V.Term B}
    (h : x ≤ x') (k : y ≤ y') :
    tensor x y ≤ tensor x' y' := by
  have := (maps_aid.mpr h).tensor (maps_aid.mpr k)
  rw [tMap_aid] at this
  exact maps_aid.mp this

theorem act_mul (e : A.Iso D) (f : B.Iso E) (x : V.Term A) (y : V.Term B) :
    act (e.mul f) (tensor x y) = tensor (act e x) (act f y) :=
  act_eq ((Maps.act _ _).tensor (Maps.act _ _))
    ((Maps.of_act _ _).tensor (Maps.of_act _ _))

theorem act_mulSum (x : V.Term A) (h : B.Same D) (y : V.Term B) (z : V.Term D) :
    act (.mulSum _ h) (tensor x (block h y z)) =
      block ((Row.Same.refl A).mul h) (tensor x y) (tensor x z) :=
  (left x).run_block h y z

theorem act_sumMul (h : A.Same B) (x : V.Term A) (y : V.Term B) (z : V.Term D) :
    act (.sumMul h _) (tensor (block h x y) z) =
      block (h.mul .rfl) (tensor x z) (tensor y z) :=
  (Base.right D).block_of_maps (fun t => tensor t z)
    (fun w => tensor_maps_left w z) h x y

@[simp] theorem tensor_zero_zero (A B : Row C) :
    tensor (0 : V.Term A) (0 : V.Term B) = 0 := by
  have := chart_eq (V.theory.mul_origin A B)
  rwa [chart_mul] at this

theorem tensor_sup (x : V.Term A) (y y' : V.Term B) :
    tensor x (y ⊔ y') = tensor x y ⊔ tensor x y' :=
  (left x).run_sup y y'

theorem act_oneMul (x : V.Term A) : act (.oneMul _) (tensor 0 x) = x := by
  refine (left (V.chart (H.origin 1))).compare_iso .id Row.Iso.oneMul
    (fun f => tLUnit_nat f) ?_ x
  intro B b
  exact (congrArg _ (chart_mul _ _).symm).trans (act_chart_eq (V.theory.one_mul b))

theorem act_mulOne (x : V.Term A) : act (.mulOne _) (tensor x 0) = x := by
  rw [← chart_origin, tensor_chart]
  refine (V.right _).compare_iso .id Row.Iso.mulOne (fun f => tRUnit_nat f) ?_ x
  intro B b
  rw [right_chart]
  exact act_chart_eq (V.theory.mul_one b)

theorem chart_central (a : H A) (y : V.Term B) :
    act (.mulComm ..) (tensor (V.chart a) y) = tensor y (V.chart a) := by
  rw [tensor_chart]
  refine (left _).compare_iso (V.right _) (fun D => .mulComm A D)
    (fun g => tBraid_nat (aid _) g) ?_ y
  intro D d
  change act (.mulComm ..) (tensor _ _) = _
  rw [right_chart, ← chart_mul]
  exact act_chart_eq (V.theory.mul_comm ..)

theorem tensor_sh (x : V.Term A) (y : V.Term B) (s t : ℝ) :
    tensor (sh x s) (sh y t) = sh (tensor x y) (s + t) := by
  refine ((V.shAction t).seq (left (sh x s))).compare_eq
    ((left x).seq (V.shAction (s+t))) ?_ y
  intro B b
  change tensor _ (sh (V.chart b) t) = sh (tensor x _) _
  rw [sh_chart, tensor_chart, tensor_chart]
  refine ((V.shAction s).seq (V.right _)).compare_eq
    ((V.right b).seq (V.shAction (s+t))) ?_ x
  intro D d
  change (V.right _).run (sh (V.chart d) s) = sh ((V.right b).run _) _
  rw [sh_chart, right_chart, right_chart, sh_chart]
  exact chart_eq (V.theory.mul_shift ..)

theorem sh_tensor_left (x : V.Term A) (y : V.Term B) (t : ℝ) :
    tensor (sh x t) y = sh (tensor x y) t := by
  simpa [sh_zero] using tensor_sh x y t 0

theorem sh_tensor_right (x : V.Term A) (y : V.Term B) (t : ℝ) :
    tensor x (sh y t) = sh (tensor x y) t := by
  simpa [sh_zero] using tensor_sh x y 0 t

theorem act_mulAssoc (x : V.Term A) (y : V.Term B) (z : V.Term D) :
    act (.mulAssoc ..) (tensor (tensor x y) z) = tensor x (tensor y z) := by
  refine (left (tensor x y)).compare_iso ((left y).seq (left x))
    (fun D => .mulAssoc A B D) ?_ ?_ z
  · intro D E f
    simpa only [tMap_aid] using! tAssoc_nat (aid A.obj) (aid B.obj) f
  intro D d
  change act (.mulAssoc ..) (tensor (tensor x y) (V.chart d)) = tensor x (tensor y _)
  rw [tensor_chart, tensor_chart]
  refine ((left x).seq (V.right d)).compare_iso ((V.right d).seq (left x))
    (fun B => .mulAssoc A B D) (fun f => tAssoc_nat (aid _) f (aid _)) ?_ y
  intro B b
  change act (.mulAssoc ..) ((V.right d).run (tensor x (V.chart b))) =
    tensor x ((V.right d).run (V.chart b))
  rw [tensor_chart, right_chart, tensor_chart]
  refine ((V.right b).seq (V.right d)).compare_iso (V.right _)
    (fun A => .mulAssoc A B D) ?_ ?_ x
  · intro E F f
    simpa only [tMap_aid] using! tAssoc_nat f (aid B.obj) (aid D.obj)
  intro A a
  change act _ ((V.right d).run ((V.right b).run (V.chart a))) = _
  rw [right_chart, right_chart, right_chart]
  exact act_chart_eq (V.theory.mul_assoc ..)

/-! ### Grading behavior -/

theorem tensor_proj (x : V.Term A) (p : B.Proj D) (y : V.Term B) :
    tensor x (proj p y) = proj ((Row.Proj.refl A).mul p) (tensor x y) :=
  (left x).run_proj p y

/-- Two simultaneous projections, if the second input is a chart. -/
theorem proj_tensor_proj (p : A.Proj D) (x : V.Term A) (q : B.Proj E) (b : H B) :
    tensor (proj p x) (proj q (V.chart b)) = proj (p.mul q) (tensor x (V.chart b)) := by
  rw [tensor_proj, tensor_chart, tensor_chart, (V.right b).run_proj, ← proj_seq]
  congr 1
  exact Row.Proj.ext (wr_seq_wl _ _)

theorem proj_tensor_projected (p : A.Proj D) (x : V.Term A) (q : B.Proj E) (b : H B) :
    tensor (proj p x) (proj q (V.chart b)) =
      proj (p.mul (.refl E)) (tensor x (proj q (V.chart b))) := by
  rw [proj_tensor_proj, tensor_proj, ← proj_seq]
  congr 1
  exact Row.Proj.ext (wl_seq_wr _ _).symm

theorem vol_tensor_projected (p : A.Proj D) (a : H A) (q : B.Proj E) (b : H B) :
    vol (tensor (proj p (V.chart a)) (proj q (V.chart b))) =
      E.dim * V.val a p + D.dim * V.val b q := by
  rw [proj_tensor_proj, ← chart_mul, vol_proj_chart, V.mul]

theorem vol_tensor_chart (x : V.Term A) (b : H B) :
    vol (tensor x (V.chart b)) = B.dim * vol x + A.dim * vol (V.chart b) := by
  rw [tensor_chart, vol_chart]
  refine (V.right b).vol_run _ _ (fun a p => ?_) x
  have := vol_tensor_projected (V := V) p a (.refl B) b
  rwa [proj_refl, tensor_chart] at this

namespace Base

variable (F : Base C)

theorem proj_fst_distribute (h : A.Same B) (y : V.Term (F.row h.sum)) :
    Volume.proj (.fst (F.same h)) (act (F.distribute h) y) =
      Volume.proj (F.proj (.fst h)) y := by
  rw [act, ← proj_seq]
  congr 1
  exact Row.Proj.ext (F.bipIso_hom_fst ..)

variable (g : ∀ {A : Row C}, V.Term A → V.Term (F.row A))
    (hg : ∀ {A B : Row C} {x : V.Term A} {y : V.Term B} {f}, Maps x f y →
      Maps (g x) (F.map f) (g y))

include hg

theorem fst_le (h : A.Same B) (x : V.Term h.sum) :
    Volume.proj (.fst (F.same h)) (act (F.distribute h) (g x)) ≤
      g (Volume.proj (.fst h) x) := by
  rw [proj_fst_distribute, proj_le_iff]
  exact hg (Maps.proj (.fst h) x)

theorem res_le (h : A.Same B) (x : V.Term h.sum) :
    g (res h x) ≤ res (F.same h) (act (F.distribute h) (g x)) := by
  rw [le_res_iff]
  have e := (hg (Maps.res h x)).seq (Maps.act (F.distribute h) _)
  exact (show _ = _ from F.bipIso_inr_hom _ _) ▸ e

end Base

theorem fst_tensor_projected (h : A.Same B) (x : V.Term h.sum) (q : D.Proj E) (b : H D) :
    proj (.fst (h.mul .rfl)) (act (.sumMul h E) (tensor x (proj q (V.chart b)))) =
      tensor (proj (.fst h) x) (proj q (V.chart b)) := by
  rw [proj_tensor_projected]
  exact (Base.right E).proj_fst_distribute h _

theorem res_tensor_le (h : A.Same B) (x : V.Term h.sum) (z : V.Term D) :
    tensor (res h x) z ≤ res (h.mul .rfl) (act (.sumMul h D) (tensor x z)) :=
  (Base.right D).res_le (fun t => tensor t z) (fun w => tensor_maps_left w z) h x

/-- The flipped product with a fixed term. -/
def flip (y : V.Term B) (x : V.Term A) := act (.mulComm ..) (tensor x y)

theorem flip_maps (y : V.Term B) {x : V.Term A} {x' : V.Term D} {f} (w : Maps x f x') :
    Maps (flip y x) (B.obj ◁ₐ f) (flip y x') := by
  have k := (Maps.of_act (.mulComm ..) _).seq
    ((tensor_maps_left w y).seq (Maps.act (.mulComm ..) _))
  unfold flip
  convert k using 1
  change _ = (tBraid A.obj B.obj).inv ≫ₐ f ▷ₐ B.obj ≫ₐ (tBraid ..).hom
  rw [tBraid_nat, IsoA.inv_hom_seq]

end OAI.NumberTheory.Langlands.Charts.Volume
