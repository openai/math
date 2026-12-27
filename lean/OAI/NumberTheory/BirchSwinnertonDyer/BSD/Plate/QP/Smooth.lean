module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.DExpr.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene

/-!
# Expression as smooth form on complex points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open BSD.Common CategoryTheory
open scoped BSD.Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
variable (X : QP R) (r : R →+* ℂ)

def inkFn (f : X.space.Func) (x : X.space.pt r) : ℂ :=
  X.space.eval x f

def strokes (f : Fin n → X.space.Func) : (X.scene r).Form :=
  pword (fun i => (X.scene r).df (X.inkFn r (f i))) Finset.univ

def inkMark (p : X.space.Func × (Fin n → X.space.Func)) : (X.scene r).Form :=
  (X.scene r).fn (X.inkFn r p.1) * X.strokes r p.2

/-- The global smooth form. -/
def ink (e : X.space.DExpr n) : (X.scene r).Form :=
  (e.map (X.inkMark r)).sum

@[simp] lemma ink_nil : X.ink r (n := n) [] = 0 := rfl

lemma ink_cons (p) (e : X.space.DExpr n) :
    X.ink r (p :: e) = X.inkMark r p + X.ink r e := by
  simp [ink]

lemma smoothAt_inkFn (f : X.space.Func) (x : X.space.pt r) :
    (X.scene r).SmoothAt (Room ℂ) (X.inkFn r f) x :=
  (X.space.hol_eval r f x).smooth

lemma good_strokes (f : Fin n → X.space.Func) (y : X.space.pt r) :
    (X.scene r).Good (X.strokes r f) y :=
  (X.scene r).good_pword fun i _ => (X.smoothAt_inkFn r (f i) y).good_df

lemma good_mark (p : X.space.Func × (Fin n → X.space.Func)) (y : X.space.pt r) :
    (X.scene r).Good (X.inkMark r p) y :=
  (X.smoothAt_inkFn r p.1 y).good_fn.mul (X.good_strokes r _ _)

lemma good_ink (w : X.space.DExpr n) (y : X.space.pt r) :
    (X.scene r).Good (X.ink r w) y := by
  induction w with
  | nil => rw [ink_nil]; exact (X.scene r).good_zero
  | cons f w ih => rw [ink_cons]; exact (X.good_mark r f y).add ih

lemma deg_strokes (f : Fin n → X.space.Func) :
    (X.scene r).Deg n (X.strokes r f) :=
  ((X.scene r).deg_pword (fun _ _ => (X.scene r).deg_df _)).congr (by simp)

lemma deg_mark (p : X.space.Func × (Fin n → X.space.Func)) :
    (X.scene r).Deg n (X.inkMark r p) :=
  (((X.scene r).deg_fn _).mul (X.deg_strokes r _)).congr (zero_add _)

lemma deg_ink (w : X.space.DExpr n) :
    (X.scene r).Deg n (X.ink r w) := by
  induction w with
  | nil => rw [ink_nil]; exact (X.scene r).total.deg_zero _
  | cons f w ih => rw [ink_cons]; exact (X.deg_mark r f).add ih

lemma pword_fin {G : Type} [Monoid G] (v : Fin n → G) :
    pword v Finset.univ = (List.ofFn v).prod := by
  rw [pword, Fin.sort_univ, List.finRange, List.map_ofFn]
  rfl

lemma d_strokes (f : Fin n → X.space.Func) :
    (X.scene r).d (X.strokes r f) = 0 := by
  funext y
  exact (X.scene r).d_pword_zero (fun i _ => (X.smoothAt_inkFn r (f i) y).good_df)
    (fun i _ => (X.smoothAt_inkFn r (f i) y).d_df)

lemma d_mark (p : X.space.Func × (Fin n → X.space.Func)) :
    (X.scene r).d (X.inkMark r p) = X.strokes r (Fin.cons p.1 p.2) := by
  rw [inkMark, (X.scene r).d_mul (fun y => (X.smoothAt_inkFn r p.1 y).good_fn) (X.good_strokes r _),
    (X.scene r).d_fn, d_strokes, mul_zero, add_zero, strokes, strokes,
    pword_fin, pword_fin, List.ofFn_succ, List.prod_cons]
  simp

lemma eval_strokes (f : Fin n → X.space.Func) (y : X.space.pt r) (v : Fin n → (X.scene r).Tx y) :
    Blade.eval (List.ofFn v) (X.strokes r f y) =
      (Matrix.of fun i j => (X.scene r).dv (X.inkFn r (f i)) y (v j)).det := by
  have h : X.strokes r f y = Blade.mono (fun i => (X.scene r).dv (X.inkFn r (f i)) y) Finset.univ :=
    (X.scene r).pword_mono fun i _ => (X.smoothAt_inkFn r (f i) y).df_apply
  rw [h, Blade.mono, pword_fin, ← Blade.wedge_apply, Blade.eval_wedge]

lemma dv_inkFn (f : X.space.Func) (x : X.space.pt r) (v : (X.scene r).Tx x) :
    (X.scene r).dv (X.inkFn r f) x v = X.space.deval x f v :=
  DFunLike.congr_fun (X.space.dv_eval x f) v

lemma ink_append (e g : X.space.DExpr n) :
    X.ink r (e ++ g) = X.ink r e + X.ink r g := by
  simp [ink]

lemma mark_one (f : Fin n → X.space.Func) :
    X.inkMark r (1, f) = X.strokes r f := by
  have h : X.inkFn r 1 = 1 := funext fun x => map_one (X.space.eval x)
  simp [inkMark, h]

lemma d_ink (e : X.space.DExpr n) :
    (X.scene r).d (X.ink r e) = X.ink r e.d := by
  induction e with
  | nil => simp
  | cons p e ih =>
    rw [ink_cons, map_add, d_mark, ih, Sch.DExpr.d_cons, ink_cons, mark_one]

/-- Evaluation formula. -/
lemma eval_ink (e : X.space.DExpr n) (x : X.space.pt r) (v : Fin n → (X.scene r).Tx x) :
    Blade.eval (List.ofFn v) (X.ink r e x) = e.alt x v := by
  induction e with
  | nil => simp
  | cons p e ih =>
    rw [ink_cons, inkMark, Stage.fn_mul, Pi.add_apply, Pi.smul_apply',
      map_add, map_smul, ih, Sch.DExpr.alt_cons, eval_strokes, ← Matrix.det_transpose]
    simp only [dv_inkFn]
    rfl

lemma alt_ink (e : X.space.DExpr n) (x : X.space.pt r) (v : Fin n → (X.scene r).Tx x) :
    Blade.alt n (X.ink r e x) v = e.alt x v :=
  (Blade.alt_apply _ v).trans (X.eval_ink r e x v)

/-- Characterization. -/
lemma eq_ink {ω : (X.scene r).Form} (e : X.space.DExpr n)
    (hdeg : (X.scene r).Deg n ω)
    (h : ∀ x (v : Fin n → (X.scene r).Tx x), Blade.alt n (ω x) v = e.alt x v) :
    ω = X.ink r e := by
  rw [← (X.scene r).deg_iff.mp hdeg, ← (X.scene r).deg_iff.mp (X.deg_ink r e)]
  funext x
  rw [Stage.part_apply, Stage.part_apply, Blade.part_eq_iff]
  intro v
  rw [h, alt_ink]

lemma ink_eq_iff (e g : X.space.DExpr n) :
    X.ink r e = X.ink r g ↔ ∀ x : X.space.pt r, e.alt x = g.alt x := by
  constructor
  · intro h x
    ext v
    rw [← alt_ink, h, alt_ink]
  · intro h
    refine X.eq_ink r _ (X.deg_ink r _) (fun x v => ?_)
    rw [alt_ink, h]

lemma ink_scale (e : X.space.DExpr n) (f : X.space.Func) :
    X.ink r (e.scale f) = (X.scene r).fn (X.inkFn r f) * X.ink r e := by
  symm
  refine X.eq_ink r _ (((X.scene r).deg_fn _).mul (X.deg_ink r e) |>.congr (zero_add _)) ?_
  intro x v
  rw [Stage.fn_mul, Pi.smul_apply', Blade.alt_apply, map_smul, eval_ink,
    Sch.DExpr.alt_scale, AlternatingMap.smul_apply]
  rfl

lemma ink_coef (e : X.space.DExpr n) (t : R) :
    X.ink r (e.coef t) = r t • X.ink r e := by
  rw [Sch.DExpr.coef, ink_scale, Stage.fn_mul]
  funext x
  rw [Pi.smul_apply', inkFn, Sch.eval_algebraMap, Pi.smul_apply]

lemma ink_zero_iff (e : X.space.DExpr n) :
    X.ink r e = 0 ↔ ∀ x : X.space.pt r, e.alt x = 0 := by
  simp only [← X.ink_nil r (n := n), ink_eq_iff, Sch.DExpr.alt_nil]

lemma ink_vanish {e : X.space.DExpr n} (h : e.Vanish) :
    X.ink r e = 0 :=
  (X.ink_zero_iff r e).mpr (h r)

lemma d_ink_zero {e : X.space.DExpr n} (h : e.Closed) :
    (X.scene r).d (X.ink r e) = 0 := by
  rw [d_ink, ink_vanish _ _ h]

lemma vanish_d {e : X.space.DExpr n} (h : e.Vanish) : e.d.Vanish := by
  intro r
  rw [← ink_zero_iff, ← d_ink, ink_vanish _ _ h, map_zero]

lemma pull_ink {Y : QP R} (u : X ⟶ Y) (e : Y.space.DExpr n) :
    (X.scene r).pull (Y.scene r).toStage (u.pt r) (Y.ink r e) =
      X.ink r (e.pull u.hom) := by
  refine X.eq_ink r _ ((Y.deg_ink r e).pull _ _) ?_
  intro x v
  rw [Stage.pull_apply, Blade.alt_pull, alt_ink, Sch.DExpr.alt_pull, u.D_pt]
  rfl

lemma ink_bc (a : R →+* S) (s : S →+* ℂ) (e : X.space.DExpr n) :
    (X.bc a).ink s (e.bc a) = X.ink (s.comp a) e := by
  symm
  refine (X.bc a).eq_ink s _ (X.deg_ink (s.comp a) e) (fun x v => ?_)
  exact (X.alt_ink (s.comp a) e x v).trans
    (DFunLike.congr_fun (e.alt_bc a x) v).symm

variable {m : ℕ}

lemma strokes_append (u : Fin n → X.space.Func) (v : Fin m → X.space.Func) :
    X.strokes r (Fin.append u v) = X.strokes r u * X.strokes r v := by
  have h (i : Fin n) : (i.castLE (Nat.le_add_right n m)) = i.castAdd m := rfl
  simp only [strokes, pword_fin]
  rw [List.ofFn_add]
  simp only [h, Fin.append_left, Fin.append_right, List.prod_append]

lemma mark_append (p : X.space.Func × (Fin n → X.space.Func))
    (q : X.space.Func × (Fin m → X.space.Func)) :
    X.inkMark r (p.1 * q.1, Fin.append p.2 q.2) = X.inkMark r p * X.inkMark r q := by
  have h : X.inkFn r (p.1 * q.1) = X.inkFn r p.1 * X.inkFn r q.1 :=
    funext fun x => map_mul (X.space.eval x) _ _
  simp only [inkMark, strokes_append, h, map_mul, ← mul_assoc]
  rw [mul_assoc _ _ (X.strokes r p.2), Stage.fn_comm _ _ (X.strokes r p.2), ← mul_assoc]

lemma ink_ofFunc (f : X.space.Func) :
    X.ink r (Sch.DExpr.ofFunc f) = (X.scene r).fn (X.inkFn r f) := by
  simp [Sch.DExpr.ofFunc, ink_cons, inkMark, strokes]

lemma ink_wedge (e : X.space.DExpr n) (g : X.space.DExpr m) :
    X.ink r (e.wedge g) = X.ink r e * X.ink r g := by
  induction e with
  | nil => simp [Sch.DExpr.wedge]
  | cons p e ih =>
    rw [Sch.DExpr.wedge, List.flatMap_cons, ink_append, ink_cons, add_mul,
      ← Sch.DExpr.wedge, ih]
    congr 1
    clear ih
    induction g with
    | nil => simp
    | cons q g ih => rw [List.map_cons, ink_cons, ink_cons, ih, mark_append, mul_add]

lemma closed_iff_ink (e : X.space.DExpr n) :
    e.Closed ↔ ∀ s : R →+* ℂ, (X.scene s).d (X.ink s e) = 0 := by
  simp only [d_ink, ink_zero_iff]
  rfl

lemma closed_wedge {e : X.space.DExpr n} {g : X.space.DExpr m}
    (he : e.Closed) (hg : g.Closed) :
    (e.wedge g).Closed := by
  rw [closed_iff_ink]
  intro r
  rw [ink_wedge, Stage.d_mul _ (X.good_ink r e) (X.good_ink r g), X.d_ink_zero r he,
    X.d_ink_zero r hg, zero_mul, mul_zero, add_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
