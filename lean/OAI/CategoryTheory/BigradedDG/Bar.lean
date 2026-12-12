import OAI.CategoryTheory.BigradedDG.LeftResolution

/-!
The two-sided bar complex sums over words of all lengths. Maps of its indexing data act on words,
and suitable objectwise quasi-isomorphisms induce quasi-isomorphisms of bars.
-/

/-! ## Bar in all lengths -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace BarData
variable (M : BarData)

def layer (n : ℕ) : Cochain := tensorSum M.R.C (M.L.T n)

def pairLayer (n : ℕ) (b : M.Obj) : Pairing (M.R.C b) (M.L.T n b) (M.layer n) :=
  TensorSum.wrap _ _ _

lemma layer_induction {n} (p : M.layer n → Prop) (_zero : p 0)
    (_box : ∀ a x y, p ((M.pairLayer n a).e x y)) (_add : ∀ x y, p x → p y → p (x+y)) (t) : p t :=
  TensorSum.induction p t _zero _box _add

def cases {W : Cochain} {n} (f : ∀ a, Pairing (M.R.C a) (M.L.T n a) W) : Hom (M.layer n) W :=
  TensorSum.cases f

@[simp] lemma cases_pairLayer {W : Cochain} {n} (f : ∀ a, Pairing (M.R.C a) (M.L.T n a) W)
    (a z k) : M.cases f ((M.pairLayer n a).e z k) = (f a).e z k := TensorSum.cases_wrap f a z k

/-- Multiply the first cylinder onto the right-module factor. -/
def first (n : ℕ) (b : M.Obj) :
    Pairing (M.R.C b) (M.L.T (n+1) b) (M.layer n) :=
  M.L.head (fun a => M.R.act a b) (M.pairLayer n)

@[simp] lemma first_cons (n) {a b} (z x k) :
    (M.first n b).e z ((M.L.cons n a b).e x k) =
      (M.pairLayer n a).e ((M.R.act a b).e z x) k := by rw [first,LeftModule.head_cons]

lemma first_act (n) {a b} (z x k) :
    (M.first n b).e z ((M.L.TailAction (n+1) a b).e x k) =
      (M.first n a).e ((M.R.act a b).e z x) k := by
  induction k using M.L.cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons => rw [LeftModule.act_cons,first_cons,first_cons,M.R.assoc']

/-- Horizontal bar differential (before shifts). -/
def faceSum (n) : Hom (M.layer (n+1)) (M.layer n) :=
  M.cases (fun b => (M.first n b).sub ((M.pairLayer n b).arg₂ (M.L.τ n b)))

lemma face_pairLayer (n b z k) :
    M.faceSum n ((M.pairLayer (n+1) b).e z k) =
      (M.first n b).e z k - (M.pairLayer n b).e z (M.L.τ n b k) := by
  rw [faceSum, cases_pairLayer, Pairing.e_sub, Pairing.e_arg₂]

lemma face_first (n b z k) :
    M.faceSum n ((M.first (n+1) b).e z k) = (M.first n b).e z (M.L.τ (n+1) b k) := by
  induction k using M.L.cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons => rw [first_cons,face_pairLayer,LeftModule.τ_cons,map_sub,first_act,first_cons]

def lengthComplex : DoubleComplex where
  lv := M.layer
  bd := M.faceSum
  bd_bd n x := by
    induction x using M.layer_induction with
    | _zero => simp
    | _add => simp [*]
    | _box => rw [face_pairLayer,CochainMap.map_sub,face_first,face_pairLayer,LeftModule.ττ,map_zero,sub_zero,sub_self]

/-- The whole two-sided bar. -/
def bar : Cochain := M.lengthComplex.tot

/-- Length zero as pairing into that layer. -/
def pair0 (a) : Pairing (M.R.C a) (M.L.C a) (M.layer 0) :=
  M.pairLayer 0 a

def triple {a b} (z : M.R.C b) (f : M.D.homComplex a b) (w : M.L.C a) : M.layer 1 :=
  (M.pairLayer 1 b).e z ((M.L.cons 0 a b).e f w)

lemma balance_face {a b} (z : M.R.C b) (f : M.D.homComplex a b) (w : M.L.C a) :
    M.faceSum 0 (M.triple z f w) =
      (M.pair0 a).e ((M.R.act a b).e z f) w -
      (M.pair0 b).e z ((M.L.act a b).e f w) := by

  rw [triple, face_pairLayer]
  exact congrArg₂ (·-·) (M.first_cons 0 z f w) (congrArg _ (M.L.τ_zero f w))

lemma triple_closed {a b} {z : M.R.C b} {f : M.D.homComplex a b} {w : M.L.C a}
    (h : (M.R.C b).d z = 0) (j : (M.D.homComplex a b).d f = 0) (k : (M.L.C a).d w = 0) :
    (M.layer 1).d (M.triple z f w) = 0 :=
  (M.pairLayer 1 b).deriv_closed h ((M.L.cons 0 a b).deriv_closed j k)

def inc (n) : M.layer n →ₗ[ℂ] M.bar := M.lengthComplex.inc n

lemma d_inc_zero (z) : M.bar.d (M.inc 0 z) = M.inc 0 ((M.layer 0).d z) := M.lengthComplex.d_base z

lemma d_inc_succ (n z) : M.bar.d (M.inc (n+1) z) =
    M.inc n (M.faceSum n z) + (-1 : ℂ)^(n+1) • M.inc (n+1) ((M.layer (n+1)).d z) :=
  M.lengthComplex.d_succ ..

/-- The pair at length zero in sewing. -/
def at0 (a) : Pairing (M.R.C a) (M.L.C a) M.bar :=
  (M.pair0 a).post M.lengthComplex.base

def at1 {a b} (z : M.R.C b) (f : M.D.homComplex a b) (w : M.L.C a) : M.bar :=
  M.inc 1 (M.triple z f w)

/-- Bar differential transfer for cycles of any (even mixed) degrees. -/
theorem balance_d {a b} {z : M.R.C b} {f : M.D.homComplex a b} {w : M.L.C a}
    (h : (M.R.C b).d z = 0) (j : (M.D.homComplex a b).d f = 0) (k : (M.L.C a).d w = 0) :
    M.bar.d (M.at1 z f w) =
      (M.at0 a).e ((M.R.act a b).e z f) w -
      (M.at0 b).e z ((M.L.act a b).e f w) := by
  rw [at1, d_inc_succ, M.triple_closed h j k, map_zero, smul_zero, add_zero, balance_face, map_sub]; rfl

end BarData

end

end OAI.CategoryTheory.BigradedDG

/-! ## Balance in cohomology -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace BarData
variable (M : BarData)

abbrev target : Cochain := M.bar.coh

abbrev paired (x) : Pairing (M.R.C x).coh (M.L.C x).coh M.target :=
  (M.at0 x).H

/-- Cohomological slide. -/
lemma balance {a b} (z : (M.R.C b).coh) (f : (M.D.homComplex a b).coh) (w : (M.L.C a).coh) :
    (M.paired a).e ((M.R.act a b).H.e z f) w =
    (M.paired b).e z ((M.L.act a b).H.e f w) := by
  obtain ⟨z, h, rfl⟩ := (M.R.C b).surj z
  obtain ⟨f, j, rfl⟩ := (M.D.homComplex a b).surj f
  obtain ⟨w, k, rfl⟩ := (M.L.C a).surj w
  unfold paired
  simp only [Pairing.H_cl]
  rw [M.bar.cl_eq]
  exact ⟨M.at1 z f w, M.balance_d h j k⟩

end BarData

end

end OAI.CategoryTheory.BigradedDG

/-! ## Functoriality for map of diagrams -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

structure BarMap (M N : BarData) where
  obj : M.Obj → N.Obj
  homComplex : ∀ a b, Hom (M.D.homComplex a b) (N.D.homComplex (obj a) (obj b))
  rhs : ∀ a, Hom (M.R.C a) (N.R.C (obj a))
  lhs : ∀ a, Hom (M.L.C a) (N.L.C (obj a))
  comp : ∀ {a b c} x y,
    homComplex a c ((M.D.comp a b c).e x y) = (N.D.comp _ _ _).e (homComplex b c x) (homComplex a b y)
  right_natural : ∀ {a b} z f, rhs a ((M.R.act a b).e z f) = (N.R.act _ _).e (rhs b z) (homComplex a b f)
  left_natural : ∀ {a b} f k, lhs b ((M.L.act a b).e f k) = (N.L.act _ _).e (homComplex a b f) (lhs a k)

variable {M N : BarData}
namespace BarMap
variable (W : BarMap M N)

def T : ∀ n a, Hom (M.L.T n a) (N.L.T n (W.obj a))
  | 0 => W.lhs
  | n+1 => fun b => M.L.cases fun a => ((N.L.cons n _ _).arg₁ (W.homComplex a b)).arg₂ (T n a)

@[simp] lemma T_cons (n a b x k) :
    W.T (n+1) b ((M.L.cons n a b).e x k) =
      (N.L.cons n _ _).e (W.homComplex a b x) (W.T n a k) := by rw [T,LeftModule.cases_cons]; rfl

lemma T_act (n a b x k) :
    W.T n b ((M.L.TailAction n a b).e x k) =
      (N.L.TailAction n _ _).e (W.homComplex a b x) (W.T n a k) := by
  cases n with
  | zero => exact W.left_natural x k
  | succ =>
    induction k using M.L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [LeftModule.act_cons,T_cons,T_cons,LeftModule.act_cons,W.comp]

lemma T_τ (n b k) :
    W.T n b (M.L.τ n b k) = N.L.τ n _ (W.T (n+1) b k) := by
  induction n generalizing b with
  | zero =>
    induction k using M.L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [LeftModule.τ_zero,T_act,T_cons,LeftModule.τ_zero]
  | succ n ih =>
    induction k using M.L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [LeftModule.τ_cons,T_cons,LeftModule.τ_cons,CochainMap.map_sub,T_act,T_cons,ih]

def layer (n) : Hom (M.layer n) (N.layer n) :=
  M.cases fun a => ((N.pairLayer n _).arg₁ (W.rhs a)).arg₂ (W.T n a)

@[simp] lemma layer_box (n b z k) :
    W.layer n ((M.pairLayer n b).e z k) =
      (N.pairLayer n _).e (W.rhs b z) (W.T n b k) := by rw [layer,BarData.cases_pairLayer]; rfl

lemma layer_first (n b z k) :
    W.layer n ((M.first n b).e z k) =
      (N.first n _).e (W.rhs b z) (W.T (n+1) b k) := by
  induction k using M.L.cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons => rw [BarData.first_cons,layer_box,T_cons,BarData.first_cons,W.right_natural]

lemma layer_face (n z) : W.layer n (M.faceSum n z) = N.faceSum n (W.layer (n+1) z) := by
  induction z using M.layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box =>
    rw [BarData.face_pairLayer, layer_box, BarData.face_pairLayer, CochainMap.map_sub, layer_first,
        layer_box, T_τ]

def arrow : DoubleComplex.Arrow M.lengthComplex N.lengthComplex where
  f := W.layer
  down n z := (W.layer_face n z).symm

def onBar : Hom M.bar N.bar := W.arrow.onTot

lemma onBar_inc (n x) : W.onBar (M.inc n x) = N.inc n (W.layer n x) :=
  DoubleComplex.Arrow.onTot_inc W.arrow n x

lemma onBar_at0 (a z w) : W.onBar ((M.at0 a).e z w) =
    (N.at0 _).e (W.rhs a z) (W.lhs a w) :=
  (W.onBar_inc 0 ((M.pair0 a).e z w)).trans
    (congrArg (N.inc 0) (W.layer_box 0 a z w))

/-- Transfer at length zero. -/
lemma map_pairing (a z w) :
    mapH W.onBar ((M.paired a).e z w) =
      (N.paired (W.obj a)).e (mapH (W.rhs a) z) (mapH (W.lhs a) w) := by
  obtain ⟨x, h, rfl⟩ := (M.R.C _).surj z
  obtain ⟨y, k, rfl⟩ := (M.L.C _).surj w
  unfold BarData.paired; simp only [Pairing.H_cl, mapH_cl]
  exact N.bar.cl_congr (W.onBar_at0 a x y)

variable {K : BarData} (V : BarMap N K)

protected def compose : BarMap M K where
  obj a := V.obj (W.obj a)
  homComplex a b := (V.homComplex (W.obj a) (W.obj b)).comp (W.homComplex a b)
  lhs a := (V.lhs (W.obj a)).comp (W.lhs a)
  rhs a := (V.rhs (W.obj a)).comp (W.rhs a)
  comp := by simp [W.comp,V.comp]
  right_natural := by simp [W.right_natural,V.right_natural]
  left_natural := by simp [W.left_natural,V.left_natural]

lemma compose_T (n a t) : (W.compose V).T n a t = V.T n (W.obj a) (W.T n a t) := by
  induction n generalizing a with
  | zero => rfl
  | succ _ ih =>
    induction t using M.L.cons_induction with
    | _zero => simp; rfl
    | _add => simp [*]; rfl
    | _cons =>
      have h := ih
      simp only [W.T_cons, V.T_cons, (W.compose V).T_cons]
      exact congrArg _ (h _ _)

lemma compose_layer (n t) : (W.compose V).layer n t = V.layer n (W.layer n t) := by
  induction t using M.layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box =>
    simp only [W.layer_box, V.layer_box, (W.compose V).layer_box]
    exact congrArg _ (W.compose_T V _ _ _)

lemma compose_onBar : (W.compose V).onBar = V.onBar.comp W.onBar := by
  apply M.lengthComplex.hom_ext
  intro n x
  change (W.compose V).onBar (M.inc n x) = V.onBar (W.onBar (M.inc n x))
  erw [(W.compose V).onBar_inc, W.onBar_inc, V.onBar_inc, W.compose_layer V]

protected def id (M : BarData) : BarMap M M where
  obj := _root_.id
  rhs a := (M.R.C a).id
  lhs a := (M.L.C a).id
  homComplex a b := (M.D.homComplex a b).id
  right_natural _ _ := rfl
  left_natural _ _ := rfl
  comp _ _ := rfl

lemma id_T (n a t) : (BarMap.id M).T n a t = t := by
  induction n generalizing a with
  | zero => rfl
  | succ _ ih =>
    induction t using M.L.cons_induction with
    | _zero => exact CochainMap.map_zero _
    | _add x y hx hy =>
      have u := ((BarMap.id M).T _ a).map_add x y
      exact u.trans (congrArg₂ (·+·) hx hy)
    | _cons b x y => exact ((BarMap.id M).T_cons _ b a x y).trans (congrArg _ (ih b y))

lemma id_layer (n x) : (BarMap.id M).layer n x = x := by
  induction x using M.layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box b x y => exact ((BarMap.id M).layer_box _ b x y).trans (congrArg _ (id_T n b y))

lemma id_onBar (M : BarData) : (BarMap.id M).onBar = M.bar.id := by
  apply M.lengthComplex.hom_ext
  intro n x
  change (BarMap.id M).onBar (M.inc n x) = M.inc n x
  erw [onBar_inc, id_layer]

end BarMap

end

end OAI.CategoryTheory.BigradedDG

/-! ## Sewing respects quasi-isomorphisms -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace TensorSum
variable {ι κ : Type} (r : ι → κ) (A B : ι → Cochain) (E F : κ → Cochain)
    (f : ∀ i, Hom (A i) (E (r i))) (g : ∀ i, Hom (B i) (F (r i)))

def map : Hom (tensorSum A B) (tensorSum E F) :=
  Coprod.map r (fun i => Tensor.map (f i) (g i))

lemma map_wrap (i x y) : map r A B E F f g ((wrap A B i).e x y) =
    (wrap E F (r i)).e (f i x) (g i y) := by
  rw [map, wrap, Pairing.e_post, Coprod.map_put]; rfl

lemma quasi (v : Function.Bijective r) (w : ∀ i, (f i).QuasiIso) (u : ∀ i, (g i).QuasiIso) :
    (map r A B E F f g).QuasiIso :=
  Coprod.quasi _ (B := fun j => tensor (E j) (F j)) _ v
    fun i => Tensor.quasi _ _ (w i) (u i)

lemma eq_map (p : Hom (tensorSum A B) (tensorSum E F))
    (h : ∀ i x y, p ((wrap A B i).e x y) = (wrap E F (r i)).e (f i x) (g i y)) :
    p = map r A B E F f g := by
  apply CochainMap.eq_of_apply_eq; intro t
  induction t using induction with
  | zero => simp
  | add => simp [*]
  | step => rw [h,map_wrap]

end TensorSum

namespace BarMap
variable {M N : BarData} (W : BarMap M N)

structure Quasi : Prop where
  obj : Function.Bijective W.obj
  homComplex : ∀ a b, (W.homComplex a b).QuasiIso
  r : ∀ a, (W.rhs a).QuasiIso
  l : ∀ a, (W.lhs a).QuasiIso

lemma t_quasi (u : W.Quasi) (n a) : (W.T n a).QuasiIso := by
  induction n generalizing a with
  | zero => exact u.l _
  | succ n ih =>

    let E := fun i => N.D.homComplex i (W.obj a)
    let A := fun i => M.D.homComplex i a
    have e := TensorSum.eq_map W.obj A (M.L.T n) E (N.L.T n) (fun i => W.homComplex i a) (W.T n)
      (W.T (n+1) a) (fun i => W.T_cons n i a)
    rw [e]
    exact TensorSum.quasi _ _ _ _ _ _ _ u.obj (fun i => u.homComplex i a) ih

lemma layer_quasi (u : W.Quasi) (n) : (W.layer n).QuasiIso := by
  have e := TensorSum.eq_map W.obj M.R.C (M.L.T n) N.R.C (N.L.T n) W.rhs (W.T n)
    (W.layer n) (W.layer_box n)
  rw [e]
  exact TensorSum.quasi _ _ _ _ _ _ _ u.obj u.r (W.t_quasi u n)

/-- Change-of-coefficients. In particular one can invert bar maps from a resolution of one
input. No connectivity assumption. -/
theorem quasi (u : W.Quasi) : W.onBar.QuasiIso :=
  W.arrow.quasi (W.layer_quasi u)

end BarMap

end

end OAI.CategoryTheory.BigradedDG

/-! ## Writing a layer in (ordinary) pure words -/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

inductive BarWord (D : Semicategory) : ℕ → D.Obj → D.Obj → Type
  | nil (a) : BarWord D 0 a a
  | cons {n a b c} (x : D.homComplex b c) (s : BarWord D n a b) : BarWord D (n+1) a c

namespace BarWord
variable {D : Semicategory} (L : LeftModule D)

def applyTo : {n : ℕ} → {a b : D.Obj} → BarWord D n a b → L.C a →ₗ[ℂ] L.T n b
  | 0, _, _, nil _ => LinearMap.id (M:= L.C _)
  | _+1, _a, _, cons x s => ((L.cons _ _ _).e x).comp (applyTo s)

@[simp] lemma applyTo_cons {n a b c} (x : D.homComplex b c) (s : BarWord D n a b) (u) :
    (cons x s).applyTo L u = (L.cons _ _ _).e x (s.applyTo L u) := by rw [applyTo]; rfl

@[simp] lemma applyTo_nil (a u) : (nil a).applyTo L u = (show L.T 0 a from u) := by
  rw [applyTo]; rfl

variable {M N : BarData}

def map (W : BarMap M N) : {n : ℕ} → {a b : M.Obj} →
    BarWord M.D n a b → BarWord N.D n (W.obj a) (W.obj b)
  | 0, _, _, nil _ => nil _
  | _+1, _, _, cons x s => cons (W.homComplex _ _ x) (map W s)

lemma map_useT (W : BarMap M N) {n a b} (s : BarWord M.D n a b) (z) :
    W.T n b (s.applyTo M.L z) = (map W s).applyTo N.L (W.lhs a z) := by
  induction s with
  | nil => rfl
  | cons x s h => rw [map,BarWord.applyTo_cons,W.T_cons,h,BarWord.applyTo_cons]

end BarWord

variable {D : Semicategory}

theorem LeftModule.tail_induction (L : LeftModule D) {n b} (p : L.T n b → Prop) (_zero : p 0)
    (_add : ∀ x y, p x → p y → p (x+y)) (_word : ∀ a (s : BarWord D n a b) x, p (s.applyTo L x))
    (x) : p x := by
  induction n generalizing b with
  | zero => exact _word b (.nil b) x
  | succ n ih =>
    refine L.cons_induction p _zero (fun a f t => ?_) _add x
    refine ih (b := a) (p := fun x => p ((L.cons _ a b).e f x)) (by rw [map_zero]; exact _zero)
      ?_ ?_ t
    · intro x y h k; rw [map_add]; exact _add _ _ h k
    intro c s x; rw [← s.applyTo_cons]; apply _word

namespace BarData
variable (M : BarData)

def word {n a b} (s : BarWord M.D n a b) : M.R.C b →ₗ[ℂ] M.L.C a →ₗ[ℂ] M.layer n :=
  (((M.pairLayer n b).e.flip).comp (s.applyTo M.L)).flip

lemma word_pairLayer {n a b} (s : BarWord M.D n a b) (x y) :
    M.word s x y = (M.pairLayer n b).e x (s.applyTo M.L y) := rfl

theorem word_induction {n} (p : M.layer n → Prop) (_zero : p 0)
    (_add : ∀ x y, p x → p y → p (x+y))
    (_word : ∀ a b (s : BarWord M.D n a b) x y, p (M.word s x y)) (x) : p x := by
  refine M.layer_induction p _zero (fun b z t => M.L.tail_induction (n := n) (b := b)
    (fun k => p ((M.pairLayer _ b).e z k)) ?_ ?_ (fun a s => _word a b s z) t) _add x
  · rw [map_zero]; exact _zero
  intro x y h k; rw [map_add]; exact _add _ _ h k

theorem bar_induction (p : M.bar → Prop) (_zero : p 0) (_add : ∀ x y, p x → p y → p (x+y))
    (_word : ∀ n a b (s : BarWord M.D n a b) x y, p (M.inc n (M.word s x y))) (x) : p x := by
  refine M.lengthComplex.induction p _zero (fun n t => M.word_induction (fun v => p (M.inc n v))
      (by rw [map_zero]; exact _zero) ?_ (_word n) t) _add x
  intro _ _ hp hq; rw [map_add]; exact _add _ _ hp hq

end BarData
variable {M N : BarData} (W : BarMap M N)

lemma BarMap.onBar_word {n a b} (s : BarWord M.D n a b) (x y) : W.layer n (M.word s x y) =
    N.word (s.map W) (W.rhs b x) (W.lhs a y) := by rw [BarData.word_pairLayer,W.layer_box,BarData.word_pairLayer,BarWord.map_useT]

end

end OAI.CategoryTheory.BigradedDG

/-!
## Zigzags, including localization and changes of category

A theorem for strict dg models. Given a zigzag with sewing quasi-isos on the backward steps,
transfer the evaluation, tracking a vacuum mark and slot cylinder classes at *one object* in
cohomology along the coefficients (right/left modules and cylinder). No localization
equivalences themselves are asserted here.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

universe v
variable {J : Type v}

structure BarData.InsertionData (M : BarData) (J : Type v) where
  obj : M.Obj
  right : (M.R.C obj).coh
  left : (M.L.C obj).coh
  operation : J → (M.D.homComplex obj obj).coh

variable {M N P : BarData}
namespace BarData.InsertionData
variable (t : M.InsertionData J)

/-- Vacuum and insertions. List order closest to right coefficient *first*. -/
def insertions (l : List J) : (M.R.C t.obj).coh :=
  l.foldl (fun a j => (M.R.act t.obj t.obj).H.e a (t.operation j)) t.right

def pairInserted (l : List J) : M.target := (M.paired t.obj).e (t.insertions l) t.left

end BarData.InsertionData

end

end OAI.CategoryTheory.BigradedDG

/-! ## Moving all local classes at a selected object -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex BigradedDG

noncomputable section

structure PointedPairing where
  system : BarData
  obj : system.Obj

variable {X Y Z : BarData} {M N P S : PointedPairing}

namespace PointedPairing
variable (M)

abbrev cylinder : Cochain := M.system.D.homComplex M.obj M.obj

abbrev right : Cochain := M.system.R.C M.obj

abbrev left : Cochain := M.system.L.C M.obj

abbrev endCohomology := M.cylinder.coh

abbrev rightCohomology := M.right.coh

abbrev leftCohomology := M.left.coh

abbrev rightAction : Pairing M.rightCohomology M.endCohomology M.rightCohomology :=
  (M.system.R.act M.obj M.obj).H

abbrev target := M.system.target

abbrev pairing : Pairing M.rightCohomology M.leftCohomology M.target := M.system.paired M.obj

end PointedPairing

end

end OAI.CategoryTheory.BigradedDG
