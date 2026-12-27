module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.QMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Functors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive

/-!
# Shape, tensor and index operations on finite matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}
variable {I J : Type*} {b : PMBase W I}
open Log

namespace QMat

variable {U V X Y Z : QShape b}

section Rearrange

variable (U V)
variable (σ : ∀ i, V.sh i → U.sh i → Y.sh i × X.sh i)

/-- Rearrange the entries. -/
def arranged (a : PMMF W Y.sh X.sh) : PMMF W V.sh U.sh :=
  fun i x y => a i (σ i x y).1 (σ i x y).2

omit [CostLinear ℝ C] in
lemma envelope_arranged {a : PMMF W Y.sh X.sh} {w : I → ℝ}
    (ha : PMBase.Envelope b.u b.neg b.pos w a) :
    PMBase.Envelope b.u b.neg b.pos w (arranged U V σ a) := by
  obtain ⟨B,hB,h⟩ := ha
  exact ⟨_, hB, h.entryAt (fun e : Σ i, V.sh i × U.sh i => e.1)
    (fun e => (σ e.1 e.2.1 e.2.2).1) (fun e => (σ e.1 e.2.1 e.2.2).2)⟩

lemma good_arranged {a : PMMF W Y.sh X.sh} (ha : b.ctrl.Good a) :
    b.ctrl.Good (arranged U V σ a) :=
  ⟨V.size, U.size, fun _ _ _ => ha.mem _ _ _, envelope_arranged _ _ _ ha.wt⟩

lemma small_arranged {a : PMMF W Y.sh X.sh} (ha : b.ctrl.Small a) :
    b.ctrl.Small (arranged U V σ a) := by
  obtain ⟨c,hc,h⟩ := ha.wt
  exact ⟨good_arranged _ _ _ ha.good, c,hc,envelope_arranged _ _ _ h⟩

def arrange (f : QMat X Y) : QMat U V :=
  lift (fun _ ha => mk _ (good_arranged U V σ ha))
    (fun _ _ _ _ h => (mk_eq_iff ..).mpr (small_arranged U V σ h)) f

lemma Represents.arrange {f : QMat X Y} {a} (h : f.Represents a) :
    (f.arrange U V σ).Represents (arranged U V σ a) := by
  rw [← h.mk_eq]
  exact ⟨good_arranged U V σ h.good, rfl⟩

lemma Supported.arrange {S} {f : QMat X Y} (hf : Supported S f) :
    Supported S (f.arrange U V σ) := by
  obtain ⟨a,ha,ea⟩ := hf
  exact ⟨_, ha.arrange U V σ, fun _ _ _ => ea _ _ _⟩

@[simp] lemma arrange_zero : arrange U V σ 0 = 0 := rfl

lemma arrange_add (f g : QMat X Y) :
    (f+g).arrange U V σ = f.arrange U V σ + g.arrange U V σ := by
  induction f using induction; induction g using induction; rfl

lemma arrange_sub (f g : QMat X Y) :
    (f-g).arrange U V σ = f.arrange U V σ - g.arrange U V σ := by
  induction f using induction; induction g using induction; rfl

lemma arrange_neg (f : QMat X Y) :
    (-f).arrange U V σ = -(f.arrange U V σ) := by
  induction f using induction; rfl

end Rearrange

/-- Transpose. -/
def t (f : QMat X Y) : QMat Y X :=
  f.arrange Y X fun _ x y => (y,x)

lemma Represents.t {f : QMat X Y} {a} (h : f.Represents a) :
    f.t.Represents (fun i => (a i).transpose) :=
  h.arrange Y X fun _ x y => (y,x)

lemma Supported.t {S} {f : QMat X Y} (hf : Supported S f) :
    Supported S f.t :=
  hf.arrange Y X _

@[simp] lemma zero_t : (0 : QMat X Y).t = 0 := rfl

@[simp] lemma t_t (f : QMat X Y) : f.t.t = f := by
  induction f using induction; rfl

lemma t_injective : Function.Injective (t : QMat X Y → QMat Y X) :=
  Function.LeftInverse.injective t_t

lemma add_t (f g : QMat X Y) : (f+g).t = f.t + g.t := arrange_add ..
lemma sub_t (f g : QMat X Y) : (f-g).t = f.t - g.t := arrange_sub ..
lemma neg_t (f : QMat X Y) : (-f).t = -f.t := arrange_neg ..

/-- Product with opposite coefficient order. -/
def rev (f : QMat Y Z) (g : QMat X Y) : QMat X Z :=
  (g.t * f.t).t

lemma Supported.rev {S} {f : QMat Y Z} {g : QMat X Y}
    (hf : Supported S f) (hg : Supported S g) : Supported S (f.rev g) :=
  (hg.t.mul hf.t).t

/-- Kronecker product in specified order (no commutation required). -/
def tensor (f : QMat X Y) (g : QMat U V) : QMat (X*U) (Y*V) :=
  Proj.Hom.lift₂ (fun a c => mk (a.mat.kron c.mat) (b.good_kron a.good c.good))
    (fun _ c _ h => (mk_eq_iff ..).mpr (by
      rw [Control.Rel, ← MF.sub_kron]
      exact b.small_kron h c.good))
    (fun a _ _ h => (mk_eq_iff ..).mpr (by
      rw [Control.Rel, ← MF.kron_sub]
      exact b.kron_small a.good h))
    f.arrow g.arrow

lemma Represents.tensor {f : QMat X Y} {g : QMat U V} {a c}
    (hf : f.Represents a) (hg : g.Represents c) :
    (f.tensor g).Represents (a.kron c) := by
  rw [← hf.mk_eq, ← hg.mk_eq]
  exact ⟨b.good_kron hf.good hg.good, rfl⟩

lemma Supported.tensor {S} {f : QMat X Y} {g : QMat U V}
    (hf : Supported S f) (hg : Supported S g) : Supported S (f.tensor g) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨c,hc,ec⟩ := hg
  exact ⟨_, ha.tensor hc, fun _ _ _ =>
    (Formal.support S).mul_mem (ea _ _ _) (ec _ _ _)⟩

lemma tensor_sub (f : QMat X Y) (g h : QMat U V) :
    f.tensor (g-h) = f.tensor g - f.tensor h :=
  let a := f.represents_mat
  let c := g.represents_mat
  let d := h.represents_mat
  (a.tensor (c.sub d)).eq ((a.tensor c).sub (a.tensor d)) (MF.kron_sub ..)

/-- Convert to a column. -/
def column (f : QMat X Y) : QMat 1 (Y*X) :=
  f.arrange 1 (Y*X) fun _ z _ => z

/-- Convert to a row (shape Y × X as for column). -/
def row (f : QMat X Y) : QMat (Y*X) 1 :=
  f.column.t

lemma Represents.column {f : QMat X Y} {a} (h : f.Represents a) :
    f.column.Represents (fun i z _ => a i z.1 z.2) :=
  h.arrange 1 (Y*X) fun _ z _ => z

lemma Represents.row {f : QMat X Y} {a} (h : f.Represents a) :
    f.row.Represents (fun i _ z => a i z.1 z.2) :=
  h.column.t

lemma Supported.column {S} {f : QMat X Y} (h : Supported S f) :
    Supported S f.column :=
  h.arrange ..

lemma Supported.row {S} {f : QMat X Y} (h : Supported S f) :
    Supported S f.row :=
  h.column.t

def ofColumn (f : QMat 1 (Y*X)) : QMat X Y :=
  f.arrange X Y fun _ y x => ((y,x), ())

def ofRow (f : QMat (Y*X) 1) : QMat X Y :=
  f.t.ofColumn

@[simp] lemma ofColumn_column (f : QMat X Y) : f.column.ofColumn = f := by
  induction f using induction; rfl

@[simp] lemma column_ofColumn (f : QMat 1 (Y*X)) : f.ofColumn.column = f := by
  induction f using induction; rfl

@[simp] lemma ofRow_row (f : QMat X Y) : f.row.ofRow = f := by
  simp [ofRow,row]

@[simp] lemma row_ofRow (f : QMat (Y*X) 1) : f.ofRow.row = f := by
  simp [ofRow,row]

end QMat

variable {b' : PMBase W J} {r : J → I}

@[instance_reducible]
def QShape.pull (h : Reindex b.ctrl r b'.ctrl) (X : QShape b) : QShape b' :=
  ⟨_, h.size X.size⟩

namespace QMat

variable {U V X Y Z : QShape b}
variable (h : Reindex b.ctrl r b'.ctrl)

def pull (f : QMat X Y) : QMat (X.pull h) (Y.pull h) :=
  h.functor.map f.arrow

lemma Represents.pull {f : QMat X Y} {a} (hf : f.Represents a) :
    (f.pull h).Represents (a.pull r) := by
  rw [← hf.mk_eq]
  exact ⟨h.good hf.good, rfl⟩

lemma Supported.pull {S} {f : QMat X Y} (hf : Supported S f) :
    Supported S (f.pull h) := by
  obtain ⟨a,ha,ea⟩ := hf
  exact ⟨_,ha.pull h,fun _ _ _ => ea _ _ _⟩

@[simp] lemma pull_zero : pull h (0 : QMat X Y) = 0 := rfl
@[simp] lemma pull_one : pull h (1 : QMat X X) = 1 := rfl
lemma pull_mul (f : QMat Y Z) (g : QMat X Y) :
    (f*g).pull h = f.pull h * g.pull h :=
  h.functor.map_comp g.arrow f.arrow
lemma pull_add (f g : QMat X Y) :
    (f+g).pull h = f.pull h + g.pull h :=
  h.functor.map_add (f := f.arrow) (g := g.arrow)
lemma pull_sub (f g : QMat X Y) :
    (f-g).pull h = f.pull h - g.pull h :=
  h.functor.map_sub (f := f.arrow) (g := g.arrow)
lemma pull_neg (f : QMat X Y) : (-f).pull h = -(f.pull h) :=
  h.functor.map_neg (f := f.arrow)

lemma pull_t (f : QMat X Y) : f.t.pull h = (f.pull h).t := by
  induction f using induction; rfl

lemma pull_rev (f : QMat Y Z) (g : QMat X Y) :
    (f.rev g).pull h = (f.pull h).rev (g.pull h) := by
  simp only [rev,pull_t,pull_mul]

lemma pull_arrange (σ : ∀ i, V.sh i → U.sh i → Y.sh i × X.sh i) (f : QMat X Y) :
    (f.arrange U V σ).pull h =
      (f.pull h).arrange (U.pull h) (V.pull h) (fun j => σ (r j)) := by
  induction f using induction; rfl

lemma pull_tensor (f : QMat X Y) (g : QMat U V) :
    (f.tensor g).pull h = (f.pull h).tensor (g.pull h) := by
  induction f using induction; induction g using induction; rfl

lemma pull_column (f : QMat X Y) :
    f.column.pull h = (f.pull h).column :=
  pull_arrange h ..

lemma pull_row (f : QMat X Y) :
    f.row.pull h = (f.pull h).row := by
  induction f using induction; rfl

lemma pull_ambient {A B : b.Cat} (f : A ⟶ B) :
    (ambient f).pull h = ambient (h.functor.map f) := by
  induction f using Proj.Hom.induction
  rw [ambient_rep, Reindex.map_arrow, ambient_rep]; rfl

lemma pull_pull {K : Type*} {b'' : PMBase W K} {s : K → J}
    (g : Reindex b'.ctrl s b''.ctrl) (f : QMat X Y) :
    (f.pull h).pull g = f.pull (h.trans g) := by
  induction f using induction; rfl

lemma pull_id (e : Reindex b.ctrl (fun i => i) b.ctrl) (f : QMat X Y) :
    f.pull e = f := by
  induction f using induction; rfl

section Select

/-- Coordinate pullback. -/
def select (f : ∀ i, Y.sh i → X.sh i) : QMat X Y :=
  mk _ (b.ctrl.good_select Y.size X.size f)

/-- Coordinate pushforward. -/
def push (f : ∀ i, X.sh i → Y.sh i) : QMat X Y :=
  mk _ (b.ctrl.good_insert X.size Y.size f)

lemma Represents.select (f : ∀ i, Y.sh i → X.sh i) :
    (QMat.select f).Represents (MF.select _ f) :=
  represents_mk ..

lemma Represents.push (f : ∀ i, X.sh i → Y.sh i) :
    (QMat.push f).Represents (MF.insert _ f) :=
  represents_mk ..

@[simp] lemma select_t (f : ∀ i, Y.sh i → X.sh i) :
    (select f).t = push f := rfl

@[simp] lemma push_t (f : ∀ i, X.sh i → Y.sh i) :
    (push f).t = select f := rfl

lemma Supported.select {S} (f : ∀ i, Y.sh i → X.sh i) :
    Supported S (QMat.select f) := by
  refine ⟨_,.select f,fun i x y => ?_⟩
  rw [MF.select_apply]; split
  · exact (Formal.support S).one_mem
  · exact (Formal.support S).zero_mem

lemma Supported.push {S} (f : ∀ i, X.sh i → Y.sh i) :
    Supported S (QMat.push f) :=
  (Supported.select f).t

lemma pull_select (f : ∀ i, Y.sh i → X.sh i) :
    (select f).pull h = select (fun j => f (r j)) := rfl

lemma pull_push (f : ∀ i, X.sh i → Y.sh i) :
    (push f).pull h = push (fun j => f (r j)) := rfl

lemma select_push (f : ∀ i, X.sh i → Y.sh i) (hf : ∀ i, Function.Injective (f i)) :
    select f * push f = 1 :=
  ((Represents.select f).mul (.push f)).eq .one
    (MF.select_insert_inj _ hf)

end Select

end QMat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
