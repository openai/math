module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Telescope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cross

/-!
# Cargo: univariate matrices both finite and analytic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open RMat

structure Port where
  list : RList
  slope : Slope

def Port.level (X : Port) : X.list → ℝ :=
  X.list.level X.slope

/-- A coupled matrix, finite unscaled and analytic tilted. -/
structure Cargo (W : C) (X Y : Port) where
  fin : CQ W X.list Y.list
  actual : RM W X.list Y.list
  follows : CutOf fin (actual.mat.tilt (-X.level) (-Y.level))

namespace Cargo

variable {X Y Z U : Port}

def raw (f : Cargo W X Y) : RMat W X.list Y.list :=
  f.actual.mat.tilt (-X.level) (-Y.level)

lemma tilt (f : Cargo W X Y) : f.raw.tilt X.level Y.level = f.actual.mat :=
  tilt_neg_tilt ..

lemma cut (f : Cargo W X Y) : CutOf f.fin f.raw := f.follows

lemma repr (f : Cargo W X Y) : f.fin.Represents (compress f.raw) :=
  f.cut.repr

lemma gap_decay (f : Cargo W X Y) : Decay 0 (gap _ _ 1) f.raw :=
  f.cut.forward

lemma compatible (f : Cargo W X Y) : Compatible f.fin :=
  f.cut.compatible

lemma fin_injective : Function.Injective (fin : Cargo W X Y → _) := by
  rintro ⟨a,b,h⟩ ⟨_,b',h'⟩ rfl
  have : b = b' := RM.mat_injective (tilt_injective _ _ (h.faithful h'))
  cases this
  rfl

lemma actual_injective : Function.Injective (actual : Cargo W X Y → _) := by
  rintro ⟨a,b,h⟩ ⟨a',_,h'⟩ rfl
  cases h.unique h'
  rfl

lemma cut_congr {X' Y' : RList} {F : CQ W X' Y'} {f g}
    (h : CutOf F f) (e : g = f) : CutOf F g := e.symm ▸ h

instance : Zero (Cargo W X Y) where
  zero := ⟨0,0,cut_congr CutOf.zero (zero_tilt _ _)⟩

instance : Add (Cargo W X Y) where
  add f g := ⟨f.fin+g.fin, f.actual+g.actual,
    cut_congr (f.follows.add g.follows) (add_tilt _ _ _ _)⟩

instance : Neg (Cargo W X Y) where
  neg f := ⟨-f.fin,-f.actual, cut_congr f.follows.neg (neg_tilt _ _ _)⟩

instance : Sub (Cargo W X Y) where
  sub f g := ⟨f.fin-g.fin, f.actual-g.actual,
    cut_congr (f.follows.sub g.follows) (sub_tilt _ _ _ _)⟩

instance : HMul (Cargo W Y Z) (Cargo W X Y) (Cargo W X Z) where
  hMul f g := ⟨f.fin*g.fin, f.actual*g.actual,
    cut_congr (f.follows.mul g.follows) (mul_tilt _ _ _ _ _)⟩

lemma rev_tilt (f : RM W Y.list Z.list) (g : RM W X.list Y.list) :
    (f.rev g).mat.tilt (-X.level) (-Z.level) =
      ((g.mat.tilt (-X.level) (-Y.level)).t * (f.mat.tilt (-Y.level) (-Z.level)).t).t := by
  change ((g.mat.t * f.mat.t).t.tilt _ _) = _
  rw [t_tilt, mul_tilt (m := Y.level), t_tilt, t_tilt, neg_neg, neg_neg]

def rev (f : Cargo W Y Z) (g : Cargo W X Y) : Cargo W X Z where
  fin := f.fin.rev g.fin
  actual := f.actual.rev g.actual
  follows := cut_congr (f.follows.rev g.follows) (rev_tilt ..)

@[simp] lemma zero_fin : (0 : Cargo W X Y).fin = 0 := rfl
@[simp] lemma add_fin (f g : Cargo W X Y) : (f+g).fin = f.fin + g.fin := rfl
@[simp] lemma neg_fin (f : Cargo W X Y) : (-f).fin = -f.fin := rfl
@[simp] lemma sub_fin (f g : Cargo W X Y) : (f-g).fin = f.fin - g.fin := rfl
@[simp] lemma mul_fin (f : Cargo W Y Z) (g : Cargo W X Y) :
    (f*g).fin = f.fin * g.fin := rfl
@[simp] lemma rev_fin (f : Cargo W Y Z) (g : Cargo W X Y) :
    (f.rev g).fin = f.fin.rev g.fin := rfl

@[simp] lemma zero_actual : (0 : Cargo W X Y).actual = 0 := rfl
@[simp] lemma add_actual (f g : Cargo W X Y) : (f+g).actual = f.actual + g.actual := rfl
@[simp] lemma neg_actual (f : Cargo W X Y) : (-f).actual = -f.actual := rfl
@[simp] lemma sub_actual (f g : Cargo W X Y) : (f-g).actual = f.actual - g.actual := rfl
@[simp] lemma mul_actual (f : Cargo W Y Z) (g : Cargo W X Y) :
    (f*g).actual = f.actual * g.actual := rfl
@[simp] lemma rev_actual (f : Cargo W Y Z) (g : Cargo W X Y) :
    (f.rev g).actual = f.actual.rev g.actual := rfl

instance : AddCommGroup (Cargo W X Y) where
  add_assoc _ _ _ := fin_injective (add_assoc ..)
  zero_add _ := fin_injective (zero_add _)
  add_zero _ := fin_injective (add_zero _)
  neg_add_cancel _ := fin_injective (neg_add_cancel _)
  sub_eq_add_neg _ _ := fin_injective (sub_eq_add_neg ..)
  add_comm _ _ := fin_injective (add_comm ..)
  nsmul := nsmulRec
  zsmul := zsmulRec

protected lemma mul_assoc (f : Cargo W Z U) (g : Cargo W Y Z) (h : Cargo W X Y) :
    f*g*h = f*(g*h) :=
  fin_injective (QMat.mul_assoc ..)

protected lemma mul_add (f : Cargo W Y Z) (g h : Cargo W X Y) :
    f*(g+h) = f*g + f*h :=
  fin_injective (QMat.mul_add ..)

protected lemma add_mul (f g : Cargo W Y Z) (h : Cargo W X Y) :
    (f+g)*h = f*h + g*h :=
  fin_injective (QMat.add_mul ..)

protected lemma mul_sub (f : Cargo W Y Z) (g h : Cargo W X Y) :
    f*(g-h) = f*g - f*h :=
  fin_injective (QMat.mul_sub ..)

protected lemma sub_mul (f g : Cargo W Y Z) (h : Cargo W X Y) :
    (f-g)*h = f*h - g*h :=
  fin_injective (QMat.sub_mul ..)

@[simp] protected lemma zero_mul (f : Cargo W X Y) : (0 : Cargo W Y Z) * f = 0 :=
  fin_injective (QMat.zero_mul ..)

@[simp] protected lemma mul_zero (f : Cargo W Y Z) : f * (0 : Cargo W X Y) = 0 :=
  fin_injective (QMat.mul_zero ..)

lemma zero_raw : (0 : Cargo W X Y).raw = 0 := zero_tilt ..

lemma add_raw (f g : Cargo W X Y) : (f+g).raw = f.raw + g.raw := add_tilt ..

lemma sub_raw (f g : Cargo W X Y) : (f-g).raw = f.raw - g.raw := sub_tilt ..

lemma mul_raw (f : Cargo W Y Z) (g : Cargo W X Y) :
    (f*g).raw = f.raw * g.raw := mul_tilt ..

lemma rev_raw (f : Cargo W Y Z) (g : Cargo W X Y) :
    (f.rev g).raw = (g.raw.t * f.raw.t).t := rev_tilt ..

variable {S : Subalgebra ℝ (End W)}

lemma supported_fin (f : Cargo W X Y) (h : f.actual.Supported S) :
    f.fin.Supported S :=
  f.cut.supported (fun _ _ => (Formal.support S).smul_mem (h.mem _ _) _)

lemma supported_actual (f : Cargo W X Y) (hS : IsClosed (S : Set (End W)))
    (h : f.fin.Supported S) : f.actual.Supported S := by
  intro i j
  change f.actual.mat i j ∈ Formal.support S
  rw [← f.tilt]
  exact (Formal.support S).smul_mem (f.cut.rawSupported hS h i j) _

/-! Constructors from analytic or raw matrices. -/

def ofActual (f : RM W X.list Y.list)
    (hf : ForwardBound (f.mat.tilt (-X.level) (-Y.level))) : Cargo W X Y :=
  ⟨_, f, hf.exists_cut.choose_spec⟩

def ofRaw (f : RMat W X.list Y.list) (hf : ForwardBound f)
    (hr : (f.tilt X.level Y.level).Regular) : Cargo W X Y :=
  ofActual ⟨_,hr⟩ (by
    change ForwardBound ((f.tilt _ _).tilt _ _)
    rw [tilt_tilt_neg]
    exact hf)

@[simp] lemma ofRaw_raw (f : RMat W X.list Y.list) (hf : ForwardBound f) (hr) :
    (ofRaw (X := X) (Y := Y) f hf hr).raw = f :=
  tilt_tilt_neg ..

def diag (X : Port) (a : End W) (ha : Tame a) : Cargo W X X :=
  ofActual (RM.diag _ a ha) (by
    classical
    change ForwardBound ((RMat.diag _ _).tilt _ _)
    rw [diag_tilt]
    apply Decays.of_const ha 0
    rintro ⟨i,j⟩
    simp only [diag_apply]
    split
    · subst j
      simp [gap]
    · simp)

@[simp] lemma diag_actual (X : Port) (a : End W) (ha : Tame a) :
    (diag X a ha).actual = RM.diag X.list a ha := rfl

@[simp] lemma diag_raw (X : Port) (a : End W) (ha : Tame a) :
    (diag X a ha).raw = RMat.diag X.list a :=
  diag_tilt ..

lemma supported_diag (X : Port) {a : End W} (ha : Tame a) (h : a ∈ S) :
    (diag X a ha).fin.Supported S :=
  supported_fin _ (RM.Supported.diag ha h)

lemma diag_mul_diag (X : Port) (a b : End W) (ha : Tame a) (hb : Tame b) :
    diag X a ha * diag X b hb = diag X (a*b) (ha.mul hb) :=
  actual_injective (RM.diag_mul_diag _ a b ha hb)

lemma diag_comm (f : Cargo W X Y) (a : End W) (ha : Tame a)
    (h : ∀ i j n, Commute a (Formal.coeff (f.actual i j) n)) :
    diag Y a ha * f = f * diag X a ha :=
  actual_injective (RM.diag_comm a ha _ h)

instance : One (Cargo W X X) := ⟨diag _ 1 Tame.one⟩

@[simp] lemma one_actual : (1 : Cargo W X X).actual = 1 := rfl

@[simp] lemma one_raw : (1 : Cargo W X X).raw = 1 := diag_raw ..

@[simp] lemma one_fin : (1 : Cargo W X X).fin = 1 := by
  classical
  refine (repr 1).eq .one ?_
  rw [one_raw]
  ext D i j : 3
  rw [compress, one_apply, Log.MF.one_apply, Matrix.one_apply]
  exact if_congr Subtype.val_inj rfl rfl

lemma diag_congr (X : Port) {a b : End W} {ha hb} (h : a = b) :
    diag X a ha = diag X b hb := by cases h; rfl

lemma diag_eq_one (X : Port) {a : End W} {ha} (h : a = 1) :
    diag X a ha = 1 := by cases h; rfl

@[simp] protected lemma one_mul (f : Cargo W X Y) : (1 : Cargo W Y Y) * f = f :=
  actual_injective (RM.one_mul ..)

@[simp] protected lemma mul_one (f : Cargo W X Y) : f * (1 : Cargo W X X) = f :=
  actual_injective (RM.mul_one ..)

/-! The strong ideal and lifting. -/

def Strong (f : Cargo W X Y) : Prop :=
  Decay 10 (gap _ _ 100) f.raw

namespace Strong

lemma sub {f g : Cargo W X Y} (hf : f.Strong) (hg : g.Strong) :
    (f-g).Strong := by
  rw [Strong,sub_raw]
  exact Decay.sub hf hg

lemma mul_left {g : Cargo W X Y} (hg : g.Strong) (f : Cargo W Y Z) :
    (f*g).Strong := by
  rw [Strong,mul_raw]
  exact (gap_mul f.gap_decay hg le_rfl (by decide) le_rfl).relax (by norm_num)

lemma mul_right {f : Cargo W Y Z} (hf : f.Strong) (g : Cargo W X Y) :
    (f*g).Strong := by
  rw [Strong,mul_raw]
  exact (gap_mul hf g.gap_decay (by decide) le_rfl le_rfl).relax (by norm_num)

lemma decay {f : Cargo W X Y} (hf : f.Strong) :
    Decay 10 (fun i j => gap _ _ 100 i j + gain _ _ i j) f.actual.mat := by
  rw [← f.tilt]
  exact Decay.tilt_strong hf X.slope.prop.2 Y.slope.prop.1

end Strong

lemma decay_up (f : Cargo W X Y) (h : X.slope < Y.slope) :
    Decay 0 (fun i j => gap _ _ 1 i j + gain _ _ i j) f.actual.mat := by
  rw [← f.tilt]
  exact f.gap_decay.tilt_up X.slope.prop.1 Y.slope.prop.2 h

lemma rapid (f : Cargo W X Y) (h : X.slope < Y.slope) : f.actual.Rapid :=
  (f.decay_up h).of_le fun _ _ => le_add_of_nonneg_left (gap_nonneg ..)

/-- With the strong estimate, can lift even with slopes unknown. -/
def ofStrong (X Y : Port) (f : RMat W X.list Y.list)
    (hf : Decay 10 (gap _ _ 100) f) : Cargo W X Y :=
  ofRaw f ((hf.of_le (gap_mono (by decide))).relax (by norm_num))
    (((hf.tilt_strong X.slope.prop.2 Y.slope.prop.1).of_le fun i j =>
      le_add_of_nonneg_of_le (gap_nonneg ..) (band_le i j)).relax (by norm_num))

@[simp] lemma ofStrong_raw (f : RMat W X.list Y.list) (hf) :
    (ofStrong X Y f hf).raw = f :=
  ofRaw_raw ..

lemma strong_ofStrong (f : RMat W X.list Y.list) (hf) :
    (ofStrong X Y f hf).Strong := by rwa [Strong, ofStrong_raw]

lemma tilt_regular {f : RMat W X.list Y.list} (hf : ForwardBound f)
    (h : X.slope ≤ Y.slope) : (f.tilt X.level Y.level).Regular := by
  rcases h.lt_or_eq with h|h
  · exact (Decay.tilt_up hf X.slope.prop.1 Y.slope.prop.2 h).of_le fun i j =>
      le_add_of_nonneg_of_le (gap_nonneg ..) (band_le i j)
  · rw [Port.level,Port.level,h]
    exact (Decay.tilt_band hf Y.slope.prop).of_le fun _ _ =>
      le_add_of_nonneg_left (gap_nonneg ..)

def ofForwardBound (X Y : Port) (f : RMat W X.list Y.list)
    (hf : ForwardBound f) (h : X.slope ≤ Y.slope) : Cargo W X Y :=
  ofRaw f hf (tilt_regular hf h)

@[simp] lemma ofForwardBound_raw (X Y : Port) (f : RMat W X.list Y.list) (hf h) :
    (ofForwardBound X Y f hf h).raw = f :=
  ofRaw_raw ..

end Cargo

variable {X Y Z : Port} {S : Subalgebra ℝ (End W)}

/-- Realized with the strong estimate. -/
def Realized (X Y : Port) (f : CQ W X.list Y.list) : Prop :=
  ∃ g : Cargo W X Y, g.fin = f ∧ g.Strong

namespace Cargo

namespace Strong

lemma zero : (0 : Cargo W X Y).Strong := by rw [Strong,zero_raw]; exact .zero

lemma add {f g : Cargo W X Y} (hf : f.Strong) (hg : g.Strong) :
    (f+g).Strong := by
  rw [Strong,add_raw]; exact Decay.add hf hg

lemma neg {f : Cargo W X Y} (hf : f.Strong) : (-f).Strong := by
  simpa using zero.sub hf

lemma flat {f : Cargo W X Y} (hf : f.Strong) : f.actual.Flat :=
  ⟨10, by norm_num, hf.decay.of_le fun _ _ => le_add_of_nonneg_left (gap_nonneg ..)⟩

lemma mellow {f : Cargo W X Y} (hf : f.Strong)
    (hs : IsClosed (S : Set (End W))) (h : f.fin.Supported S) :
    Mellow S f.fin :=
  ⟨_, f.repr, fun _ _ _ => f.cut.rawSupported hs h _ _, 10, by norm_num,
    .compress (Decay.of_le hf (gap_mono (by decide)))⟩

lemma realized {f : Cargo W X Y} (hf : f.Strong) : Realized X Y f.fin :=
  ⟨_,rfl,hf⟩

end Strong

/-- Intermediate estimate for the negative data after particular
reindexings: with increasing slopes this gives flatness. -/
def Warmth (f : Cargo W X Y) : Prop :=
  ∃ a > 0, Decay a (gap _ _ 1) f.raw

lemma Warmth.decay {f : Cargo W X Y} (hf : f.Warmth) (h : X.slope < Y.slope) :
    ∃ a > 0, Decay a (fun i j => gap _ _ 1 i j + gain _ _ i j) f.actual.mat := by
  obtain ⟨a,ha,hf⟩ := hf
  rw [← f.tilt]
  exact ⟨a,ha,hf.tilt_up X.slope.prop.1 Y.slope.prop.2 h⟩

lemma Warmth.flat {f : Cargo W X Y} (hf : f.Warmth) (h : X.slope < Y.slope) :
    f.actual.Flat :=
  let ⟨a,ha,hf⟩ := hf.decay h
  ⟨a,ha,hf.of_le fun _ _ => le_add_of_nonneg_left (gap_nonneg ..)⟩

end Cargo

lemma Compatible.heated {f : CQ W X.list Y.list} (hf : Compatible f)
    (hw : ∃ a, f.Represents a ∧ ∃ δ > 0, Ease δ a)
    (h : X.slope ≤ Y.slope) :
    ∃ g : Cargo W X Y, g.fin = f ∧ g.Warmth := by
  obtain ⟨g,hg,w⟩ := hf.fullness hw
  refine ⟨Cargo.ofForwardBound X Y g hg.forward h, ?_, ?_⟩
  · exact (Cargo.cut _).unique (by rwa [Cargo.ofForwardBound_raw])
  · rwa [Cargo.Warmth,Cargo.ofForwardBound_raw]

namespace Realized

variable {f g : CQ W X.list Y.list}

lemma zero : Realized X Y (W := W) 0 :=
  ⟨0,rfl,.zero⟩

lemma add (hf : Realized X Y f) (hg : Realized X Y g) :
    Realized X Y (f+g) := by
  obtain ⟨_,rfl,hf⟩ := hf; obtain ⟨_,rfl,hg⟩ := hg
  exact (hf.add hg).realized

lemma neg (hf : Realized X Y f) : Realized X Y (-f) :=
  let ⟨a,eqn,ha⟩ := hf
  ⟨-a, by rw [Cargo.neg_fin,eqn], ha.neg⟩

lemma mul_left (hf : Realized X Y f) (g : Cargo W Y Z) : Realized X Z (g.fin*f) := by
  obtain ⟨_,rfl,hf⟩ := hf
  exact (hf.mul_left g).realized

lemma mul_right (hf : Realized X Y f) (g : Cargo W Z X) : Realized Z Y (f*g.fin) := by
  obtain ⟨_,rfl,hf⟩ := hf
  exact (hf.mul_right g).realized

end Realized

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
