module
public import OAI.NumberTheory.BSD.C03.Form.Basic

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function
namespace OAI.NumberTheory.BSD.AC

@[expose] public section

/-- Data at one place, entirely on forms. -/
structure ShiftDatum (A : AC) where
  n : ℝ
  n_pos : 0 < n
  shift (t : ℝ) {X} : A.Form X → A.Form X
  shift_zero {X} (L : A.Form X) : shift 0 L = L
  shift_add (s t : ℝ) {X} (L : A.Form X) : shift (s + t) L = shift s (shift t L)
  shift_integral (t : ℝ) {X Y} {L : A.Form X} {M : A.Form Y} {g : X ⟶ₒ Y} :
    L.Integral M g → (shift t L).Integral (shift t M) g
  monotone_shift {X} (L : A.Form X) : Monotone (fun t => shift t L)
  mass_shift (t : ℝ) {X} (L : A.Form X) :
    (shift t L).mass = L.mass + n * t * X.vol

attribute [simp] ShiftDatum.shift_zero

variable {A : AC}

/-- A lift to exact functors. Requires only transitions of negative shifts
into the identity. The nesting condition is included for convenience. -/
structure ShiftDatum.Realization (d : ShiftDatum A) where
  sh (t : ℝ) : AddFun A.C A.C
  exact_sh (t) : (sh t).Exact
  link (t) (B : A.Bundle) : A.η.Link ((sh t).obj B.obj) B.fiber
  free (t) (B : A.Bundle) : TF ((sh t).obj B.obj)
  form (t) (B : A.Bundle) :
    Bundle.form (A := A) ⟨_, _, link t B, free t B⟩ = d.shift t B.form
  gen_map (t) (B D : A.Bundle) (f : B.obj ⟶ₒ D.obj) :
    (link t B).map (link t D) ((sh t).map f) = B.gen D f
  inc (t : ℝ) (ht : t ≤ 0) : (sh t).NatTrans (.id A.C)
  gen_inc (t) (ht) (B : A.Bundle) :
    (link t B).map B.link ((inc t ht).app B.obj) = B.fiber.id
  range_inc {s t} (h : s ≤ t) (ht) (Z) :
    ((inc s (h.trans ht)).app Z).range ≤ ((inc t ht).app Z).range

structure BarePlace (A : AC) extends ShiftDatum A where
  realizable : Nonempty toShiftDatum.Realization

end

namespace BarePlace

variable {A : AC} (v : A.BarePlace)

public def realization : v.toShiftDatum.Realization := Classical.choice v.realizable

@[expose] public section

@[implicit_reducible]
def SH (t : ℝ) : AddFun A.C A.C := v.realization.sh t

instance (t : ℝ) : (v.SH t).Exact := v.realization.exact_sh t

/-- Bundle twist; definitionally preserves fiber, lies over `SH`. -/
@[implicit_reducible] def tw (t : ℝ) (B : A.Bundle) : A.Bundle where
  obj := (v.SH t).obj B.obj
  fiber := B.fiber
  link := v.realization.link t B
  free := v.realization.free t B

@[simp] theorem form_tw (t) (B : A.Bundle) :
    (v.tw t B).form = v.shift t B.form := v.realization.form t B

@[simp] theorem gen_SH_map (t) (B D : A.Bundle) (f : B.obj ⟶ₒ D.obj) :
    (v.tw t B).gen (v.tw t D) ((v.SH t).map f) = B.gen D f := v.realization.gen_map t B D f

/-- Nonpositive shift to the identity. -/
def enter {t : ℝ} (ht : t ≤ 0) (Z : A.C.Obj) : (v.SH t).obj Z ⟶ₒ Z :=
  (v.realization.inc t ht).app Z

@[simp] theorem gen_enter {t : ℝ} (ht : t ≤ 0) (B : A.Bundle) :
    (v.tw t B).gen B (v.enter ht B.obj) = B.fiber.id := v.realization.gen_inc t ht B

theorem enter_natural {t : ℝ} (ht : t ≤ 0) {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    (v.enter ht Y).comp ((v.SH t).map f) = f.comp (v.enter ht X) :=
  (v.realization.inc t ht).naturality f

/-- Image of the incoming transition of duration t. -/
def ideal (t : ℝ) (Z : A.C.Obj) : Z.Cut :=
  (v.enter (neg_nonpos.mpr (le_max_right t 0)) Z).range

theorem map_ideal_le (t) {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    f.map (v.ideal t X) ≤ v.ideal t Y := by
  rintro _ hz
  obtain ⟨x,hx,rfl⟩ := Hom.mem_map.mp hz
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  refine Hom.mem_range.mpr ⟨(v.SH _).map f y, ?_⟩
  exact congrArg (fun g => g y) (v.enter_natural _ f)

theorem ideal_anti (Z : A.C.Obj) : Antitone (fun t => v.ideal t Z) :=
  fun {_ _} h => v.realization.range_inc (neg_le_neg (max_le_max h le_rfl)) _ Z

/-- Killed by duration t. -/
def Killed (t : ℝ) (Z : A.C.Obj) : Prop := v.ideal t Z = ⊥

/-- Killed by some duration. -/
def IsLocal (Z : A.C.Obj) : Prop := ∃ t : ℝ, v.Killed t Z


/-- Coprime places in the additive setting. Includes commutation of the
actions. -/
structure coprime (w : A.BarePlace) : Prop where
  commute (s t : ℝ) {X} (L : A.Form X) :
    v.shift s (w.shift t L) = w.shift t (v.shift s L)
  disjoint (Z : A.C.Obj) : v.IsLocal Z → w.IsLocal Z → Subsingleton Z

/-- Reduction to a duration. Negative durations are treated as zero. -/
@[implicit_reducible] def red (t : ℝ) : AddFun A.C A.C where
  obj Z := (v.ideal t Z).quot
  map f := f.quotMap _ _ (v.map_ideal_le _ f)
  map_id Z := by
    ext x
    obtain ⟨y,rfl⟩ := (v.ideal t Z).proj_surjective x
    rfl
  map_comp {X _ _} _ _ := by
    ext x
    obtain ⟨y,rfl⟩ := (v.ideal t X).proj_surjective x
    rfl
  map_add {X Y} f g := by
    ext x
    obtain ⟨y,rfl⟩ := (v.ideal t X).proj_surjective x
    exact map_add (v.ideal t Y).proj (f y) (g y)

abbrev R (t : ℝ) (B : A.Bundle) : A.C.Obj := (v.red t).obj B.obj

def proj (t : ℝ) (Z : A.C.Obj) : Z ⟶ₒ (v.red t).obj Z := (v.ideal t Z).proj

theorem proj_surjective (t) (Z) : Surjective (v.proj t Z) :=
  (v.ideal t Z).proj_surjective

@[simp] theorem ker_proj (t) (Z) : (v.proj t Z).ker = v.ideal t Z :=
  (v.ideal t Z).ker_proj

@[simp] theorem red_map_proj (t) {X Y : A.C.Obj} (f : X ⟶ₒ Y) (x : X) :
    (v.red t).map f (v.proj t X x) = v.proj t Y (f x) := rfl

theorem red_map_comp_proj (t) {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    ((v.red t).map f).comp (v.proj t X) = (v.proj t Y).comp f := rfl

/-- Suffix projection. -/
def shorter {s t} (h : s ≤ t) (Z : A.C.Obj) : (v.red t).obj Z ⟶ₒ (v.red s).obj Z :=
  (v.proj s Z).descend (v.ideal t Z) (by
    rw [ker_proj]
    exact v.ideal_anti Z h)

@[simp] theorem shorter_proj {s t} (h : s ≤ t) (Z : A.C.Obj) (x : Z) :
    v.shorter h Z (v.proj t Z x) = v.proj s Z x := rfl

theorem shorter_natural {s t} (h : s ≤ t) {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    (v.shorter h Y).comp ((v.red t).map f) = ((v.red s).map f).comp (v.shorter h X) := by
  ext x
  obtain ⟨y,rfl⟩ := v.proj_surjective _ _ x
  rfl

/-- Local arrow between two bundles. -/
@[ext] structure LocalHom (B D : A.Bundle) where
  app (t : ℝ) : v.R t B ⟶ₒ v.R t D
  shorter_comm {s t} (h : s ≤ t) :
    (v.shorter h D.obj).comp (app t) = (app s).comp (v.shorter h B.obj)

def localHom (B D : A.Bundle) (f : B.obj ⟶ₒ D.obj) : v.LocalHom B D where
  app t := (v.red t).map f
  shorter_comm h := v.shorter_natural h f

@[simp] theorem localHom_app (B D : A.Bundle) (f : B.obj ⟶ₒ D.obj) (t) :
    (v.localHom B D f).app t = (v.red t).map f := rfl

/-- Specialization on rational cuts. Use for `B.Good X`. -/
def sp (t : ℝ) (B : A.Bundle) (X : B.Cut) : (v.R t B).Cut := (v.red t).cut (B.sat X)

end
end BarePlace
end OAI.NumberTheory.BSD.AC
