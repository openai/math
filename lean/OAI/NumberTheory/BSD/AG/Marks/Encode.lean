module

public import OAI.NumberTheory.BSD.AG.Marks.Core
public import OAI.NumberTheory.BSD.AG.Marks.I
public import OAI.NumberTheory.BSD.AG.Marks.Split
public import OAI.NumberTheory.BSD.AG.Stage.Sub
public import OAI.NumberTheory.BSD.AG.VB.Line

noncomputable section

set_option autoImplicit false

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD
namespace AG

local notation "k" => Kalg
local notation "k'" => LR.of Kalg

@[expose] public section
namespace MarkConstruction

/-! ### Site of a marker point

A point of the divided tower on the finite variables used to read
the marker point. Coded simply by specifying all its coordinates.
-/

variable (E : Geo) (I : Scope)

abbrev Code := Axis → ℚ → k × k × k

def coords (y : power E true I k') : Code := fun i q =>
  let z := power.coordQ E true I i q y
  (Curve.Z _ z, Curve.X _ z, Curve.Y _ z)

theorem coords_injective [Curve.CoordAPI] : Function.Injective (coords E I) := by
  intro a b h
  apply power.ext
  intro i _ q
  have hh := congrFun (congrFun h i) q
  exact Curve.ext
    (congrArg Prod.fst hh)
    (congrArg Prod.fst (congrArg Prod.snd hh))
    (congrArg Prod.snd (congrArg Prod.snd hh))

def site (c : Code) : stage E k true I k' :=
  (RingHom.id k, Function.invFun (coords E I) c)

/-! ### Gauge

A character on the group of lines, to be compatible with
origin-normalized line isomorphisms when reading at y.
-/

section Gauge
variable {X : Space}

def IsGauge (a y : X k') (χ : Line X →+ Additive (kˣ)) : Prop :=
  ∀ (L : Line X) (u : (Val X)ˣ),
    (-L).Section u.val →
    (χ L).toMul.val * u.val a = u.val y

/-- Arbitrary fallback in absence of gauges. -/
def gauge (a y : X k') : Line X →+ Additive (kˣ) := by
  classical
  exact if y = a then 0 else Classical.epsilon (IsGauge a y)

theorem gauge_origin (a : X k') : gauge a a = 0 := by simp [gauge]

theorem gauge_spec (a y : X k') (h : ∃ χ, IsGauge a y χ) :
    IsGauge a y (gauge a y) := by
  unfold gauge
  split
  · subst y
    exact fun _ u _ => one_mul (u.val a)
  · exact Classical.epsilon_spec h

end Gauge
end MarkConstruction
end

end AG
open AG AG.MarkConstruction

local notation "k" => Kalg
local notation "k'" => LR.of Kalg

public section

/-- The stage point read from a raw marker point. -/
def MarkPoint.eval (E : Geo) (t : Bool) (J : Scope) (p : MarkPoint) :
    stage E k t J k' :=
  stage.sub E Kalg.I true p.scope t J p.coord (site E p.scope p.code)

theorem MarkPoint.eval_def (E : Geo) (t : Bool) (J : Scope) (p : MarkPoint) :
    p.eval E t J =
      stage.sub E Kalg.I true p.scope t J p.coord (site E p.scope p.code) := by rfl

@[simp] theorem MarkPoint.eval_base (E : Geo) (t : Bool) (J : Scope) (p : MarkPoint) :
    (p.eval E t J).1 = RingHom.id k := by rfl

namespace AG

/-- Line-fiber coordinate adjustment at a marker point. -/
def factor (E : Geo) (t : Bool) (J : Scope) (p : MarkPoint) :
    Line (stage E k t J) →+ Additive (kˣ) :=
  let gauge' := gauge (RingHom.id k, 0) (site E p.scope p.code)
  let f := stage.sub E Kalg.I true p.scope t J p.coord
  { toFun := fun L => gauge' (L.pull f)
    map_zero' := by simp
    map_add' := by simp }

theorem factor_def (E : Geo) (t : Bool) (J : Scope) (p : MarkPoint)
    (L : Line (stage E k t J)) :
    factor E t J p L =
      gauge (RingHom.id k, 0) (site E p.scope p.code)
        (L.pull (stage.sub E Kalg.I true p.scope t J p.coord)) := by rfl

variable {E : Geo} {t : Bool} {J : Scope}
local notation "X" => stage E k t J

def encode (L : Line X) : Val X →ₗ[k] MarkVal where
  toFun f p := (factor E t J p L).toMul.val * f (p.eval E t J)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' r f := funext fun p =>
    mul_left_comm (factor E t J p L).toMul.val r (f (p.eval E t J))

theorem encode_apply (L : Line X) (f : Val X) (p : MarkPoint) :
    encode L f p = (factor E t J p L).toMul.val * f (p.eval E t J) := by rfl

theorem encode_mul (L M : Line X) (f g : Val X) :
    encode (L + M) (f * g) = encode L f * encode M g := by
  funext p
  rw [encode_apply, Pi.mul_apply, encode_apply, encode_apply, Val.mul_apply, map_add]
  exact mul_mul_mul_comm _ _ _ _

@[simp] theorem encode_one : encode (0 : Line X) 1 = 1 := by
  funext p
  simp [encode_apply]

def encodeSections (L : Line X) : L.Γ →ₗ[k] MarkVal where
  toFun f := encode L f.val
  map_add' _ _ := map_add (encode L) _ _
  map_smul' _ _ := map_smul (encode L) _ _

@[simp] theorem encodeSections_apply (L : Line X) (f : L.Γ) :
    encodeSections L f = encode L f.val := by rfl

/-- The submodule of marker functions encoding actual sections. -/
def realized (L : Line X) : Submodule k MarkVal :=
  LinearMap.range (encodeSections L)

variable {L : Line (stage E k t J)}

theorem mem_realized {s : MarkVal} : s ∈ realized L ↔ ∃ f, L.Section f ∧ encode L f = s :=
  ⟨fun ⟨⟨f,hf⟩,eq⟩ => ⟨f,hf,eq⟩, fun ⟨f,hf,eq⟩ => ⟨⟨f,hf⟩,eq⟩⟩

theorem encode_mem {f : Val X} (hf : L.Section f) : encode L f ∈ realized L :=
  mem_realized.mpr ⟨f,hf,rfl⟩

/-- Decode into actual sections. Defined linearly on all raw values,
and used on `realized`. -/
def decode (L : Line X) : MarkVal →ₗ[k] Val X where
  toFun s := (MarkLift.back (encodeSections L) s).val
  map_add' a b := congrArg Subtype.val (map_add (MarkLift.back (encodeSections L)) a b)
  map_smul' a b := congrArg Subtype.val (map_smul (MarkLift.back (encodeSections L)) a b)

theorem decode_section (L : Line X) (s : MarkVal) :
    L.Section (decode L s) :=
  (MarkLift.back (encodeSections L) s).property

theorem encode_decode_project (L : Line X) (s : MarkVal) :
    encode L (decode L s) = MarkLift.project (realized L) s :=
  MarkLift.apply_back (encodeSections L) s

theorem encode_decode {s : MarkVal} (hs : s ∈ realized L) :
    encode L (decode L s) = s := by
  rw [encode_decode_project, MarkLift.project_of_mem hs]

end AG
end
end OAI.NumberTheory.BSD
