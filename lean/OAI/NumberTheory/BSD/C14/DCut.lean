module

public import OAI.NumberTheory.BSD.Cat.Qlen
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
import Mathlib.Algebra.Module.CharacterModule

/-!
# Dual cuts of a Stage

* `X.DCut := X.Cutᵒᵈ` for `X : C.Obj`, `C : OAI.NumberTheory.ShaFiniteness.Stage`
* `f.dmap`, `f.dcomap`, `f.dker`, `f.drange` for `f : X ⟶ₒ Y`.
  These are respectively just `comap, map, range, ker` on primal cuts.
* Elements `x : X.DAtom` (not lattice-theoretic atoms!), membership `x ∈ U`,
  `f.dapply : Y.DAtom →+ X.DAtom`. Modelled as characters to an injective cogenerator.
  Literal membership for all finite lattice operations and maps:
  `DCut.mem_inf`, `DCut.mem_sup`, `Hom.mem_dmap`, etc.
  Use `DCut.le_def` (NOT definitional!), `DCut.mem_of_le`, `DCut.ext`.
  Beware that infinite infs/sups need not be literal.

Open `OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj`. Use `OrderDual.toDual`, `OrderDual.ofDual`
when passing between primal and dual. Use `open OAI.NumberTheory.HeckeWeil.AR` and `open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen`
for `len` etc. As for primal cuts, avoid `simp [Hom.dker]`, `simp [Hom.drange]`
(opposite simp rules are enabled).
-/

@[expose] public section

noncomputable section

open OrderDual

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}

/-- Dual cuts. -/
abbrev DCut (X : C.Obj) := X.Cutᵒᵈ

namespace Hom

/-- Image, on dual cuts. -/
def dmap (f : X ⟶ₒ Y) (V : Y.DCut) : X.DCut := toDual (f.comap (ofDual V))

/-- Preimage, on dual cuts. -/
def dcomap (f : X ⟶ₒ Y) (U : X.DCut) : Y.DCut := toDual (f.map (ofDual U))

def dker (f : X ⟶ₒ Y) : Y.DCut := f.dcomap ⊥
def drange (f : X ⟶ₒ Y) : X.DCut := f.dmap ⊤

variable (f : X ⟶ₒ Y)

@[simp] theorem ofDual_dmap (V : Y.DCut) :
    ofDual (f.dmap V) = f.comap (ofDual V) := rfl

@[simp] theorem ofDual_dcomap (U : X.DCut) :
    ofDual (f.dcomap U) = f.map (ofDual U) := rfl

@[simp] theorem ofDual_dker : ofDual f.dker = f.range := rfl
@[simp] theorem ofDual_drange : ofDual f.drange = f.ker := rfl

theorem toDual_comap (V : Y.Cut) :
    toDual (f.comap V) = f.dmap (toDual V) := rfl

theorem toDual_map (U : X.Cut) :
    toDual (f.map U) = f.dcomap (toDual U) := rfl

theorem toDual_range : toDual f.range = f.dker := rfl
theorem toDual_ker : toDual f.ker = f.drange := rfl

theorem dgc : GaloisConnection f.dmap f.dcomap :=
  fun V U => (f.gc (ofDual U) (ofDual V)).symm

theorem dmap_le_iff_le_dcomap {f : X ⟶ₒ Y} {V : Y.DCut} {U : X.DCut} :
    f.dmap V ≤ U ↔ V ≤ f.dcomap U := f.dgc ..

@[gcongr] theorem dmap_mono : Monotone f.dmap := f.dgc.monotone_l
@[gcongr] theorem dcomap_mono : Monotone f.dcomap := f.dgc.monotone_u

@[simp] theorem dmap_top : f.dmap ⊤ = f.drange := rfl
@[simp] theorem dcomap_bot : f.dcomap ⊥ = f.dker := rfl
@[simp] theorem dmap_bot : f.dmap ⊥ = ⊥ := f.dgc.l_bot
@[simp] theorem dcomap_top : f.dcomap ⊤ = ⊤ := f.dgc.u_top

theorem dmap_le_drange (V : Y.DCut) : f.dmap V ≤ f.drange := f.dmap_mono le_top
theorem dker_le_dcomap (U : X.DCut) : f.dker ≤ f.dcomap U := f.dcomap_mono bot_le

theorem dmap_sup (V W : Y.DCut) :
    f.dmap (V ⊔ W) = f.dmap V ⊔ f.dmap W := f.dgc.l_sup

theorem dcomap_inf (U W : X.DCut) :
    f.dcomap (U ⊓ W) = f.dcomap U ⊓ f.dcomap W := f.dgc.u_inf

@[simp] theorem id_dmap (U : X.DCut) : X.id.dmap U = U := rfl

@[simp] theorem id_dcomap (U : X.DCut) : X.id.dcomap U = U :=
  congrArg toDual (id_map (ofDual U))

theorem comp_dmap (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) (V : Z.DCut) :
    (g.comp f).dmap V = f.dmap (g.dmap V) := rfl

theorem comp_dcomap (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) (U : X.DCut) :
    (g.comp f).dcomap U = g.dcomap (f.dcomap U) :=
  congrArg toDual (comp_map g f (ofDual U))

theorem dmap_inf_dcomap (V : Y.DCut) (U : X.DCut) :
    f.dmap (V ⊓ f.dcomap U) = f.dmap V ⊓ U :=
  congrArg toDual (f.comap_sup_map (ofDual V) (ofDual U))

theorem dmap_dcomap (U : X.DCut) :
    f.dmap (f.dcomap U) = f.drange ⊓ U :=
  congrArg toDual (f.comap_map (ofDual U))

theorem dcomap_sup_dmap (U : X.DCut) (V : Y.DCut) :
    f.dcomap (U ⊔ f.dmap V) = f.dcomap U ⊔ V :=
  congrArg toDual (f.map_inf_comap (ofDual U) (ofDual V))

theorem dcomap_dmap (V : Y.DCut) :
    f.dcomap (f.dmap V) = f.dker ⊔ V :=
  congrArg toDual (f.map_comap (ofDual V))

theorem dmap_eq_bot (V : Y.DCut) : f.dmap V = ⊥ ↔ V ≤ f.dker := by
  rw [← le_bot_iff, dmap_le_iff_le_dcomap, dcomap_bot]

theorem dcomap_eq_top (U : X.DCut) : f.dcomap U = ⊤ ↔ f.drange ≤ U := by
  rw [← top_le_iff, ← dmap_le_iff_le_dcomap, dmap_top]

end Hom

/-! ## Elements -/

local notation "QZ" => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- Elements of the dual; characters. -/
def DAtom (X : C.Obj) := X →+ QZ

namespace DAtom

instance : AddCommGroup X.DAtom := inferInstanceAs (AddCommGroup (X →+ QZ))

def char (x : X.DAtom) : X →+ QZ := x

theorem ext {x y : X.DAtom} (h : ∀ a, x.char a = y.char a) : x = y :=
  DFunLike.ext x.char y.char h

@[simp] theorem char_zero : (0 : X.DAtom).char = 0 := rfl
@[simp] theorem char_add (x y : X.DAtom) : (x+y).char = x.char + y.char := rfl
@[simp] theorem char_neg (x : X.DAtom) : (-x).char = -x.char := rfl
@[simp] theorem char_sub (x y : X.DAtom) : (x-y).char = x.char - y.char := rfl

end DAtom

namespace Hom

/-- Dual action on elements. -/
def dapply (f : X ⟶ₒ Y) : Y.DAtom →+ X.DAtom where
  toFun y := y.char.comp f.toAdd
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem dapply_char_apply (f : X ⟶ₒ Y) (y : Y.DAtom) (a : X) :
    (f.dapply y).char a = y.char (f a) := rfl

theorem dext {f g : X ⟶ₒ Y} (h : ∀ y, f.dapply y = g.dapply y) : f = g := by
  apply ext
  intro a
  rw [← sub_eq_zero]
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  let y : Y.DAtom := c
  change y.char (f a - g a) = 0
  rw [map_sub, ← dapply_char_apply, ← dapply_char_apply, h, sub_self]

@[simp] theorem id_dapply (x : X.DAtom) : X.id.dapply x = x := rfl

@[simp] theorem comp_dapply (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) (z : Z.DAtom) :
    (g.comp f).dapply z = f.dapply (g.dapply z) := rfl

@[simp] theorem zero_dapply (y : Y.DAtom) : (0 : X ⟶ₒ Y).dapply y = 0 :=
  DAtom.ext fun _ => map_zero y.char

@[simp] theorem add_dapply (f g : X ⟶ₒ Y) (y : Y.DAtom) :
    (f+g).dapply y = f.dapply y + g.dapply y :=
  DAtom.ext fun a => map_add y.char (f a) (g a)

@[simp] theorem neg_dapply (f : X ⟶ₒ Y) (y : Y.DAtom) :
    (-f).dapply y = -f.dapply y :=
  DAtom.ext fun a => map_neg y.char (f a)

@[simp] theorem sub_dapply (f g : X ⟶ₒ Y) (y : Y.DAtom) :
    (f-g).dapply y = f.dapply y - g.dapply y :=
  DAtom.ext fun a => map_sub y.char (f a) (g a)

@[simp] theorem sum_dapply {ι : Type*} (s : Finset ι) (f : ι → X ⟶ₒ Y) (y : Y.DAtom) :
    (∑ i ∈ s, f i).dapply y = ∑ i ∈ s, (f i).dapply y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

end Hom

namespace DCut

instance : Membership X.DAtom X.DCut := ⟨fun U x => ∀ a ∈ ofDual U, x.char a = 0⟩

theorem mem_def {U : X.DCut} {x : X.DAtom} :
    x ∈ U ↔ ∀ a ∈ ofDual U, x.char a = 0 := Iff.rfl

@[simp] theorem zero_mem (U : X.DCut) : (0 : X.DAtom) ∈ U := fun _ _ => rfl

theorem add_mem (U : X.DCut) {x y : X.DAtom} (hx : x ∈ U) (hy : y ∈ U) :
    x+y ∈ U := fun a ha => by simp [hx a ha, hy a ha]

theorem neg_mem (U : X.DCut) {x : X.DAtom} (hx : x ∈ U) : -x ∈ U :=
  fun a ha => by simp [hx a ha]

theorem sub_mem (U : X.DCut) {x y : X.DAtom} (hx : x ∈ U) (hy : y ∈ U) :
    x-y ∈ U := fun a ha => by simp [hx a ha, hy a ha]

def sg (U : X.DCut) : AddSubgroup X.DAtom where
  carrier := {x | x ∈ U}
  zero_mem' := U.zero_mem
  add_mem' := U.add_mem
  neg_mem' := U.neg_mem

@[simp] theorem mem_sg {U : X.DCut} {x : X.DAtom} : x ∈ U.sg ↔ x ∈ U := Iff.rfl

theorem sum_mem (U : X.DCut) {ι : Type*} {s : Finset ι} {f : ι → X.DAtom}
    (h : ∀ i ∈ s, f i ∈ U) : ∑ i ∈ s, f i ∈ U := U.sg.sum_mem h

variable {U V : X.DCut} {x : X.DAtom}

theorem mem_of_le (h : U ≤ V) (hx : x ∈ U) : x ∈ V :=
  fun a ha => hx a (h ha)

theorem mem_ofDual {a : X} : a ∈ ofDual U ↔ ∀ x ∈ U, x.char a = 0 := by
  refine ⟨fun ha x hx => hx a ha, fun h => ?_⟩
  rw [← Cut.proj_eq_zero]
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  let z : (ofDual U).quot.DAtom := c
  exact h ((ofDual U).proj.dapply z) fun b hb => by
    rw [Hom.dapply_char_apply, (Cut.proj_eq_zero _ _).mpr hb, map_zero]

theorem le_def : U ≤ V ↔ ∀ ⦃x⦄, x ∈ U → x ∈ V := by
  refine ⟨fun h _ => mem_of_le h, fun h a ha => ?_⟩
  exact mem_ofDual.mpr fun x hx => (h hx) a ha

theorem ext (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  le_antisymm (le_def.mpr fun {x} => (h x).mp) (le_def.mpr fun {x} => (h x).mpr)

@[simp] theorem mem_bot : x ∈ (⊥ : X.DCut) ↔ x = 0 :=
  ⟨fun hx => DAtom.ext fun a => hx a Cut.mem_top, by rintro rfl; exact zero_mem _⟩

@[simp] theorem mem_top : x ∈ (⊤ : X.DCut) := by
  intro a ha
  rw [Cut.mem_bot.mp ha, map_zero]

@[simp] theorem mem_inf : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := by
  refine ⟨fun h => ⟨mem_of_le inf_le_left h, mem_of_le inf_le_right h⟩,
    fun ⟨hu,hv⟩ a ha => ?_⟩
  change a ∈ ofDual U ⊔ ofDual V at ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Cut.mem_sup.mp ha
  rw [map_add, hu _ hb, hv _ hc, add_zero]

end DCut

namespace Hom

variable {f : X ⟶ₒ Y} {U : X.DCut} {V : Y.DCut} {x : X.DAtom} {y : Y.DAtom}

@[simp] theorem mem_dcomap : y ∈ f.dcomap U ↔ f.dapply y ∈ U := by
  refine ⟨fun h a ha => h _ (f.map_mem ha), fun h b hb => ?_⟩
  rw [ofDual_dcomap] at hb
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
  exact h a ha

theorem dmap_mem (f : X ⟶ₒ Y) (hy : y ∈ V) : f.dapply y ∈ f.dmap V :=
  fun _ ha => hy _ ha

theorem mem_dmap : x ∈ f.dmap V ↔ ∃ y ∈ V, f.dapply y = x := by
  refine ⟨fun hx => ?_, by rintro ⟨y,hy,rfl⟩; exact f.dmap_mem hy⟩
  -- Extend along the induced injection of quotients.
  let D := ofDual V
  let A := f.comap D
  let g := f.quotMap A D (map_le.mpr fun _ h => h)
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun a ha => ?_
    obtain ⟨a,rfl⟩ := A.proj_surjective a
    exact (A.proj_eq_zero _).mpr ((D.proj_eq_zero (f a)).mp ha)
  let c : A.quot →+ QZ := QuotientAddGroup.lift A.sg x.char (fun a ha => hx a ha)
  obtain ⟨d,hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    g.toAdd hg c
  let y : D.quot.DAtom := d
  refine ⟨D.proj.dapply y, fun b hb => ?_, DAtom.ext fun a => ?_⟩
  · rw [dapply_char_apply, (D.proj_eq_zero _).mpr hb, map_zero]
  · exact DFunLike.congr_fun hd (A.proj a)

@[simp] theorem mem_dker : y ∈ f.dker ↔ f.dapply y = 0 := by
  rw [dker, mem_dcomap, DCut.mem_bot]

theorem mem_drange : x ∈ f.drange ↔ ∃ y, f.dapply y = x := by
  rw [drange, mem_dmap]; simp

@[simp] theorem drange_mem (f : X ⟶ₒ Y) (y : Y.DAtom) : f.dapply y ∈ f.drange :=
  mem_drange.mpr ⟨y,rfl⟩

theorem dker_eq_bot : f.dker = ⊥ ↔ Function.Injective f.dapply := by
  rw [← le_bot_iff, DCut.le_def, injective_iff_map_eq_zero]
  simp only [mem_dker, DCut.mem_bot]

theorem drange_eq_top : f.drange = ⊤ ↔ Function.Surjective f.dapply := by
  rw [← top_le_iff, DCut.le_def]
  simp [mem_drange, Function.Surjective]

theorem injective_dapply : Function.Injective f.dapply ↔ Function.Surjective f := by
  rw [← dker_eq_bot, ← range_eq_top]
  exact ofDual.injective.eq_iff.symm

theorem surjective_dapply : Function.Surjective f.dapply ↔ Function.Injective f := by
  rw [← drange_eq_top, ← ker_eq_bot]
  exact ofDual.injective.eq_iff.symm

theorem bijective_dapply : Function.Bijective f.dapply ↔ Function.Bijective f := by
  rw [Function.Bijective, Function.Bijective, injective_dapply, surjective_dapply, and_comm]

theorem dcomap_dmap_of_injective (h : Function.Injective f.dapply) (V : Y.DCut) :
    f.dcomap (f.dmap V) = V := by rw [dcomap_dmap, dker_eq_bot.mpr h, bot_sup_eq]

theorem dmap_dcomap_of_surjective (h : Function.Surjective f.dapply) (U : X.DCut) :
    f.dmap (f.dcomap U) = U := by rw [dmap_dcomap, drange_eq_top.mpr h, top_inf_eq]

end Hom

@[simp] theorem Cut.dker_incl (U : X.Cut) : U.incl.dker = toDual U :=
  congrArg toDual U.range_incl

@[simp] theorem Cut.drange_proj (U : X.Cut) : U.proj.drange = toDual U :=
  congrArg toDual U.ker_proj

theorem DCut.mem_sup {U V : X.DCut} {x : X.DAtom} :
    x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x := by
  constructor
  · intro h
    let f := (ofDual U).incl
    have hf : f.dker = U := (ofDual U).dker_incl
    rw [← hf, ← f.dcomap_dmap, Hom.mem_dcomap] at h
    obtain ⟨z,hz,e⟩ := Hom.mem_dmap.mp h
    exact ⟨x-z, by rw [← hf, Hom.mem_dker, map_sub, e, sub_self], z,hz, sub_add_cancel ..⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact DCut.add_mem _ (DCut.mem_of_le le_sup_left hy) (DCut.mem_of_le le_sup_right hz)

theorem Hom.dmap_le {f : X ⟶ₒ Y} {V : Y.DCut} {U : X.DCut} :
    f.dmap V ≤ U ↔ ∀ ⦃y⦄, y ∈ V → f.dapply y ∈ U := by
  rw [Hom.dmap_le_iff_le_dcomap, DCut.le_def]
  simp only [Hom.mem_dcomap]

/-! ## Length -/

open HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

namespace DCut

theorem len_def (U : X.DCut) : len U = X.vol - len (ofDual U) := rfl

@[simp] theorem len_bot : len (⊥ : X.DCut) = 0 := sub_self X.vol
@[simp] theorem len_top : len (⊤ : X.DCut) = X.vol := by simp [len_def]

theorem len_nonneg (U : X.DCut) : 0 ≤ len U := qlen_nonneg (ofDual U)
theorem len_le_vol (U : X.DCut) : len U ≤ X.vol := sub_le_self _ (Cut.len_nonneg (ofDual U))

theorem gap_def (U V : X.DCut) : gap U V = gap (ofDual V) (ofDual U) :=
  by simpa using gap_toDual (ofDual U) (ofDual V)

@[simp] theorem total_dcut [C.Full] (X : C.Obj) : total X.DCut = X.vol :=
  len_top

end DCut

namespace Hom

theorem gap_dmap (f : X ⟶ₒ Y) (V : Y.DCut) (U : X.DCut) :
    gap (f.dmap V) U = gap V (f.dcomap U) := by
  rw [DCut.gap_def, DCut.gap_def V, ofDual_dmap, ofDual_dcomap, gap_map]

theorem len_dmap (f : X ⟶ₒ Y) (V : Y.DCut) : len (f.dmap V) = gap V f.dker := by
  simpa [gap] using f.gap_dmap V ⊥

theorem drank (f : X ⟶ₒ Y) (V : Y.DCut) :
    len (f.dmap V) + len (V ⊓ f.dker) = len V := by
  rw [len_dmap, gap, sub_add_cancel]

theorem len_dmap_le (f : X ⟶ₒ Y) (V : Y.DCut) : len (f.dmap V) ≤ len V := by
  rw [len_dmap, gap]; exact sub_le_self _ (DCut.len_nonneg _)

theorem len_dmap_of_injective {f : X ⟶ₒ Y} (h : Function.Injective f.dapply) (V : Y.DCut) :
    len (f.dmap V) = len V := by simp [len_dmap, gap, dker_eq_bot.mpr h]

theorem len_dcomap (f : X ⟶ₒ Y) (U : X.DCut) :
    len (f.dcomap U) = len (f.drange ⊓ U) + len f.dker := by
  nth_rw 1 [← f.drank]
  rw [dmap_dcomap, inf_eq_right.mpr (dker_le_dcomap ..)]

end Hom

namespace Iso

variable (e : X ≅ₒ Y)

theorem bijective_dapply : Function.Bijective e.hom.dapply :=
  Hom.bijective_dapply.mpr e.bijective

theorem injective_dapply : Function.Injective e.hom.dapply := e.bijective_dapply.1
theorem surjective_dapply : Function.Surjective e.hom.dapply := e.bijective_dapply.2

@[simp] theorem symm_dapply_dapply (y : Y.DAtom) :
    e.symm.hom.dapply (e.hom.dapply y) = y := by
  apply DAtom.ext; intro b
  rw [Hom.dapply_char_apply, Hom.dapply_char_apply, hom_apply, hom_apply, apply_symm_apply]

@[simp] theorem dapply_symm_dapply (x : X.DAtom) :
    e.hom.dapply (e.symm.hom.dapply x) = x := by
  apply DAtom.ext; intro a
  rw [Hom.dapply_char_apply, Hom.dapply_char_apply, hom_apply, hom_apply, symm_apply_apply]

theorem dcomap_eq (U : X.DCut) : e.hom.dcomap U = e.symm.hom.dmap U := by
  apply DCut.ext; intro y
  rw [Hom.mem_dcomap, Hom.mem_dmap]
  exact ⟨fun h => ⟨_,h,symm_dapply_dapply ..⟩, by
    rintro ⟨x,h,rfl⟩
    rwa [dapply_symm_dapply]⟩

@[simp] theorem dmap_dcomap (U : X.DCut) : e.hom.dmap (e.hom.dcomap U) = U :=
  Hom.dmap_dcomap_of_surjective e.surjective_dapply _

@[simp] theorem dcomap_dmap (V : Y.DCut) : e.hom.dcomap (e.hom.dmap V) = V :=
  Hom.dcomap_dmap_of_injective e.injective_dapply _

@[simp] theorem len_dmap (V : Y.DCut) : len (e.hom.dmap V) = len V :=
  Hom.len_dmap_of_injective e.injective_dapply _

@[simp] theorem len_dcomap (U : X.DCut) : len (e.hom.dcomap U) = len U := by
  rw [dcomap_eq, len_dmap]

/-- `dmap` as an order isomorphism. Inverse is `dcomap`. -/
def dmapIso : Y.DCut ≃o X.DCut where
  toFun := e.hom.dmap
  invFun := e.hom.dcomap
  left_inv := e.dcomap_dmap
  right_inv := e.dmap_dcomap
  map_rel_iff' := fun {U V} => by
    change e.hom.dmap U ≤ e.hom.dmap V ↔ _
    rw [Hom.dmap_le_iff_le_dcomap, dcomap_dmap]

theorem dmapIso_apply (V : Y.DCut) : e.dmapIso V = e.hom.dmap V := rfl
theorem dmapIso_symm_apply (U : X.DCut) : e.dmapIso.symm U = e.hom.dcomap U := rfl

end Iso

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
