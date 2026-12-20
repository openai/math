module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.MapTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.PreStrict

/-!
# Diagonal links
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {Z : Sheet} [Z.Length] [Z.Reg]
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {D : Sheet} (G : (UP U C).Map D)
variable (F : ∀ i, Z.Map (C i)) [∀ i, (F i).Total] [∀ i, (F i).PP] [Uniform U F]

/-- Constant map through an ultraproduct of maps. -/
abbrev constant : Z.Map D := G.comp ((map U F).comp (diag U Z))

theorem constant_ob (X : Z.Ob) :
    (constant G F).ob X = G.ob (ob U (fun i => (F i).ob X)) := by
  rw [constant, Map.comp_ob, Map.comp_ob, diag_ob, map_ob F (.const ..)]

theorem constant_arr (f : Z.Arr) :
    (constant G F).arr f = G.arr (arr U (fun i => (F i).arr f)) := by
  rw [constant, Map.comp_arr, Map.comp_arr, diag_arr, map_arr F (.const ..)]

theorem constant_cut [G.PP] (A : Z.Cut) :
    (constant G F).cut A = G.cut (cut U (fun i => (F i).cut A)) := by
  rw [Map.comp_cut, Map.comp_cut, diag_cut, map_cut F (.const ..)]

variable {G F} (l m : (constant G F).Link)

def constantLink : G.UPLink where
  src i := (F i).ob l.src
  tgt := l.tgt
  fits := (Fits.const U l.src).ob F
  dom := by rw [← map_ob F (.const U l.src)]; exact l.dom.2
  iso := l.iso
  iso_on := by rw [← constant_ob G F]; exact l.iso_on
  isIso := l.isIso

@[simp] theorem src_constantLink : (constantLink l).src = fun i => (F i).ob l.src := rfl
@[simp] theorem tgt_constantLink : (constantLink l).tgt = l.tgt := rfl
@[simp] theorem iso_constantLink : (constantLink l).iso = l.iso := rfl

theorem constantLink_arr {f} (hf : f :ₒ l.src ⟶ m.src) :
    (constantLink l).Arr (constantLink m) (fun i => (F i).arr f) (l.arr m f) := by
  refine ⟨.of_forall fun i => (F i).arr_on hf, ?_⟩
  rw [Map.UPLink.arr, ← constant_arr G F]
  rfl

theorem constantLink_cut [G.PP] {A} (ha : A ≤ l.src.full) :
    (constantLink l).Cut (fun i => (F i).cut A) (l.cut A) := by
  have t := (constantLink l).cut_self (.of_forall fun i => (F i).cut_le_fullT ha)
  apply Map.UPLink.cut_of _ t.host
  rw [Map.Link.cut_eq _ t.up_le, ← constant_cut G F]
  exact (l.cut_eq ha).symm

section
variable [∀ i, (F i).StrictAdd]

theorem constantLink_zero : constantLink (0 : (constant G F).Link) = 0 :=
  Map.UPLink.eq_zero (funext fun i => (F i).ob_zero) rfl

theorem constantLink_plus :
    constantLink (l ⊞ m) = (constantLink l).plus (constantLink m) := by
  apply Map.UPLink.eq_plus (funext fun i => (F i).ob_plusT l.src m.src)
  · have t := constantLink_arr (l ⊞ m) l (f := l.src.fst m.src) (by wt)
    rw [Map.Link.arr_fst] at t
    exact t.congr (.of_forall fun i => (F i).arr_fstT ..)
  · have t := constantLink_arr (l ⊞ m) m (f := l.src.snd m.src) (by wt)
    rw [Map.Link.arr_snd] at t
    exact t.congr (.of_forall fun i => (F i).arr_sndT ..)

end

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg] [Z.Tensor] [Z.Rectangle] [Z.ProductLength]
variable [D.Tensor] [G.Sym] [∀ i, (F i).Sym] [∀ i, (F i).StrictMul]

theorem constantLink_one : constantLink (1 : (constant G F).Link) = 1 := by
  apply Map.UPLink.ext (funext fun i => (F i).ob_one)
  rw [iso_constantLink, Map.Link.iso_one, Map.comp_unit_strict]
  exact (Map.Link.iso_one G).symm

theorem constantLink_mul :
    constantLink (l * m) = constantLink l * constantLink m := by
  apply Map.UPLink.ext (funext fun i => (F i).ob_mul
    ((F i).dom_all l.src) ((F i).dom_all m.src))
  rw [iso_constantLink, Map.Link.iso_mul, Map.comp_split_strict _ _ l.dom m.dom,
    Map.comp_ob, Map.comp_ob, diag_ob, diag_ob, map_ob F (.const ..), map_ob F (.const ..)]
  exact (Map.Link.iso_mul (constantLink l).toLink (constantLink m).toLink).symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
