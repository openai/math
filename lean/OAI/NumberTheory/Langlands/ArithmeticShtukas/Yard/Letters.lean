module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Send

/-!
# Stationary spine through recore
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

structure Station extends Passage where
  K : Ac.{0}
  [tensor : Tensor K]
  home : TFun K A.N
  ambient : Graded K.op PIT.Grade

attribute [instance] Station.tensor

namespace Station

variable (q : Station)

abbrev reed : TFun q.K.op q.N₀ :=
  (q.home.seq (q.c.V.bconst q.A)).op
abbrev reed' : TFun q.K.op q.N₀' :=
  (q.home.seq (q.c'.V.bconst q.A)).op

abbrev spine := q.reed.seq q.inD
abbrev spine' := q.reed'.seq q.inD'

abbrev base := q.ambient.moveAlong q.spine
abbrev base' := q.ambient.moveAlong q.spine'

lemma F_spine {X Y : q.K.op} (f : Mor X Y) :
    q.F.map (q.spine.map f) = q.spine'.map f :=
  q.F_inner (q.reed.map f)

lemma F_spine_unit :
    q.F.map q.spine.unit.hom = q.spine'.unit.hom := by
  change q.F.map (aid _ ≫ₐ _) = aid _ ≫ₐ _
  erw [Mor.aid_seq, Mor.aid_seq]
  exact q.F_inner q.reed.unit.hom

lemma F_spine_mul (X Y) :
    q.F.map (q.spine.mul X Y).hom = (q.spine'.mul X Y).hom := by
  change q.F.map (aid _ ≫ₐ _) = aid _ ≫ₐ _
  erw [Mor.aid_seq, Mor.aid_seq]
  exact q.F_inner (q.reed.mul X Y).hom

lemma F_base_unit :
    q.F.map q.base.unit.hom = q.base'.unit.hom :=
  (q.F.map_seq ..).trans (congrArg₂ _ q.F_spine_unit (q.F_spine q.ambient.unit.hom))

lemma F_base_mul {g h k} (e : g + h = k) :
    q.F.map (q.base.mul e) = q.base'.mul e :=
  (q.F.map_seq ..).trans (congrArg₂ _ (q.F_spine_mul ..) (q.F_spine (q.ambient.mul e)))

end Station

structure Folio extends Station where
  dress : Suit toStation.base
  dress' : Suit toStation.base'

namespace Dye

variable {K : Ac.{0}} [Tensor K] {A : Cloud} [QLinear A.C]
variable (d : Dye A) (w : ℝ) (r : TFun K A.N) (G : Graded K PIT.Grade)
variable (s : Suit (G.moveAlong (r.seq A.armorInner.incl)))

@[instance_reducible]
def staticInk : s.coat.Ink A.armor.B.A where
  toMedium := d.medium w
  unit := by
    change (d.medium w).ok (A.armor.B.F.map ((aid _ ≫ₐ _) ≫ₐ _))
    erw [Mor.aid_seq, AF.map_seq]
    exact (d.medium w).seq (d.inner w r.unit.hom) (d.inner w (r.map G.unit.hom))
  unit_inv := by
    change (d.medium w).ok (A.armor.B.F.map (_ ≫ₐ _ ≫ₐ aid _))
    erw [Mor.seq_aid, AF.map_seq]
    exact (d.medium w).seq (d.inner w (r.map G.unit.inv)) (d.inner w r.unit.inv)
  mul e := by
    change (d.medium w).ok (A.armor.B.F.map ((aid _ ≫ₐ _) ≫ₐ _))
    erw [Mor.aid_seq, AF.map_seq]
    exact (d.medium w).seq (d.inner w (r.mul _ _).hom) (d.inner w (r.map (G.mul e)))

end Dye


namespace Folio

variable (q : Folio)

abbrev R := q.dress.R
abbrev R' := q.dress'.R

abbrev left := q.dress.coat
abbrev right := q.dress'.coat

abbrev ink (w : ℝ) := q.dye.staticInk w q.reed q.ambient q.dress

abbrev ink' (w : ℝ) := q.dye'.staticInk w q.reed' q.ambient q.dress'

end Folio

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
