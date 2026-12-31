module
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongTI
public import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Moving a corner along a strong arithmetic map. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open ArithmeticIntersections Arith
open scoped Ac

variable {N M : Ac.{0}} [Tensor N] [Tensor M] {m : TFun N M}
    {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
    (c : Corner R m) {d : Map R S} (h : d.Strong)
    {U V : N}

omit [R.NeutralTensor] [S.NeutralTensor] in
theorem advance_generic (d : Map R S) : d.gT.Scales 1 :=
  AF.scales_one_iff.mpr ⟨d.exactG,d.rank_eq⟩

theorem advance_neutral : h.neutral.Scales 1 :=
  AF.scales_one_iff.mpr ⟨h.exact_neutral,h.len_neutral⟩

@[instance_reducible]
def advance : Corner S m where
  wire := c.wire.seq h.neutral
  emb := c.emb.seq d.gT
  iso := ((c.iso.post d.gT).copyEnds (TFun.seq_assoc ..) (TFun.seq_assoc ..)).trans
    ((h.neutralGenTI.symm.pre c.wire).copyEnds rfl (TFun.seq_assoc ..).symm)

theorem advance_emb [Abel M] [Measured M] (sc : c.emb.Scales 1) :
    (c.advance h).emb.Scales 1 :=
  sc.seq_one (advance_generic d)

theorem advance_iso (X : N) :
    (c.advance h).iso.app X = d.g.iso (c.iso.app X) := by
  apply IsoA.ext
  change _ ≫ₐ aid _ = _
  rw [Mor.seq_aid]
  rfl

theorem advance_gen (g : Mor (m U) (m V)) :
    (c.advance h).gen g = d.g.map (c.gen g) := by
  rw [gen, advance_iso, advance_iso,gen, AF.map_seq, AF.map_seq]
  rfl


variable {c}

@[instance_reducible]
def Atom.advance (a : c.Atom) : (c.advance h).Atom where
  aux := d.c a.aux
  n := a.n
  z := a.z
  a := d.c.map a.a
  e := a.e

@[instance_reducible]
def Roof.advance {g : Mor (m U) (m V)} (b : c.Roof g) : (c.advance h).Roof g where
  P := d.c b.P
  den := d.c.map b.den
  num := d.c.map b.num
  roof := by rw [advance_gen]; exact d.roof b.roof
  isIso := by
    change ((d.c.seq S.η).map b.den).IsIso
    apply Mor.IsIso.of_seq_left _ (d.fiber.app (c.coh U)).hom_isIso
    rw [d.fiber.natural]
    exact (IsoA.hom_isIso _).seq (d.g.map_isIso b.isIso)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
