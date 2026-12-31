module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Banner
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Slide.CellArrow
import OAI.NumberTheory.Langlands.Propagation

/-! # Generating an arbitrary active cut by an active banner -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low Display

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
  {R : Stage B}

namespace Theater.Back

variable [U.CI] {T : Theater L R} (k : T.Back)
  {X Y : (L.rig U).actor.op.N}

variable (h : L.Valid P)

private lemma reads {d} (f : Mor ((L.rig U).actor.W.eval d Y.unop)
      ((L.rig U).actor.W.eval d X.unop))
    (hr : (L.rig U).Robust d f)
    {s : Script B D U Y.unop X.unop} (hs : L.Reads f s)
    (g : (L.rig U).actor.op.W.Mat X Y)
    (e : (L.rig U).actor.op.W.coeff g d = f.op) :
    k.Banner h d g (fun i z => B.W.mop (s i z)) where
  print r z := by
    have p := ((L.incl r).rel_arr f).then_spree (h.reads_reindex hs r z)
    unfold Sight.MatchesMat
    rw [e]
    exact p.op (T.train h r z).scalar
  cover r z := by
    rw [e]
    exact (Cloud.Spree.op_covers_op_iff (T.train h r z).scalar).mpr
      ((h.receives_reindex r z).covers hr)

public theorem generator (sep : Display.Separable a P)
    {d} (p : Sb ((L.rig U).actor.op.W.eval d X)) :
    ∃ (f : (L.rig U).actor.op.W.Mat X X) (fs : Scroll B U D X X),
      ((L.rig U).actor.op.W.coeff f d).range = p ∧
      k.Banner h d f fs ∧ ∀ i, (Set.range (fs i)).Countable := by
  change Sb ((L.rig U).actor.W.eval d X.unop).op at p
  obtain ⟨f,hf,hr,s,sc,hs⟩ := h.cell_cogenerator sep p.unop
  obtain ⟨g,e⟩ := (L.rig U).actor.op.W.X_coeff_surj (X := X) (Y := X) (d := d) f.op
  refine ⟨_,_,?_,k.reads h f hr hs g e, ?_⟩
  · erw [e, ← Sb.op_ker, hf, Sb.op_unop]
  · intro i
    exact ((sc i).image B.W.mop).mono (by rintro _ ⟨z,rfl⟩; exact ⟨_,⟨z,rfl⟩,rfl⟩)

end Theater.Back
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
