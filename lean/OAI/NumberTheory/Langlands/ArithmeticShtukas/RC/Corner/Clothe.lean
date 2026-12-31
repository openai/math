module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedNeutrals
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Dress
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSat

/-! Passing a collision corner to the based arithmetic. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]

namespace Corner

variable {N M : Ac.{0}} [Tensor N] [Tensor M]
  {U V : N} {m : TFun N M} {c : Corner R m}

def BasedAt (c : Corner R m) : Prop :=
  ∀ X, R.basedG.mem (c.emb X)

variable (k : c.BasedAt)

@[instance_reducible]
def based (k : c.BasedAt) : Corner R.based m where
  wire := c.wire.seq R.baseNeutrals
  emb := R.basedG.liftT c.emb k
  iso := {
    app X := R.basedG.liftIso (c.iso.app X)
    natural f := c.iso.natural f
    mul X Y := (c.iso.mul X Y).trans (by
      let t := c.wire.mul X Y
      change _ = _ ≫ₐ (R.nGenT.mul _ _).hom ≫ₐ R.nGenT.map (aid _ ≫ₐ t.hom)
      rw [Mor.aid_seq]; rfl)
    unit := c.iso.unit.trans (by
      change _ = R.nGenT.unit.hom ≫ₐ R.nGenT.map (aid _ ≫ₐ c.wire.unit.hom)
      rw [Mor.aid_seq]; rfl)
  }

variable {g : Mor (m U) (m V)}

@[instance_reducible]
def Roof.based (b : c.Roof g) (h : Based b.P) : (based k).Roof g where
  P := h.lift
  den := b.den
  num := b.num
  isIso := by
    exact (Mor.Monic.isIso (show _ from b.isIso.monic) (show _ from b.isIso.epic))
  roof := b.roof

@[instance_reducible]
def Atom.based (a : c.Atom) (h : Based a.aux) : (based k).Atom where
  aux := h.lift
  z := a.z
  n := a.n
  a := a.a
  e := a.e

@[instance_reducible]
def Render.based (r : c.Render) : (based k).Render where
  low := r.low.seq R.baseNeutrals
  toWire X := r.toWire X
  ofWire X := r.ofWire X


private theorem quot_iso {X Y : R.based.C} (f : Mor X Y) :
    Nonempty (IsoA (R.unbase.c f.range.quot) (R.unbase.c.map f).range.quot) := by
  rw [← R.unbase.exactC.rightExact.sub_range]
  exact ⟨(R.unbase.exactC.rightExact.quotComp_isIso _).iso.symm⟩

theorem based_block (b : c.Roof g) (h : Based b.P) (r : c.Render) :
    Nonempty (IsoA (R.unbase.c ((b.based k h).block (r.based k))) (b.block r)) :=
  quot_iso _

theorem based_Z (a : c.Atom) (h : Based a.aux) (r : c.Render) :
    Nonempty (IsoA (R.unbase.c ((a.based k h).Z (r.based k))) (a.Z r)) :=
  quot_iso _

omit [R.NeutralTensor] in
private theorem shiftRat {A B A' B' : R.Bundle} (h : A = A') (h' : B = B')
    {f : Mor A.gen B.gen} {f' : Mor A'.gen B'.gen} (e : HEq f f') :
    A.Rat B f ↔ A'.Rat B' f' := by cases h; cases h'; cases e; rfl

omit [R.NeutralTensor] in
private theorem shiftD {A A' : R.Bundle} (h : A = A') {q : A.Cut} {q' : A'.Cut}
    (e : HEq q q') : A.d q = A'.d q' := by cases h; cases e; rfl


theorem based_bundle (X) : R.unbase.bundle ((based k).bund X) = c.bund X :=
  unbase_ofN _

theorem based_rat : (based k).Rational g ↔ c.Rational g := by
  unfold Rational
  rw [← unbase_slice.cutExact.rat_iff]
  exact shiftRat (based_bundle k U) (based_bundle k V) .rfl

variable [Abel M]

theorem based_sub (X : M) (p : Sb X) :
    R.unbase.g.sub ((based k).emb.sub p) = c.emb.sub p :=
  R.unbase.exactG.rightExact.sub_range ((based k).emb.map p.incl)

theorem based_rational (p : Sb (m U)) : (based k).IsRational p ↔ c.IsRational p := by
  unfold IsRational
  rw [← Bundle.d_ne_bot, ← Bundle.d_ne_bot,
    ← unbase_slice.cutExact, R.unbase.exactG.rightExact.sub_push, based_sub]
  exact not_congr (by
    rw [← shiftD (based_bundle k U) (q' := (c.iso.app U).hom.push (c.emb.sub p)) .rfl]; rfl)

private theorem unbase_tors (T : R.based.C) :
    IsTorsion (R.unbase.c T) ↔ IsTorsion T := by
  rw [← R.rk_eq_zero, ← R.based.rk_eq_zero]; rfl

private theorem unbase_deg {T : R.based.C} {X : R.C} (e : IsoA (R.unbase.c T) X) :
    R.based.deg T = R.deg X :=
  R.deg_iso e

private theorem unbase_deg₂ {T T' : R.based.C} {X Y : R.C}
    (e : IsoA (R.unbase.c T) X) (e' : IsoA (R.unbase.c T') Y) :
    R.based.deg (T ⊗ₒ T') = R.deg (X ⊗ₒ Y) :=
  R.deg_iso (e.tensor e')

section
variable [Measured M] [Abel N] [Measured N]

theorem Collides.based (h : c.Collides) : (based k).Collides := by
  intro U V hv g hg δ hδ
  obtain ⟨a,b,h₁,h₂⟩ := h hv g ((based_rat k).mp hg) δ hδ
  obtain ⟨a',ha,ha'⟩ := a.dress
  obtain ⟨b',hb,hb'⟩ := b.dress
  refine ⟨a'.based k ha, b'.based k hb, ?_, ?_⟩
  · intro S hs
    obtain ⟨r,hr,hrs,ht,hpos,hdeg⟩ := h₁ S hs
    refine ⟨r.based k, hr.seq_one R.baseNeutrals_scales, hrs, ?_⟩
    obtain ⟨e⟩ := based_Z k a' ha r
    obtain ⟨d⟩ := based_block k b' hb r
    rw [ha'] at e
    rw [hb'] at d
    unfold Growth
    rw [unbase_deg e, unbase_deg₂ e d, ← unbase_tors]
    exact ⟨IsTorsion.of_iso e, hpos,hdeg⟩
  · intro T ht ε hε S hs
    have : IsTorsion (R.unbase.c T) := (unbase_tors _).mpr ht
    obtain ⟨r,hr,hrs,hdeg⟩ := h₂ (R.unbase.c T) ε hε S hs
    refine ⟨r.based k, hr.seq_one R.baseNeutrals_scales, hrs, ?_⟩
    obtain ⟨e⟩ := based_Z k a' ha r
    rw [ha'] at e
    rw [unbase_deg₂ (T' := T) e (.refl _)]
    exact hdeg

theorem based_oldSat (h : OldSat c) : OldSat (based k) where
  collision := Collides.based k h.collision
  dense p ε hε := by
    obtain ⟨q,d,r,s⟩ := h.dense p ε hε
    exact ⟨q,d,(based_rational k q).mpr r,s⟩

end

theorem basedAt (d : m.SubquotDense) (h : c.emb.Exact) : c.BasedAt := by
  intro Y
  obtain ⟨X,Z,i,p,hi,hp⟩ := d Y
  exact ⟨c.wire X, c.emb Z, c.emb.map i ≫ₐ (c.iso.app X).hom, c.emb.map p,
    (h.map_monic hi).seq (c.iso.app X).hom_monic, h.map_epic hp⟩

theorem based_scales [Measured M] (h : c.emb.Scales 1) :
    (based k).emb.Scales 1 where
  exact := by
    intro _ _ _ _ _ a
    have b := h.exact a
    exact ⟨b.monic,b.exact,b.epic⟩
  len_mul := h.len_mul
  nonneg := h.nonneg

end Corner
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
