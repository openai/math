module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.FlameMap
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # The flame in a low realization -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M]
  {m : TFun N M} {c : Corner R m} {U V : N} {g : Mor (m U) (m V)}

omit [R.NeutralTensor] in
theorem n_rank (H : R.N) : R.rk (R.nObj H) = len R.N H :=
  R.rank_iso (R.ofN H).iso

omit [R.NeutralTensor] in
theorem n_deg (X : R.C) (H : R.N) :
    R.deg (X ⊗ₒ R.nObj H) = R.deg X * len R.N H := by
  have hz : R.deg (R.nObj H) = 0 := (R.neutral_ofN H).deg
  rw [R.deg_tensor_right,n_rank,hz]; ring

namespace Corner.Render

variable {I J : Ac.{0}} (r : c.Render)

@[expose] def Fits (w : AF I N) : Prop :=
  ∀ ⦃X Y : I⦄ (f : Mor X Y), r.agrees (w.map f)

@[expose] def fitIso {w : AF I N} (h : r.Fits w) :
    AI (w.seq (m.toAF.seq r.low.toAF)) (w.seq c.wire.toAF) where
  app X := ⟨r.toWire _,r.ofWire _,(h (aid X)).2.1,(h (aid X)).1⟩
  natural f := (h f).2.2

@[expose] def home (g : Mor (m U) (m V)) : Mor (c.wire U) (c.wire V) :=
  r.ofWire U ≫ₐ r.low.map g ≫ₐ r.toWire V


private def push (w : AF I N) (x : Folio I) : Folio N := Book.node (w.map x.2.2)

variable [Abel M] [Measured M]

theorem render₂ [Countable I] [∀ x y : I, Countable (Mor x y)]
    [Countable J] [∀ x y : J, Countable (Mor x y)]
    {P : c.Render → Prop} (h : c.CanRender P) (u : AF I N) (v : AF J N) :
    ∃ r : c.Render, r.low.Scales 1 ∧ r.Fits u ∧ r.Fits v ∧ P r := by
  obtain ⟨r,s,k,hp⟩ := h _ ((Set.countable_range (push u)).union (Set.countable_range (push v)))
  exact ⟨r,s,fun _ _ f => k _ (.inl ⟨Book.node f,rfl⟩),fun _ _ f => k _ (.inr ⟨Book.node f,rfl⟩),hp⟩

theorem takes (s : r.low.Scales 1) {p : Pocket N M} {a : p.Card U V}
    (h : r.Fits p.wires.incl) (hg : a.Reads m.toAF g) :
    a.Takes c.wire.toAF (p.book.incl.seq r.low.toAF) (r.home g ▷ₐ r.low p.battery) := by
  apply (Pocket.Card.Takes.forward hg s).rewire (r.fitIso h)
  have eq : r.low.map g ≫ₐ r.toWire V = r.toWire U ≫ₐ r.home g := by
    have hi : r.toWire U ≫ₐ r.ofWire U = aid _ := (h (aid a.src)).2.1
    rw [home,← Mor.seq_assoc (r.toWire U), hi, Mor.aid_seq]

  change forward r.low (g ▷ₐ p.battery) ≫ₐ r.toWire V ▷ₐ r.low p.battery =
    r.toWire U ▷ₐ r.low p.battery ≫ₐ _
  calc
    _ = (r.low.map g ≫ₐ r.toWire V) ▷ₐ r.low p.battery := by unfold forward; strings [r.low]
    _ = _ := by rw [eq]; strings

variable (k : Kit c g) (s : r.low.Scales 1) (h : r.Fits k.p.wires.incl)

@[expose] def flame (s : r.low.Scales 1) (h : r.Fits k.p.wires.incl) :
    Flame k (k.p.book.incl.seq r.low.toAF) where
  ε := r.home k.atom.e ▷ₐ r.low k.p.battery
  γ := r.low k.p.battery ◁ₐ r.home g
  e := r.takes s h k.readsE
  gT := by
    have eq : turn (r.low k.p.battery ◁ₐ r.home g) = r.home g ▷ₐ r.low k.p.battery := by
      unfold turn; strings
    rw [eq]
    exact r.takes s h k.readsG


private theorem eps :
    (r.flame k s h).comb.eps = r.arrow k.atom.e ▷ₐ (r.flame k s h).comb.H := rfl

private theorem gamma :
    (r.flame k s h).comb.gamma = (r.flame k s h).comb.H ◁ₐ r.arrow g := rfl

theorem flame_exchange : (r.flame k s h).comb.Exchange :=
  Comb.exchange_literal (r.gamma k s h)

private def iso :
    IsoA (r.flame k s h).Z (k.atom.Z r ⊗ₒ R.nObj (r.low k.p.battery)) :=
  Comb.literalZ (r.eps k s h)

theorem flame_rank : R.rk (r.flame k s h).Z = R.rk (k.atom.Z r) := by
  rw [R.rk_iso (r.iso k s h), R.rk_tensor, n_rank, s.len_eq, k.mass,mul_one]

theorem flame_deg : R.deg (r.flame k s h).Z = R.deg (k.atom.Z r) := by
  rw [R.deg_iso (r.iso k s h), n_deg, s.len_eq,k.mass,mul_one]

theorem flame_deg_tensor (T : R.C) :
    R.deg ((r.flame k s h).Z ⊗ₒ T) = R.deg (k.atom.Z r ⊗ₒ T) := by
  let i : IsoA _ ((k.atom.Z r ⊗ₒ T) ⊗ₒ R.nObj (r.low k.p.battery)) :=
    ((r.iso k s h).tensor (.refl T)).trans ((tAssoc ..).trans
      (((IsoA.refl _).tensor (tBraid ..)).trans (tAssoc ..).symm))
  rw [R.deg_iso i,n_deg,s.len_eq,k.mass,mul_one]


theorem flame_joint :
    R.deg (r.flame k s h).comb.jointCo = R.deg (k.atom.Z r ⊗ₒ k.roof.block r) := by
  rw [R.deg_iso (Comb.literalJoint (r.gamma k s h))]
  exact r.flame_deg_tensor k s h _

end Corner.Render
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
