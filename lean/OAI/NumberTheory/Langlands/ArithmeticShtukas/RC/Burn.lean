module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Vista
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Render
import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.LawObservations

/-!
# Fuel at an old arithmetic

Realize by a render over a sufficiently large book, using
`Vista.sees`. Render can be switched independently for each
torsion evasion test; hence no need for freshness to be witnessed
by an individual render.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M]
  {m : TFun N M} {c : Corner R m} {U V : N} {g : Mor (m U) (m V)}
open Law

variable [Abel M] [Measured M] {k : Kit c g} {ψ : AF k.p.J R.N}

@[expose] def Kit.Charged (k : Kit c g) (ψ : AF k.p.J R.N) : Prop :=
  observe m.toAF k.p.book.incl = observe c.wire.toAF ψ

namespace Vista

variable [CaptureAPI] [RankGenerationAPI] [ModelAPI]
    (v : Vista R) (e : c.wire.toAF.IsEquiv)
include v e

private theorem render (T : R.C) (hψ : k.Charged ψ) (f : Flame k ψ)
    {P : c.Render → Prop} (p : c.CanRender P) :
    ∃ (r : c.Render) (s : r.low.Scales 1) (h : r.Fits k.p.wires.incl),
      P r ∧ Seen (r.flame k s h) f T := by
  obtain ⟨b,q⟩ := v.sees k T
  let w := b.incl.seq e.equiv.inverse
  let j := k.p.book.incl
  let i : AI (w.seq c.wire.toAF) b.incl := e.equiv.counit.pre b.incl
  obtain ⟨r,s,u,h,t⟩ := Corner.Render.render₂ p w k.p.wires.incl
  refine ⟨r,s,h,t,q _ _ ?_⟩

  calc
    _ = observe ((w.seq m.toAF).seq r.low.toAF) (j.seq r.low.toAF) :=
      observe_iso (((r.fitIso u).trans i).symm) (.refl _)
    _ = observe (w.seq m.toAF) j := observe_post _ _ s
    _ = observe (w.seq c.wire.toAF) ψ := congrArg (fun l => TLaw.pull l w) hψ
    _ = _ := observe_iso i (.refl _)

variable [Abel N] [Measured N] {δ : ℝ}

theorem burn (hk : k.Ready δ) (hψ : k.Charged ψ) (f : Flame k ψ) : f.Fueled δ := by
  obtain ⟨r,s,h,⟨z,d,growth⟩,i⟩ := v.render e (tUnit R.C) hψ f hk.growth
  have hd : f.d = R.deg (k.atom.Z r) := i.d.symm.trans (r.flame_deg k s h)
  have : IsTorsion f.Z := by
    apply R.rk_eq_zero.mp
    rw [← i.rankZ,r.flame_rank]
    exact R.rk_eq_zero.mpr z
  constructor
  · exact i.exchange (r.flame_exchange k s h)
  · refine ⟨inferInstance,?_⟩
    intro T _
    change IsZeroA (f.Z ⊗ₒ T)
    by_contra hn
    obtain ⟨r',s',h',p,i'⟩ := v.render e T hψ f (hk.fresh T _ (R.deg_pos hn))
    have x := i'.degree
    rw [r'.flame_deg_tensor] at x
    exact p.ne x
  · rw [hd]; exact d
  · rw [hd, ← i.joint,r.flame_joint]
    exact growth

end Vista
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
