module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.LimitSig
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.LimitService
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C11.Build.ZeroEnergy
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Prefix

/-! # Horizontal limit: assembly -/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Build
open Sheet Diag

namespace Route.Landing
variable [UPTheory]
  {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
  [D.G.Linear KB] [D'.G.Linear KB] [D'.G.Linear ℂ]
  {ι : Type 1} {U : Ultrafilter ι} {u : Ultrafilter ℕ}
variable {β : Beta} {G : QGroup} {F : W.Strong T}
  {L : Joint U T D} {M : Joint u D D'}
  {b : Route β G F L M}
variable {N : Joint (jointU u U) T D'}
  {ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N}

private theorem final [Deg.CompareLimit] [FreeUl u]
    [Pack.Theory.{1}] [FlatTheory.{0,1,1}] [FreeUl U] [FreeUl (jointU u U)]
    (s : b.Landing ν) (he : b.E = 0) (hv : Plane.Vanish u b.w) :
    s.r.Final b.v.words PProbe.translate where
  valid := s.valid
  agrees := s.agrees
  neutral := s.neutral he hv
  prefixCall p A := by
    obtain ⟨c, rfl⟩ := b.exists_pair A
    exact c.prefixCall s p

end Route.Landing

public theorem horizontal
    [Deg.CompareLimit] [Pack.Theory.{1}] [FlatTheory.{0,1,1}]
    [Realize.PadLimitService.{0,1}] :
    HorizontalTask := by
  constructor
  intro _ G hG W T D D' _ _ _ _ _ _ _ _ _ _ _ Φ _ hpad F _ _
      ι U _ L _ _ R u hu M _ _ reps hr N _ _ R' ν hf β l X w e E hn v hv
      central hrz hc
  obtain rfl := hv.src
  have : FreeUl u := FreeUl.of_nat hu
  have : FreeUl (jointU u U) := fubiniOn.free ν.inj
  choose r vis hsim hp using hrz
  let b : Route β G F L M := ⟨hu, _, w, e, E, hn, l, v, hv, r, vis, hsim⟩
  obtain ⟨s⟩ := b.exists_landing ν
  refine ⟨s.r, s.valid, s.agrees, fun h => ⟨s.final (hc h).1 (hc h).2, ?_⟩⟩
  refine Realize.PadLimitService.padded hf (fun i => (hsim i).valid) s.valid s.flat
    (fun i => hp i h) ?_ ?_
  · intro i I _ _ _ A
    have g := (hn.stage i).law.law (0 : I → PProbe)
    have d := g.law (A := A) trivial
    exact ⟨d.bot, g.full trivial, fun h₁ h₂ => d.inf h₁ h₂⟩
  · intro I _ _ _ m k a A y link hy
    let c : b.Pair I := ⟨a, A, k, link⟩
    obtain ⟨x,hx⟩ := c.recover m hy
    exact ⟨x, (c.bundle s m).recover_iff.mp (c.recovering s m hx), hx.ev⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Build
