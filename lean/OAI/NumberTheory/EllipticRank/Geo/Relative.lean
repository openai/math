module

public import OAI.NumberTheory.EllipticRank.Geo.Goal
public import OAI.NumberTheory.EllipticRank.Geo.Realize
public import OAI.NumberTheory.EllipticRank.Geo.Assemble

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

open ScaleSeq

open scoped SAM.Clock Stage in
abbrev Live.track {p : ★(Stage)} (l : Live p) (h : EjS 2 ≤ G) : Track p G where
  dial := clock h
  rate := by
    have e : Nbar p = ((★(p.n) : ℕˢ) : ℝˢ) := by standardize; rfl
    rw [e,l.size,N0,hnatCast_pow,q_clock]
  turn := l.turn
  tolerance := by
    have e : (clock h).N = ★(2*p.half) := l.turn.symm
    apply le_trans _ (show ((clock h).N : ℝˢ)⁻¹ ≤ _ from by trop only)
    rw [e]
    standardize; rises

/-- Input claim (supplied by `SAM.sampling`). -/
def NeedsSampling : Prop :=
  ∀ {G : Scale} {kx : Sig G} {C : HX G kx} (c : SAM.Clock G) (V : C.Obj),
    SAM.Sampling c V

private theorem finish (sam : NeedsSampling) (p : ★(Stage)) (l : Live p) :
    Can ★(p.L) (model p) := by
  refine ⟨host p, by standardize; exact p.fits, ?_⟩
  intro G kx C h V d odd u active
  let a : Console p V := {
    hostAction := u
    live := fun g ready => active _ (by standardize with ready; exact ready)
    length := d
    odd := odd }
  let := l.track h
  have : (meter p G).Fast := inferInstanceAs ((clock h).Fast)
  exact a.block (sam _ _)

/-- A stock with veto (per `Goal`), given Sampling. -/
theorem relative (sam : NeedsSampling) : Goal := by
  intro L h
  obtain ⟨p,l,eL,ee⟩ := realize h
  rw [← ee,← eL]
  exact finish sam p l

end OAI.NumberTheory.EllipticRank.Geo
