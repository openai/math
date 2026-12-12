module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.SinglePoint

/-!
# Gap at limited price
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

lemma frosty : ∀ᵂ M, ∀ {x}, Tiny x → ∀ {D : ℕ}, 0 < D →
    ∃ r, Huge (radix r) ∧ Surf (radix r ^ D) x := by
  eventually M =>
  intro x t D pos
  rcases le_or_gt x 0 with l|l
  · obtain ⟨r,h⟩ := ((‡tick_tock).eventually dawn).exists
    exact ⟨_,h,Mist.zero.mono l⟩
  have u := t.inv l
  obtain ⟨r,-,h,-,s⟩ := ‡feather_pace u.log.log (Subpower.one u.log.log)
  have le := ((s.pow h.nonneg D u.log.log).lt u.log.log).le
  have g : Availability.Gap (sExp (radix r ^ D)) x⁻¹ :=
    ⟨(h.pow pos.ne').exp,u,u.subpower_log.of_le
      ((RealAPI.exp_le_exp.mpr le).trans_eq (RealAPI.exp_log u.log.pos))⟩
  exact ⟨_,h,inv_inv x ▸ g.inv⟩

lemma gap : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {s : ★(X.X.H.Mark)} {v : ★(e.idx X.X.n → ℤ)} {y : ★(e.idx X.X.n → ℂ)},
    ☆(X.X.Here s) → ReturnEstimates.Pays (i := X.index) .small ☆(X.X.place s) →
    Limited ☆(‖v‖) →
    ☆(Int.cast ∘ v ∈ ((pan X.X.V e).fiber s).W 0) →
    ☆(y ∈ ((pan X.X.V e).fiber s).F 0) →
    Tiny ☆(dist (Int.cast ∘ v) y) →
    ☆(FixesTensor (X.X.V.fiber s).mt e v) := by
  eventually M =>
  intro _ _ _ X sc e st s v y here pay sm w flag tiny
  have g := sc.good
  have := ‡finite_track sc.limited g st
  obtain ⟨D,deep,pos⟩ := ‡deep X e
  obtain ⟨r,hr,surf⟩ := ‡frosty tiny (show 0 < 2*D by positivity)
  have := ‡ReturnEstimates.book
  obtain ⟨Z,f,perch,c⟩ := ‡perch g sc.limited hr
    (pay.step (ReturnEstimates.soundLow hr).stepSmall)
  obtain ⟨m,C,bay,lift,rfl,only⟩ :=
    ‡singleton_bay (f:=f) (by transfer [perch];exact perch.1)
      (by transfer [perch];exact perch.2.1)
      (by transfer [perch];exact perch.2.2) here
  have h : ☆(Whole (gammaOn X.X f e) v) := by
    have t := ‡fixed_radix sc st bay deep hr c (v := ✧v)
    have sh := sm.subpower hr
    specialize t (sh.of_le (by transfer; exact le_rfl)) (by
      transfer [w,g]
      rw [pan_fiber,eval_W_std (g.W s),neg_zero] at w
      exact submerged_iff.mpr w) (fun t ht => by
        rw [only t ht]
        exact ⟨✧y,by transfer [flag];rw [pan_fiber] at flag;exact flag,
          surf.mono (by transfer;exact le_rfl)⟩)
    transfer [t];exact t
  have full := ‡comparesInvariants sc st bay
  transfer [h,full,lift]
  rw [←lift]
  exact (full.fixed _).mpr h

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
