module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.StableLine

/-!
# IntegralColumns fixed
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid Filter

lemma fixed_radix : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}, OrbitContext X f m C →
    ∀ {D r}, Deep X e D → Huge (radix r) → Subpower (radix r) C →
    ∀ {v : IntegralColumns X e}, Subpower (radix r) ☆(‖v‖) →
    ☆(BelowThreshold (wt e X.X.weight) v) →
    (∀ y, Within X f m C y → Leads X e (radix r ^ (2*D)) v y) →
    ☆(Whole (gammaOn X.X f e) v) := by
  eventually M =>
  intro _ _ _ X sc e st Z f m C bay D r deep hr low v sm sub near
  have := ‡finite_track sc.limited sc.good st
  obtain ⟨R⟩ := ‡receiver sc st
  obtain ⟨shine,-⟩ := ‡shining sc st bay
  obtain ⟨A,ha,pal⟩ := ‡palette sc bay st hr low
  let B := ☆(TranslateBasis.quote (Fintype.card (e.idx X.X.n)) A ⌊‖v‖⌋₊)
  have hb : SubpowerBound (radix r) B := by
    have hv : SubpowerBound (radix r) ☆(⌊‖v‖⌋₊) := ⟨hr,sm.of_le (by
      transfer;exact Nat.floor_le (norm_nonneg _))⟩
    apply (‡SubpowerBound.fee (‡rank_std X e) ha hv).lower
    transfer +zeta; exact le_rfl
  by_contra ne
  obtain ⟨S,d,wake,le,cheap,bad⟩ : ∃ (S : WeightSummand (X.track e)) (d : ★ℕ),
      ☆(Wake (gammaOn X.X f e) v S d) ∧ d ≤ B ∧ ☆(OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.SmallBasis S B) ∧
      ☆(WeightStep (gammaOn X.X f e) v r) := by
    transfer +zeta [pal,ne,(hb.cheap.lt hr).le]
    obtain ⟨S,d,g,l,c⟩ := pal.orbit (rowbox_floor v)
    exact ⟨_,_,g,l,c,pal.stirs (by rename_i h; exact_mod_cast h) ne⟩
  have := ‡finite_deck S
  have pos : 0 < 2*D := by obtain ⟨_,_,h⟩ := deep;omega
  have pace := ‡paced hr pos
  have lift {x} (h : Subpower (radix r) x) := h.trans
    (Poly.self.of_le (le_self_pow₀ hr.one_le pos.ne')) hr.nonneg pace.huge
  have c := ‡cheap_of_small S (A:=B) (by transfer [cheap];exact cheap) (lift hb.cheap)
  refine ‡quiet R 0 pace deep bay (lift low) wake (lift (hb.lower le).cheap) (lift sm) c ?_ ?_ bad
  · transfer [sub];simpa
  intro y t
  refine ⟨‡steady R pace.huge c ?_, ?_, near y t⟩
  · unfold Within at t
    transfer [wake,t,shine]
    obtain ⟨_,h,rfl⟩ := t
    exact fun g m => shine.still S (Wake.still wake) g (h.2.2 m)
  · transfer [sc.good]
    rename_i h
    simp only [Int.cast_zero,sub_zero]
    exact rings_eval (e:=e) h y S

lemma whole : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}, OrbitContext X f m C →
    ∀ {v : IntegralColumns X e}, ☆(FixesTensor (X.X.V.fiber (f.lift m)).mt e v) →
      ☆(Whole (gammaOn X.X f e) v) := by
  eventually M =>
  intro _ _ _ X sc e st Z f m C bay v keep
  have := ‡finite_track sc.limited sc.good st
  obtain ⟨D,deep,-⟩ := ‡deep X e
  obtain ⟨_,hr,low,sm⟩ := ((‡tick_tock).eventually (dawn.and ((late C).and (late ☆(‖v‖))))).exists
  refine ‡fixed_radix sc st bay deep hr low sm ?_ (fun y t => ‡leads X e _ v y ?_)
  · have g := sc.good
    transfer [keep,g]
    exact submerged_iff.mpr ((keeps_iff_std g).mp keep).1
  · unfold Within at t
    transfer [keep,t]
    obtain ⟨_,h,rfl⟩ := t
    exact (keeps_iff.mp (fun g mg => keep g (h.2.2 mg))).2

lemma comparesInvariants : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}, OrbitContext X f m C →
    ☆(InvariantComparison (X.X.V.fiber (f.lift m)).mt e (gammaOn X.X f e)) := by
  eventually M =>
  intro _ _ _ X sc e st Z f m C bay
  have w (v : IntegralColumns X e) := ‡whole sc st bay (v:=v)
  obtain ⟨s,b⟩ := ‡shining sc st bay
  transfer [w,s,b]
  exact s.full b w

lemma orbitBounds : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}, OrbitContext X f m C →
    ∀ {u}, Huge u → Subpower u C →
    ∃ H, Subpower u H ∧ ☆(OrbitBounds X.X f m e H) := by
  eventually M =>
  intro _ _ _ X sc e st Z f m C bay u hu low
  have := ‡finite_track sc.limited sc.good st
  obtain ⟨A,h,pal⟩ := ‡palette sc bay st hu low
  refine ⟨_,(‡SubpowerBound.budget (‡rank_std X e) h).cheap,?_⟩
  have r := ‡comparesInvariants sc st bay
  transfer [pal,r]
  exact r.reward pal

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
