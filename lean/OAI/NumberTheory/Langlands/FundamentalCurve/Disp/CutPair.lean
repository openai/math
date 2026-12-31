module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
public import OAI.NumberTheory.Langlands.WindowDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.ReadGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TraceInstance

/-!
# Cut witnesses
-/

/-!
## Testing an isogeny via two kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Disp

open ArithmeticIntersections Arith
open scoped Ac


variable {R S : Arith} {X : R.C}

/-- A pair of kernels presents a target and a fee object. -/
structure Shows (U V : Sb X) (A N : R.C) : Prop where
  target : Nonempty (IsoA A U.quot)
  loss : Nonempty (IsoA N (V ⊔ U).quot)


variable {U V U' V' : Sb X} {A N : R.C}

theorem shows (U V : Sb X) : Shows U V U.quot (V ⊔ U).quot :=
  ⟨⟨.refl _⟩, ⟨.refl _⟩⟩

theorem Shows.iso {A' N'} (h : Shows U V A N)
    (e : IsoA A A') (f : IsoA N N') : Shows U V A' N' :=
  ⟨h.target.map (e.symm.trans ·), h.loss.map (f.symm.trans ·)⟩

theorem shows_push {f : Mor X A} (hf : f.Epic) (he : f.ker = U) :
    Shows U V A (f.push V).quot :=
  ⟨⟨hf.iso U.proj_epic (by rw [U.ker_proj, he])⟩,
    ⟨(hf.seq (f.push V).proj_epic).iso (V ⊔ U).proj_epic (by
      rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj, Mor.pull_push, he])⟩⟩

theorem Shows.map (h : Shows U V A N) {F : AF R.C S.C} (hF : F.Exact) :
    Shows (F.sub U) (F.sub V) (F A) (F N) where
  target := h.target.map fun e => (F.iso e).trans (hF.rightExact.quotComp_isIso U).iso.symm
  loss := by
    rw [← hF.rightExact.sub_sup]
    exact h.loss.map fun e => (F.iso e).trans (hF.rightExact.quotComp_isIso _).iso.symm

theorem Shows.push (h : Shows U V A N) {Y} (e : IsoA X Y) :
    Shows (e.hom.push U) (e.hom.push V) A N := by
  have iso (W : Sb X) : IsoA W.quot (e.hom.push W).quot := by
    apply W.proj_epic.iso (e.hom_epic.seq (e.hom.push W).proj_epic)
    rw [Sb.ker_proj, Mor.ker_seq, Sb.ker_proj, e.hom_monic.pull_push]
  refine ⟨h.target.map fun f => f.trans (iso _), ?_⟩
  rw [← Mor.push_sup]
  exact h.loss.map fun f => f.trans (iso _)


namespace Shows

variable [SlopeKit R] {v : R.Place} (e : v.Eval)

theorem lower_iff (h : Shows U V A N) (s) :
    e.trace A s = e.trace N s ↔ readGap (fun X => e.trace X s) V U = 0 := by
  rw [(e.trace_reading s).gap_eq, sub_eq_zero, ← e.trace_iso h.target.some,
    ← e.trace_iso h.loss.some]

variable {A' N' : R.C} {s : ℝ}

theorem lower (h : Shows U V A N) (h' : Shows U' V' A' N') (hu : U ≤ U') (hv : V' ≤ V)
    (lo : e.trace A s = e.trace N s) :
    e.trace A' s = e.trace N' s := by
  rw [h.lower_iff e] at lo
  rw [h'.lower_iff e]
  have r := e.trace_reading s
  refine le_antisymm ((r.gap_triangle V' V U').trans ?_) (r.gap_nonneg _ _)
  rw [readGap_of_le _ hv, zero_add]
  exact (r.gap_triangle V U U').trans (by rw [readGap_of_le _ hu, add_zero, lo])


omit [SlopeKit R] in
theorem loss_epi (h : Shows U V A N) (h' : Shows U' V' A' N') (hu : U ≤ U') (hv : V ≤ V') :
    ∃ f : Mor N N', f.Epic :=
  ⟨_, h.loss.some.hom_epic.seq
    ((Sb.quotOfLE_epic (sup_le_sup hv hu)).seq h'.loss.some.inv_epic)⟩

theorem upper (h : Shows U V A N) (h' : Shows U' V' A' N') (hu : U ≤ U') (hv : V ≤ V')
    (hi : e.Done N s) :
    e.Done N' s := by
  obtain ⟨_,hf⟩ := h.loss_epi h' hu hv
  rw [e.done_iff] at hi ⊢
  exact le_antisymm ((e.slope_le_of_epic hf s).trans hi.le) (e.slope_nonneg ..)

omit [SlopeKit R] in
theorem cost [IsTorsion N] {r} (hr : IsTorsionSize r)
    (h : Shows U V A N) (h' : Shows U' V' A' N') (hu : U ≤ U') (hv : V ≤ V')
    (hn : r N = 0) :
    r N' = 0 := by
  obtain ⟨_,hf⟩ := h.loss_epi h' hu hv
  have := IsTorsion.of_epic hf
  exact le_antisymm ((hr.le_of_epic hf).trans hn.le) (hr.nonneg _)

end Shows


/-- Make a horizontal isogeny presenting the pair. -/
theorem isogeny (U V : Sb X) [IsBundle U.quot] [IsTorsion (V ⊔ U).quot] :
    ∃ u : R.Isogeny, Shows U V u.tgt.obj u.loss := by
  let W := U.proj.push V
  have h : Shows U V U.quot W.quot := shows_push U.proj_epic U.ker_proj
  have := IsTorsion.of_iso h.loss.some
  refine ⟨⟨.of W.obj,.of U.quot,W.incl,?_⟩, ?_⟩
  · rw [Bundle.map]
    apply Mor.IsIso.seq (IsoA.inv_isIso _)
    apply Mor.IsIso.seq _ (IsoA.hom_isIso _)
    have g := R.exact W.short
    apply g.monic.isIso
    rw [Mor.epic_iff_range, g.exact.range,
      (IsTorsion.zero (X := W.quot)).eq_to (R.η.map W.proj), Mor.ker_zero]
  · change Shows U V U.quot W.incl.range.quot
    simpa using h


section

variable (r : R.C → ℝ)

/-- Sealed below and above, no residual. -/
structure Seal (A N : R.C) (v : R.Place) (e : v.Eval) (lo hi : ℝ) : Prop where
  lower : e.trace A lo = e.trace N lo
  upper : e.Done N hi
  cost : r N = 0

variable [SlopeKit R] {v : R.Place} {e : v.Eval} {lo hi : ℝ}

variable {r} in
theorem Seal.tensor (hr : IsTorsionSize r) [IsTorsion N]
    (h : Seal r A N v e lo hi) (D : R.Bundle) :
    Seal r (A ⊗ₒ D.obj) (N ⊗ₒ D.obj) v e lo hi where
  lower := by rw [e.trace_iso (tBraid A _), e.trace_iso (tBraid N _),
    e.trace_tensor_bundle, e.trace_tensor_bundle, h.lower]
  upper := by
    apply (e.done_iff_trace ..).mpr
    intro s
    rw [e.trace_iso (tBraid N _), e.trace_iso (tBraid N _),
      e.trace_tensor_bundle, e.trace_tensor_bundle]
    exact mul_le_mul_of_nonneg_left ((e.done_iff_trace ..).mp h.upper s) (R.rank_nonneg _)
  cost := by rw [hr.tensor_right, h.cost, mul_zero]

theorem Shows.trap (hr : IsTorsionSize r) (h : Shows U V A N)
    {U₁ V₁ U₂ V₂ : Sb X} {A₁ N₁ A₂ N₂ : R.C} [IsTorsion N₂]
    (s₁ : Shows U₁ V₁ A₁ N₁) (s₂ : Shows U₂ V₂ A₂ N₂)
    (u₁ : U₁ ≤ U) (u₂ : U₂ ≤ U) (v₁ : V ≤ V₁) (v₂ : V₂ ≤ V)
    (l : Seal r A₁ N₁ v e lo hi) (z : Seal r A₂ N₂ v e 0 hi) :
    Seal r A N v e lo hi where
  lower := Shows.lower e s₁ h u₁ v₁ l.lower
  upper := Shows.upper e s₂ h u₂ v₂ z.upper
  cost := Shows.cost hr s₂ h u₂ v₂ z.cost

theorem Shows.transfer (hr : IsTorsionSize r) (h : Shows U V A N)
    {A' N'} [IsTorsion N'] (s : Shows U V A' N')
    (z : Seal r A' N' v e lo hi) :
    Seal r A N v e lo hi where
  lower := Shows.lower e s h le_rfl le_rfl z.lower
  upper := Shows.upper e s h le_rfl le_rfl z.upper
  cost := Shows.cost hr s h le_rfl le_rfl z.cost

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Disp

end
end

/-!
## Showing an isogeny with two generic cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Disp

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac



variable {R S : Arith} {X Y : R.Bundle} {p : X.Cut} {U : Sb X.obj}

/-- Kernel presentation. -/
theorem sat_induction (P : X.Cut → Sb X.obj → Prop) (h : X.IsSat p U)
    (f : ∀ (B : R.Bundle) (c : Mor X.obj B.obj), P (X.map B c).ker c.ker) : P p U := by
  have := h.2
  specialize f (.of U.quot) U.proj
  rw [← Bundle.fiber_ker, Sb.ker_proj, h.1] at f
  exact f

theorem sat_map (m : AddMap R S) (h : X.IsSat p U) :
    (m.bundle X).IsSat (m.g.sub p) (m.c.sub U) := by
  apply sat_induction (fun p U => (m.bundle X).IsSat (m.g.sub p) (m.c.sub U)) h
  intro B c
  rw [m.exactG.sub_ker, m.exactC.sub_ker, ← m.bundle_map]
  exact Bundle.isSat_ker ..

theorem sat_tensor (D : R.Bundle) (h : X.IsSat p U) :
    (X.tensor D).IsSat ((tRight D.gen).sub p) ((tRight D.obj).sub U) := by
  apply sat_induction
    (fun p U => (X.tensor D).IsSat ((tRight D.gen).sub p) ((tRight D.obj).sub U)) h
  intro B c
  rw [(tRight_exact _).sub_ker, (R.exact_right _).sub_ker]
  simpa [Bundle.map_tensor] using!
    (X.tensor D).isSat_ker (B.tensor D) (c ▷ₐ D.obj)


theorem sat_push (e : IsoA X.obj Y.obj) (h : X.IsSat p U) :
    Y.IsSat ((X.map Y e.hom).push p) (e.hom.push U) := by
  rw [← Bundle.mapIso_hom, IsoA.push_eq_pull, Bundle.mapIso_inv, IsoA.push_eq_pull, ← h.sat_eq]
  exact h.rational.isSat_pull Y e.inv

/-- Witness by generic cuts. -/
structure CutShows (X : R.Bundle) (p q : X.Cut) (A N : R.C) : Prop where
  left : X.Rational p
  right : X.Rational q
  shows : Shows (X.sat p) (X.sat q) A N

namespace CutShows

variable {q : X.Cut} {A N : R.C}

theorem of_sat {V} (h : Shows U V A N) (l : X.IsSat p U) (r : X.IsSat q V) :
    CutShows X p q A N :=
  ⟨l.rational, r.rational, by rw [l.sat_eq, r.sat_eq]; exact h⟩

theorem iso (h : CutShows X p q A N) {A' N'} (e : IsoA A A') (f : IsoA N N') :
    CutShows X p q A' N' :=
  ⟨h.left, h.right, h.shows.iso e f⟩

theorem map (m : AddMap R S) (h : CutShows X p q A N) :
    CutShows (m.bundle X) (m.g.sub p) (m.g.sub q) (m.c A) (m.c N) :=
  of_sat (h.shows.map m.exactC) (sat_map m h.left.isSat) (sat_map m h.right.isSat)


theorem tensor (D : R.Bundle) (h : CutShows X p q A N) :
    CutShows (X.tensor D) ((tRight _).sub p) ((tRight _).sub q)
      (A ⊗ₒ D.obj) (N ⊗ₒ D.obj) :=
  of_sat (h.shows.map (R.exact_right D.obj))
    (sat_tensor D h.left.isSat) (sat_tensor D h.right.isSat)

theorem push {f : Mor X.obj Y.obj} (e : f.IsIso) (h : CutShows X p q A N) :
    CutShows Y ((X.map Y f).push p) ((X.map Y f).push q) A N :=
  of_sat (h.shows.push e.iso) (sat_push e.iso h.left.isSat) (sat_push e.iso h.right.isSat)

theorem based {C : Ac.{0}} {F : AF C R.B} {G : AF C S.B}
    (m : BasedAddMap F G) {x : C} {p q}
    (h : CutShows (F.bundle x) p q A N) :
    CutShows (G.bundle x) (m.cut p) (m.cut q) (m.c A) (m.c N) :=
  (h.map m.toAddMap).push (m.ciso x).hom_isIso

section

variable [R.NeutralTensor] {W : WireClass R} {H : HStage R W}
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}


/-- Jet on the two cuts presents realized jet on both target and fee. -/
theorem jet {w a b} (j : H.HasJet H l s w a b)
    (iso : (H.realizeGrade l w a b).IsIso)
    {x : W.N} {p q A N} (h : CutShows (H.F.bundle x) p q A N) :
    CutShows ((W.ofN x).tensor (l.slots.grade w a b))
      (l.gradeJet s w a b (W.ofN x) (H.realize.cut p))
      (l.gradeJet s w a b (W.ofN x) (H.realize.cut q))
      (H.realize.c ((H.jet H l s w a b).c A))
      (H.realize.c ((H.jet H l s w a b).c N)) := by
  have cmp : (H.realizeCoeff _ _ (H.realizeGrade l w a b) x).IsIso :=
    Mor.IsIso.seq (IsoA.inv_isIso _) ((H.realize.ciso x).tensor iso.iso).hom_isIso
  rw [← j.realize_cut, ← j.realize_cut]
  exact ((h.based j.based).map H.realize.toAddMap).push cmp

end
end CutShows


section

variable [R.NeutralTensor] {W : WireClass R} {H : HStage R W}

theorem lift_rat (ce : H.realize.CutExact) {x : W.N} {p}
    (hp : (W.ofN x).Rational (H.realize.cut p)) :
    (H.F.bundle x).Rational p := by
  rw [← Bundle.d_ne_bot, ← ce, Bundle.d_ne_bot]
  let e := H.realize.ciso x
  change (W.incl.bundle x).Rational
    (((H.realize.bundle (H.F.bundle x)).map _ e.hom).push (H.realize.g.sub p)) at hp
  have u := hp.pull (H.realize.bundle (H.F.bundle x)) e.hom
  have mon : ((H.realize.bundle (H.F.bundle x)).map _ e.hom).Monic :=
    (Bundle.map_isIso _ _ e.hom_isIso).monic
  rw [mon.pull_push] at u
  exact u

private theorem rk_realize (M : H.H.C) : H.H.rk M = R.rk (H.realize.c M) :=
  ((R.rank_iso (H.realize.fiber.app M)).trans (H.realize.rank_eq _)).symm

theorem CutShows.lift (ce : H.realize.CutExact) {x : W.N} {p q A N} [IsTorsion N]
    (h : CutShows (W.ofN x) (H.realize.cut p) (H.realize.cut q) A N) :
    ∃ u : H.H.Isogeny, CutShows (H.F.bundle x) p q u.tgt.obj u.loss ∧
      u.rank = R.rk A := by
  have l := lift_rat ce h.left
  have r := lift_rat ce h.right
  let U := (H.F.bundle x).sat p
  let V := (H.F.bundle x).sat q
  have : IsBundle U.quot := l.isSat.2
  have s := (CutShows.mk l r (Disp.shows ..)).based H.realize.toBasedAddMap
  have : IsTorsion (V ⊔ U).quot := by
    rw [← Arith.rk_eq_zero, rk_realize, R.rk_eq_zero]
    exact IsTorsion.of_iso (s.shows.loss.some.trans h.shows.loss.some.symm)
  obtain ⟨u,hu⟩ := isogeny U V
  refine ⟨u, ⟨l,r,hu⟩, ?_⟩
  exact (H.H.rank_iso u.tgt.iso).symm.trans (((H.H.rk_iso hu.target.some).trans (rk_realize _)).trans
    (R.rk_iso (s.shows.target.some.trans h.shows.target.some.symm)))

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Disp

end
end
