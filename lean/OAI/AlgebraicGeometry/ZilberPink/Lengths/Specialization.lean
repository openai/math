module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Realization

/-!
# Performing the report

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds FourierGates Groups Grid Wire Wire.Register ValuedLattice
open Transport Protocol Nonstandard
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

section
variable [M : World] [Arith M] [RegisterKit M]
  {S : Scale} {d : S.Dist} {P : Protocol S}

structure Matches (H : InternalChoices S d) (w : P.GridChoice) : Prop where
  picks (i : S.Packet) : ☆(⬡(w.pick i) = H.pick i)
  stoves (i : S.Packet) : ☆(⬡(w.thermalData i) = H.thermalData i)

/-- Obtainable outputs for this report. -/
def prints (r : Report P) : Outputs d :=
  fun H β x => ∃ v : P.GridSite, Matches H v.d ∧ v.β = β ∧ reading P.t.width (r.z v) = x

lemma temp_pos (P : Protocol S) : 0 < st P.t.width :=
  SafeBill.st_pos (SafeBill.of_limited P.good.width_pos.le P.good.limited P.good.not_tiny)
    P.good.width_pos.ne'

/-- Pattern realizing drop. -/
def Realizes {A B : Wire} (p : Pattern A B) (f : DropSpec A B) :=
  ∀ {ρ : ★ ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
    {x : A.Register a} {X : b.Obj A}, b.Rep x X → b.Rep (p.eval x) (residue f X)

end

lemma narrow [M : World] [Arith M] [RegisterKit M] {S : Scale} {P : Protocol S}
    (g : S.Good) (r : Report P) : r.Z.Narrow S.ρ :=
  (r.two.small g.k.log.nonneg
    (r.one.small g.k.log.nonneg (r.small.prod (r.smallA.prod r.smallB)))).narrow

lemma radii :
    ∀ᵂ M, ∀ {S : Scale}, S.Good → ∀ (β : ★ ℝ), β ≤ S.b₁ →
      ∀ (C : ★ ℝ),
      cnorm 0 ≤ sExp (-(max C 1)*S.k) ∧
      sExp (-(max C 1)*S.k) ≤ S.radius β ∧
      sExp (-(max C 1)*S.k) ≤ sExp (-C*S.k) ∧
      ∀ θ, cnorm (atRotation S β θ) ≤ S.radius β := by
  eventually M =>
  intro S g β le
  have b : β ≤ 1 := le.trans (g.b₁.lt_of_st_lt Limited.one (by simpa using g.upper)).le
  have one : 1 ≤ S.k := (Limited.one.lt g.k).le
  generalize hk : S.k = k at one
  transfer [hk,b,one]
  intro C
  have h : k ^ β ≤ k := by simpa using Real.rpow_le_rpow_of_exponent_le one b
  rw [hk]
  have k0 := zero_le_one.trans one
  refine ⟨by simpa using Real.exp_nonneg _, Real.exp_le_exp.mpr ?_,
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left ..)) k0), ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (le_max_right C 1) k0]
  intro θ
  simpa [specDom] using swirl_mem (Real.rpow_nonneg k0 β) θ

lemma perform :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
      ∀ {d : S.Dist} {P : Protocol S} (r : Report P)
        {p : Pattern ((stereo r.n r.R).prod (r.A.prod r.B)) r.Y}
        {q : Pattern r.Y r.Z} {m : ★(LengthDiagram ⬡(r.n))},
        Realizes p r.one → Realizes q r.two → Staged p q m →
        ∀ {sl : ★ TestPlan} {c : S.SampleContract r.n d sl} {J τ tol t}, 0 < st tol →
          Budgets r.x J t τ c → ∀ H β x, prints (d := d) r H β x →
            ∃ C z, Limited C ∧ Limited z ∧ st z = x ∧
              ☆(Realizable m ⬡(P.t.width) J τ t c H β tol C z) := by
  eventually M =>
  intro _ S g d P r p q m hp hq hm sl c J τ tol t htol budgets H β x h
  obtain ⟨v,hv,rfl,rfl⟩ := h
  obtain ⟨song,aud⟩ := budgets.audible v

  -- recast to [0,T]
  obtain ⟨u,lo,width⟩ : ∃ u : Temp, u.lo = 0 ∧ P.t.width = u.width := by
    transfer
    rename_i t0
    exact ⟨⟨0,_,t0.width_nonneg⟩, rfl, by simp [Therm.width]⟩
  let b := v.bench.recast u width

  obtain ⟨f,disk,f_eq,C,hC,f_const⟩ := r.spec v
  obtain ⟨zero,le_spec,le_old,swirl⟩ := ‡radii g v.β v.d.window.2 C
  have disk' : b.DiskRep (S.radius v.β) f :=
    RegisterModel.diskRep_recast.mpr disk
  obtain ⟨y,wd,hy⟩ := disk'
  have center (z : ★ ℂ) (h : cnorm z ≤ sExp (-(max C 1)*S.k)) :
      b.Rep (y z) (r.y v) := f_const z (h.trans le_old) ▸ hy z (h.trans le_spec)
  have center0 := center _ zero

  -- Output
  have qrep : b.Rep (q.eval (y 0)) (r.z v) := hq center0
  obtain ⟨lim,out⟩ := temp_reading qrep (narrow g r)
  rw [← width] at out
  refine ⟨_,_, hC.max Limited.one, lim, out,
    ‡enter r.R p q hm v.pick v.thermalData song (hv.picks _) (hv.stoves _) aud.plays
      u y lo width.symm wd (fun z h => (hy z h).caps)
      (D_margin center0 htol)
      (fun z h => near_margin (center z h) center0 htol)
      rfl ?_⟩

  -- On the circle
  intro θ
  obtain ⟨w,eq,hn⟩ := aud.rep θ
  have nrep : b.Rep (note r.R song θ) (r.x ⟨v,w⟩) :=
    RegisterModel.rep_recast.mpr (by rw [lo,sub_zero]; exact hn)

  refine ⟨nrep.caps, shake_margin nrep htol, near_margin (hy _ (swirl θ)) ?_ htol⟩
  change w.s = atRotation S v.β θ at eq
  rw [← eq, f_eq]
  exact hp (nrep.pack ((b.rep_cold _).pack (b.rep_hot _)))

end OAI.AlgebraicGeometry.ZilberPink.Lengths
