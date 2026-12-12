module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AnalyticExponents
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BasisChange
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Integral
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.DegreeAtInfinity
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Meridians

/-!
# Putting the analytic and algebraic split bases together
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

variable {s : P.Strip} {V V' : Coeff s.total.H n} {p : P.H.Pt}
  {u : P.A[X]} {B H : Matrix n n P.A[X]}

private def Changes (V V' : Coeff s.total.H n) (u : P.A[X]) (B H : Matrix n n P.A[X]) :=
  ∀ a, Code ((s.total.H.eval a).comp s.ringMap) u B H ((V.P a)⁻¹ * V'.P a)

private lemma Changes.over (ch : Changes V V' u B H) {a y} (o : Over s p y a) :
    ∀ᶠ z in high, Code (ev p.toRingHom (y z)) u B H ((V.P (a z))⁻¹ * V'.P (a z)) := by
  filter_upwards [o.eval] with z hz
  have e : (s.total.H.eval (a z)).comp s.ringMap = ev p.toRingHom (y z) :=
    RingHom.ext (fun x => (hz x).trans (ev_def ..).symm)
  rw [← e]
  exact ch _

private lemma Changes.frob (ch : Changes V V' u B H) {c R}
    {D : ℂ → ℂ → GL n ℂ} (h : Frobenius p V c R (fun z => (D c z).val)) :
    Frobenius p V' c R (twist p.toRingHom u D B c) := by
  intro a o ca
  obtain ⟨F,d,e⟩ := h a o ca
  refine ⟨F,d,?_⟩
  filter_upwards [ch.over o,e] with z k hz
  rw [twist,germ, ← k.val, Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    inv_smul_smul₀ k.unit.ne_zero,
    ← mul_assoc, ← hz, ← Units.val_mul,mul_inv_cancel_left]

variable {ω δ : n → ℤ}

private lemma shift_ord (m : u.Monic)
    (deg : ∀ i j, Deg (B i j) (u.natDegree + ω i - δ j))
    (U : ℂ → GL n ℂ)
    (e : ∀ᶠ z in high, (U z).val =
      (infinity p.toRingHom z u)⁻¹ • B.map (infinity p.toRingHom z)) :
    Ext (fun z => ((weight ω z)⁻¹ * U z * weight δ z).val) := by
  refine ext_shift.mpr (fun i j => ?_)
  refine ((OrderBound.inv_monic m p.toRingHom).mul (OrderBound.poly (deg i j) p.toRingHom)).mono
    (show _ ≤ ω i - δ j by omega) |>.congr (e.mono fun z hz => ?_)
  exact congrFun (congrFun hz.symm i) j

private lemma Changes.ord (ch : Changes V V' u B H) (m : u.Monic)
    (k : Split u u.natDegree ω δ B H) (h : Ordinary p V ω) :
    Ordinary p V' δ := by
  intro a o ca
  let U z := (V.P (a z))⁻¹ * V'.P (a z)
  have c := ch.over o
  have pos := shift_ord (p := p) m k.deg U (c.mono fun _ x =>
    (by rw [infinity,← x.val,inv_smul_smul₀ x.unit.ne_zero]))
  have neg := shift_ord (p := p) m k.inv (fun z => (U z)⁻¹) (c.mono fun _ x =>
    (by rw [infinity,← x.inv,inv_smul_smul₀ x.unit.ne_zero]))
  obtain ⟨v,w⟩ := h a o ca
  constructor
  · refine (v.mul pos).cong (.of_forall fun z => ?_)
    dsimp only [weight,U]
    rw [← Units.val_mul]
    simp only [mul_assoc,mul_inv_cancel_left]
  · refine (neg.mul w).cong (.of_forall fun z => ?_)
    dsimp only [weight,U]
    rw [← Units.val_mul]
    simp only [_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

lemma prepare {t : P.Strip} {S T : GL n P.A[X]}
    {R F : ℂ → Matrix n n ℂ} {D : ℂ → ℂ → GL n ℂ}
    (sound : V.Sound)
    (l : Line p.toRingHom s.poly) (dvd : t.poly ∣ s.poly) (mh : t.poly.Monic)
    (i : ∀ c, ev p.toRingHom c s.poly = 0 →
      Initial p V c (ev p.toRingHom c t.poly) (R c) (D c))
    (ord : Ordinary p V ω) (m : u.Monic) (w : IsUnit (t.ringMap u))
    (k : Split u u.natDegree ω δ B H)
    (ms : MatchGrades V.grade δ S T)
    (shift : ShiftGE V.grade V.grade 0 (B * (S⁻¹).val))
    (reg : ∀ c, ev p.toRingHom c s.poly = 0 →
      Reg (twist p.toRingHom u D B c) (F c))
    (sat : Sat p.toRingHom s.poly F) :
    Prepared s t V := by
  have d := total_shrinks dvd
  obtain ⟨G,h,c⟩ := split_gauge d w k shift
  let g := GeneralLinearGroup.map d.incl.ψ G
  let y := GeneralLinearGroup.map s.ringMap S
  have ch : Changes V ((V.basisChange g).basisChange y) u B H := by
    intro a
    let M := GeneralLinearGroup.map (n := n) (s.total.H.eval a)
    change Code _ _ _ _ ((V.P a)⁻¹ * (V.P a * M g * M y))
    rw [mul_assoc (V.P a),inv_mul_cancel_left, ← map_mul]
    exact c.map _
  exact ⟨d,G,δ,S,T,h,ms,⟨⟨(sound.basisChange _).basisChange _,p,l,mh,dvd,
    ch.ord m k ord,R,_,F,(fun c hc => (i c hc).toRangeSpec),
    (fun c hc => ch.frob (i c hc).frob), reg,sat⟩⟩⟩
