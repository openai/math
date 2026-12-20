module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.SpanExact
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ComplexCalc
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ComparisonStatement
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ModuleWindow

/-!
# Syntomic comparison

Proof of the comparison between the Selmer complex on A[pⁿ] and the
window complex of the display, on cohomology. This is used in place of
the syntomic comparison part of Kato–Trihan. See `Spec` for statement.

The comparison is mediated by the coefficient Q. On a probe (a lift
of a test ring, equipped with Frobenius and Euler derivation), there
is a short exact sequence
```
0 → N → Q → A → 0.
```
Here we use Q, N to denote precision-n data. N and M below are both
equal on underlying modules (free rank 2g over the probe ring mod pⁿ).
But also, Q participates in the long exact sequence
```
0 → A → Q → M ⊕ M → M → 0
```
where A → Q is pⁿ times a lift, and the middle maps use crystalline
point operators d and θ. Exactness is for the étale topology. In
`ProbeResolution`, we prove it for strict-local test rings, reducing
to n=1 and then using the logarithmic Cartier sequence (`CartierSpec`).

`Dossier` introduces a category of probe prescriptions defining
sheaves plus boundary conditions, equipped with a Selmer complex
functor to complexes (`.tot`). This preserves exactness, as tested
on strict-local probes and deep subgroups. For A, it computes the
geometric Selmer complex (`PointCoeff`). For N and M, the two-boundary
pushout gives the window (`ModuleWindow`).

Both sequences globalize to exact sequences of dossiers,
using the tail hypotheses (`Span` and `SpanExact`). The result now
follows by homological algebra (`ComplexCalc`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Sel

variable {p : ℕ} [Fact p.Prime]
  {A : AGp (Sp (G p))} {U : A.UVE} {m : Model p (rGW p) U}

namespace Span

variable [EtIntegralBC.{0}] [QCEt]
  {c : Crystal.Package m} {d : Condition A} {n j : ℕ}
  (W : Span c d n j)

open Index Modules

abbrev Top (_ : Span c d n j) := Slot p m.Idx n j
abbrev Bot (_ : Span c d n j) := Slot p m.Idx n (j/2)

abbrev e0 : W.T.tot.H 1 ≃+ W.Top := window m n j
abbrev e2 : W.B.tot.H 1 ≃+ W.Bot := window m n (j/2)
def e1 : W.TB.tot.H 1 ≃+ W.Top × W.Bot :=
  (Dossier.Hprod W.T W.B 1).trans (W.e0.prodCongr W.e2)

section
omit [QCEt]
variable {F G : Dossier p} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  (e : F.tot.H 1 ≃+ X) (e' : G.tot.H 1 ≃+ Y)

def transH (f : F.tot ⟶ₖ G.tot) : X →+ Y :=
  e'.toAddMonoidHom.comp ((f.H 1).comp e.symm.toAddMonoidHom)

lemma transH_e (f : F.tot ⟶ₖ G.tot) (x) : transH e e' f (e x) = e' (f.H 1 x) := by
  change e' (f.H 1 (e.symm (e x))) = _
  rw [e.symm_apply_apply]

lemma transHΦ (f : F.Hom G) (x) :
    transH e e' f.tot (transH e e F.Φ x) =
      transH e' e' G.Φ (transH e e' f.tot x) := by
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [transH_e, transH_e, transH_e, transH_e, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← f.natural_Φ, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

lemma naturalΦ (f : F.Hom G) (x) :
    f.tot.H 1 (F.Φ.H 1 x) = G.Φ.H 1 (f.tot.H 1 x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← f.natural_Φ,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply]

end

abbrev sq : Square W.Top W.Bot where
  top := transH W.e0 W.e0 W.top.tot
  bot := transH W.e2 W.e2 W.bot.tot
  left := transH W.e0 W.e2 W.left.tot
  right := transH W.e0 W.e2 W.right.tot
  comm x := by
    obtain ⟨x,rfl⟩ := W.e0.surjective x
    rw [transH_e, transH_e, transH_e, transH_e, Dossier.Hom.H_apply_comp,
      Dossier.Hom.H_apply_comp, W.comm]

abbrev phi : W.sq.Hom W.sq where
  top := transH W.e0 W.e0 W.T.Φ
  bot := transH W.e2 W.e2 W.B.Φ
  comm_top := transHΦ _ _ W.top
  comm_bot := transHΦ _ _ W.bot
  comm_left := transHΦ _ _ W.left
  comm_right := transHΦ _ _ W.right

lemma phi0 (x) : W.phi.top (W.e0 x) = W.e0 (W.T.Φ.H 1 x) := transH_e ..
lemma phi2 (x) : W.phi.bot (W.e2 x) = W.e2 (W.B.Φ.H 1 x) := transH_e ..

lemma phi_top (x i) : W.phi.top x i = φWn p n (x i) := by
  obtain ⟨x,rfl⟩ := W.e0.surjective x
  rw [phi0]
  exact window_Φ ..

lemma phi_bot (x i) : W.phi.bot x i = φWn p n (x i) := by
  obtain ⟨x,rfl⟩ := W.e2.surjective x
  rw [phi2]
  exact window_Φ ..

open Dossier.Hom

lemma e1_apply (x) : W.e1 x =
    (W.e0 ((fst W.T W.B).tot.H 1 x), W.e2 ((snd W.T W.B).tot.H 1 x)) := rfl

lemma phi1 (x) :
    W.phi.cx.f 1 (W.e1 x) = W.e1 (W.TB.Φ.H 1 x) := by
  rw [e1_apply, e1_apply, naturalΦ, naturalΦ]
  exact Prod.ext (W.phi0 _) (W.phi2 _)

lemma d0 (x) :
    W.sq.d₀ (W.e0 x) = W.e1 (W.into.tot.H 1 ((W.pair.tot.comp W.ins.tot).H 1 x)) := by
  rw [Square.d₀_apply, e1_apply, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  dsimp only [sq]
  rw [transH_e, transH_e, H_apply_comp W.pair W.into,
    H_apply_comp _ (fst W.T W.B), H_apply_comp _ (snd W.T W.B), W.fst_into_pair, W.snd_into_pair,
    H_apply_comp, H_apply_comp]

lemma d1 (x) :
    W.sq.d₁ (W.e1 x) = W.e2 (W.diff.tot.H 1 x) := by
  rw [e1_apply, Square.d₁_apply]
  dsimp only [sq]
  rw [transH_e, transH_e, H_apply_comp, H_apply_comp, ← map_sub]
  rw [diff, sub_tot, Cx.Hom.sub_H, AddMonoidHom.sub_apply]

abbrev P (c : Crystal.Package m) := c.P (.id _) (σGW p)
abbrev V (c : Crystal.Package m) := c.V (.id _) (σGW p)
abbrev diag (m : Model p (rGW p) U) : m.Idx → ℕ := Sum.elim (fun _ => p) (fun _ => 1)

open scoped Matrix
open ModPower

lemma rule_top {b : ℕ} (hs : ∀ i k, (P c i k).Support b) (hj : b*n ≤ j) :
    Slot.Rule p (fun i k => (P c i k).coeff) (diag m) W.sq.top := by
  apply rule W.top (P c) (diag m) _ hs hj W.sq.top (transH_e W.e0 W.e0 W.top.tot)
  intro v a i
  have h : (D p *ᵥ a) i = diag m i • a i := by
    cases i <;> simp [diag, nsmul_eq_mul]
  change (c.square (localProbe p v) n).top (vmk p n a) i = _
  rw [c.square_top_vmk, vmk_apply, Pi.sub_apply, h, ← c.P_map (baseToLocal p v)]
  rfl

lemma rule_bot {b : ℕ} (hs : ∀ i k, (V c i k).Support b) (hj : b*n ≤ j/2) :
    Slot.Rule p (fun i k => (V c i k).coeff) (fun _ => 1) W.sq.bot := by
  apply rule W.bot (V c) (fun _ => 1) _ hs hj W.sq.bot (transH_e W.e2 W.e2 W.bot.tot)
  intro v a i
  change c.botBar (localProbe p v) n (vmk p n a) i = _
  rw [c.botBar_vmk, vmk_apply, Pi.sub_apply, one_smul, ← c.V_map (baseToLocal p v)]
  rfl

open Chase

def shape (h : 2 ≤ j) :
    Shape (W.pair.tot.comp W.ins.tot) W.into.tot W.diff.tot W.T.Φ W.Z.Φ W.TB.Φ W.B.Φ W.phi.cx where
  ses := W.ses_diff.tot
  ha := by rw [← comp_tot, Dossier.Hom.natural_Φ]
  hb := W.into.natural_Φ.symm
  hc := W.diff.natural_Φ.symm
  ssT := concentrated m n j (by omega)
  ssM i hi := by
    have := concentrated m n j (by omega) i hi
    have := concentrated m n (j/2) (by omega) i hi
    exact (Dossier.Hprod _ _ _).injective.subsingleton
  ssB := concentrated m n (j/2) (by omega)
  ssC := W.sq.ss
  e0 := W.e0
  e1 := W.e1
  e2 := W.e2
  phi0 := W.phi0
  phi1 := W.phi1
  phi2 := W.phi2
  d0 := W.d0
  d1 := W.d1

open Cx

omit [QCEt] [EtIntegralBC] in
private lemma match_mf {X : Cx} {Y : Cx} {φ : X ⟶ₖ X} {ψ : Y ⟶ₖ Y}
    {u : X ⟶ₖ Y} (q : u.Qiso) (e : u.comp φ = ψ.comp u)
    (N : ℕ) (i : ℤ) :
    Match ((φ.mf N).H i) ((ψ.mf N).H i) :=
  Match.ofQiso (u := u.mf N) (by unfold Cx.Hom.mf; exact fiber.qiso_map _ q q)
    (congrArg (·.mf N) e) i

omit [QCEt] [EtIntegralBC] in
private lemma sq_mf {X : Cx} (φ : X ⟶ₖ X) (N : ℕ) :
    (N • Cx.Hom.id X).comp φ = φ.comp (N • Cx.Hom.id X) := by ext; simp

variable [Cartier] [Crystal.AS] [AGp.RestrictedV]
  {A' : AGp (Sp (G p))} {P' : A.Bi A'} (dual : AGp.DualPair A A' P')

include dual

lemma matched (h : 2 ≤ j) (i : ℤ) :
    Match ((d.frame.Φ.mf (p^n)).H i) (W.phi.cx.H (i-1)) := by
  have e : W.point.tot.comp W.lift.tot = p^n • Cx.Hom.id _ := by
    rw [← comp_tot, W.point_lift, nsmul_tot, id_tot]
  exact (match_mf (Points.cmp_qiso d) (Points.cmp_Φ d).symm (p^n) i).symm.trans
    ((exchange (W.ses_pair dual).tot W.ses_point.tot e
      W.lift.natural_Φ.symm W.pair.natural_Φ.symm W.ins.natural_Φ.symm W.point.natural_Φ.symm
      (sq_mf _ _) (W.shape h).ha i).trans ((W.shape h).total i))

include W in
lemma conclusion {a b : ℕ}
    (ha : ∀ i k, (P c i k).Support a) (hb : ∀ i k, (V c i k).Support b)
    (h : 2 ≤ j) (ja : a*n ≤ j) (jb : b*n ≤ j/2) :
    WinCmp p (fun i k => (P c i k).coeff) (fun i k => (V c i k).coeff) (diag m) n j
      (d.frame.geo.mf (p^n)) (d.frame.Φ.mf (p^n)) :=
  ⟨W.sq, W.rule_top ha ja, W.rule_bot hb jb, W.phi, W.phi_top, W.phi_bot,
    W.matched dual h⟩

end Span

instance [Cartier] [Crystal.AS] [AGp.RestrictedV] [EtIntegralBC.{0}] [QCEt] :
    Comparison where
  compare dual _ _ c := by
    obtain ⟨a,ha⟩ := GW.exists_support_matrix (Span.P c)
    obtain ⟨b,hb⟩ := GW.exists_support_matrix (Span.V c)
    refine ⟨a + 2*b + 2, fun n hn j hj d tail => ?_⟩
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at hj
    exact Span.conclusion ⟨fun v => (tail v).some⟩ dual ha hb
      (by omega) (by omega) (by omega)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
