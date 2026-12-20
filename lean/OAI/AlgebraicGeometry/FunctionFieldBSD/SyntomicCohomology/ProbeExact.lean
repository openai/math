module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ProbeMod
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.CartierSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.RestrictedSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Vtil
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Lang

/-!
# Local syntomic exactness modulo p

For a probe with Euler parameter, we prove exactness modulo p, in the form

    0 → Q/p → M⊕M → M → 0.

Middle and right exactness assume the residue ring is strictly henselian.
Also Q is p-torsion free.

Idea at a cycle (d,θ) in the middle. By surjectivity of the pc map we
can subtract an element from Q to assume that d lies in the Verschiebung
columns: d=H(x). Then θ=H(y) with y killed by the Cartier-minus-dV map.
Using Cartier exactness, integrate y to get rid of θ; finally x is a
p-th power and can be eliminated too.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Syn Function
open scoped Matrix

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
  {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
  (c : Package m) (X : Probe p π)


namespace Package
variable [Fact p.Prime]

lemma ψ_surjective [StrictHenselian X.S] : Surjective (c.ψ X) :=
  lang X.kill (c.F X)

lemma red₁_p (q) : c.red₁ X (p • q) =
    til X (A.mapPt _ rfl (c.point _ _ X.comm q)) := by
  rw [map_nsmul]
  exact (U.vtil_fr p X.kill rfl _).symm

variable [Cartier] [AS]
variable {t : X.S} (h : PB p t)
  (comm : ∀ a, X.ρ (X.δ a) = h.δ (X.ρ a))

include h in
lemma Q_regular : Injective (fun q : c.Q X.s => p • q) := by
  apply (injective_iff_map_eq_zero (nsmulAddMonoidHom p : c.Q X.s →+ _)).mpr
  intro q hq
  change p • q = 0 at hq
  have eq : c.point _ _ X.comm q = 0 := by
    apply Cartier.injective h rfl
    apply AS.vtil_injective U p X.kill rfl
    change til X _ = til X _
    rw [← red₁_p, hq, map_zero, map_zero, map_zero]
  obtain ⟨x,rfl⟩ := ((c.redLaw X).exact q).mp eq
  have hx : x = 0 := by
    apply X.injective_p
    apply (c.locLaw X).ins_injective
    simp only [map_nsmul, hq, map_zero, smul_zero]
  rw [hx, map_zero]

include h in
omit [Cartier] [AS] in
private lemma div_aux (q) (hd : c.d₁ X q = 0) (hred : c.red₁ X q = 0) :
    ∃ z, p • z = q := by
  have eq : c.point _ _ X.comm q = 0 :=
    (congrArg (U.p.pt _) hred).trans (map_zero _)
  obtain ⟨v,rfl⟩ := ((c.redLaw X).exact q).mp eq
  have hr : X.ν v ∘ Sum.inr = 0 := by
    apply U.inj (Sp.pt X.r)
    exact ((c.redLaw X).red_ins v).symm.trans (hred.trans (map_zero _).symm)
  rw [d₁_ins c X v hr, neg_eq_zero] at hd
  have hx := (c.B_bijective X).injective (hd.trans (map_zero _).symm)
  have hv : X.ν v = 0 := funext fun i =>
    h.fro_injective ((congrFun hx i).trans (map_zero _).symm)
  obtain ⟨y,rfl⟩ := (X.exact_ν v).mp hv
  exact ⟨_, (map_nsmul ..).symm⟩

include comm in
lemma exact_left (q) (hd : c.d₁ X q = 0) (hθ : c.θ₁ X q = 0) :
    ∃ z, p • z = q := by
  have pc : U.pc p X.kill X.r (c.red₁ X q) = 0 :=
    neg_eq_zero.mp (c.d₁_right X q 0 (hd.trans (map_zero _).symm)).symm
  obtain ⟨a,ha⟩ := (AS.exact_pc U p X.kill rfl _).mp pc
  rw [θ₁_til c X h comm q a ha.symm] at hθ
  obtain ⟨b,rfl⟩ := (Cartier.exact_dlog h c.aBasis rfl a).mp
    (c.H_injective X (hθ.trans (map_zero _).symm))
  obtain ⟨v,rfl⟩ := (c.redLaw X).point_surjective b
  have er : c.red₁ X (q - p • v) = 0 := by
    rw [map_sub, sub_eq_zero, red₁_p]
    exact ha.symm
  have ed : c.d₁ X (q - p • v) = 0 := by
    rw [map_sub, hd, map_nsmul, ← Nat.cast_smul_eq_nsmul X.S, X.kill, zero_smul, sub_zero]
  obtain ⟨z,hz⟩ := c.div_aux X h _ ed er
  exact ⟨z + v, by rw [smul_add, hz, sub_add_cancel]⟩

omit [Cartier] [AS] in
private lemma diff_H (y : m.Idx → X.S) (q)
    (eq : U.pc p X.kill X.r (c.red₁ X q) = - (y ∘ Sum.inr)) :
    ∃ x, c.H X x = c.B X y - c.d₁ X q := by
  obtain ⟨v,hv⟩ := (c.B_bijective X).surjective (c.d₁ X q)
  have hr := c.d₁_right X q v hv.symm
  rw [eq, neg_neg] at hr
  refine ⟨(y - v) ∘ Sum.inl, ?_⟩
  rw [H_apply, ← hv, ← map_sub]
  congr 1
  ext i
  cases i with
  | inl => rfl
  | inr i => exact (sub_eq_zero.mpr (congrFun hr.symm i)).symm

omit [Cartier] [AS] in
include comm in
private lemma cycle_C (x) (b) (hb : c.nab X h (c.H X x) = c.ψ X b) :
    ∃ y, c.H X y = b ∧ h.C c.aBasis (J X) y = 0 := by
  rw [nab_H c X h comm, ψ_apply, F_apply,
      eq_sub_iff_add_eq, ← map_add] at hb
  obtain ⟨y,rfl⟩ : ∃ y, c.H X y = b := ⟨_,hb⟩
  refine ⟨y,rfl,?_⟩
  obtain ⟨w,rfl⟩ := (c.aBasis.coord X.r').surjective y
  have eq := c.H_injective X hb
  rw [PB.C_coord, sub_eq_zero, ← fst_H]
  conv_lhs => rw [← eq]
  ext i
  simp [Probe.f]

variable [StrictHenselian X.S] [AGp.RestrictedV]
  {A' : AGp (Sp k)} {P : AGp.Bi A A'} (dual : AGp.DualPair A A' P)

include comm dual

omit [AS] in
private lemma cycle_H (x) (b) (hb : c.nab X h (c.H X x) = c.ψ X b) :
    ∃ q, c.d₁ X q = c.H X x ∧ c.θ₁ X q = b := by
  have := U.abVar.smooth
  have := m.domain
  have := m.principal
  obtain ⟨y,hy,cy⟩ := c.cycle_C X h comm x b hb
  obtain ⟨a,rfl⟩ := (Cartier.exact_C h c.aBasis rfl (J X)
    (AGp.RestrictedV.rpower_fro dual p m.kill X.kill rfl) y).mp cy
  obtain ⟨q,hq⟩ : ∃ q, c.red₁ X q = til X a := (c.redLaw X).red_surjective _
  have θ := (c.θ₁_til X h comm q a hq).trans hy
  obtain ⟨z,hz⟩ : ∃ z, c.H X z = c.H X x - c.d₁ X q := by
    rw [H_apply]
    apply diff_H
    rw [hq, til, U.pc_vtil, eq_comm, neg_eq_zero]
    rfl
  have fixed : h.δ ∘ z = 0 := by
    apply H_injective c X
    rw [← nab_H c X h comm, hz, map_sub, hb, nab_d₁ c X h comm, θ, sub_self, map_zero]
  obtain ⟨v,hd,hθ⟩ := c.H_image X h comm z (congrFun fixed)
  exact ⟨v + q, by rw [map_add, hd, hz, sub_add_cancel],
    by rw [map_add, hθ, θ, zero_add]⟩

lemma exact_cycle (a b) (e : c.nab X h a = c.ψ X b) :
    ∃ q, c.d₁ X q = a ∧ c.θ₁ X q = b := by
  obtain ⟨y,rfl⟩ := (c.B_bijective X).surjective a
  obtain ⟨q,hq⟩ := ((AS.pc_surjective U p X.kill X.r).comp
    (c.redLaw X).red_surjective) (- (y ∘ Sum.inr))
  obtain ⟨x,hx⟩ := c.diff_H X y q hq
  obtain ⟨v,hd,hθ⟩ := c.cycle_H X h comm dual x (b - c.θ₁ X q)
    (by rw [hx, map_sub, e, nab_d₁ c X h comm, map_sub])
  exact ⟨v + q, by rw [map_add, hd, hx, sub_add_cancel],
    by rw [map_add, hθ, sub_add_cancel]⟩

end Package
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
