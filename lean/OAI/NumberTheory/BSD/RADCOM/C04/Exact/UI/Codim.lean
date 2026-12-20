module

public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Period

/-!
# Passing local codimensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable [Small.{1} ι] [UPTheory]

namespace Ultra.TLink

variable {L : Ultra U W V} [L.FractionLaws] [L.CutLaws] {x : L.TLink}

theorem Cut.codim {X Y} (h : x.Cut X Y) :
    Tendsto (fun i => (W i).charge.codim (x.src i) (X i)) U
      (𝓝 (V.charge.codim x.tgt Y)) :=
  x.d.sub h.charge

theorem Cut.of_ge {X X' : ∀ i, (W i).C.Cut} {Y} (h : x.Cut X Y)
    (le : ∀ᶠ i in U, X i ≤ X' i)
    (host : ∀ᶠ i in U, X' i ≤ (x.src i).full)
    (dim : Tendsto (fun i => (W i).charge.codim (x.src i) (X' i)) U
      (𝓝 (V.charge.codim x.tgt Y))) :
    x.Cut X' Y := by
  have k := x.cut_self host
  have e := tendsto_nhds_unique k.codim dim
  unfold Charge.codim at e
  rwa [V.eq_of_charge_le (h.mono k le) k.le
    ((x.tor_tgt.cut h.le).trans (x.tor_tgt.cut k.le).symm)
    (sub_right_injective e).le]

theorem Cut.inf' {κ : Type*} {X : κ → ∀ i, (W i).C.Cut} {Y : κ → V.C.Cut}
    (h : ∀ j, x.Cut (X j) (Y j)) {s : Finset κ} (hs : s.Nonempty) :
    x.Cut (fun i => s.inf' hs (fun j => X j i)) (s.inf' hs Y) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using h j
  | cons j _ _ hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (h j).inf ih

end Ultra.TLink

namespace TestRF

variable [∀ i, (W i).Here] [V.Here] {L : Limit U W V}
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

theorem codim_period (h : TestRF U P X R c)
    {p : Nat.Primes} (hp : p ∈ P)
    {κ : Type} [Fintype κ] [Nonempty κ] {t} {A : κ → Box}
    (part : Box.Period p t A) {w : ℝ} (hw : t * logPrime p ≤ w)
    (l : L.Lines (fun i => (W i).place p) (V.place p))
    {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)
    {K : κ → V.C.Cut}
    (cut : ∀ j, (l.red zero_le_one (a.pt w)).Cut
      (fun i => (((W i).place p).redArr 1 ((X i).eval (A j) w)).ker) (K j)) :
    V.charge.codim ((V.place p).red 1 (T.obj w))
      (Finset.univ.inf' Finset.univ_nonempty K) =
      c * R.ρ * (t * logPrime p) :=
  tendsto_nhds_unique (Ultra.TLink.Cut.inf' cut Finset.univ_nonempty).codim
    (h.red_joint_codim hp part hw)

end TestRF
end OAI.NumberTheory.BSD.RADCOM.Coh
