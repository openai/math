module
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BLayers
public import Mathlib.Topology.Semicontinuity.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Mat Filter Topology
open scoped Classical

structure RowData extends Place, Layers where
  /-- One-index total volume. Only used at full row rank. -/
  raw {A B : Slot} (L : toLayers.Layer B) (i : ℕ) :
    Matrix (A i) (B i) ℂ → ℝ
  opp {A : Slot} (G : toLayers.Gen A) : ℕ → ℝ
  /-- Portal generators (Q and their tensor products, direct sums). -/
  Portal {A : Slot} (G : toLayers.Gen A) : Prop


namespace RowData

variable (e : RowData)

def total {A : Slot} (G : e.Gen A) (i : ℕ) : ℝ := e.raw (A:=A) G.lay i (G.row i)

def value {A : Slot} (a : Gauge) (G : e.Gen A) : e.Z := e.tally a (e.total G)

def coValue {A : Slot} (a : Gauge) (G : e.Gen A) : e.Z := e.tally a (e.opp G)

theorem surj_transpose {A B : Slot} {f : Op A B} (h : f.Inj) : f.tr.Surj := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.tr, by rw [← tr_mm, hr, tr_one]⟩

structure Valid : Prop where
  layers : e.Lawful
  /-- Any zero-cost wiring goes free between roots. -/
  root_link {A B} {f : Op A B} :
    e.Cost f 0 → e.Link (e.root A) (e.root B) f

  /-- Column monotonicity. -/
  mono {A a} (h : e.Fits a A) {G H : e.Gen A} :
    G.Below H → e.value a G ≤ e.value a H
  /-- Row determinant rule. -/
  change {A B} (u : BasisChange B A) (G : e.Gen A) :
    e.total (G.push u.surj) = e.total G + e.jac u.mat
  /-- Tagged direct sum adds modulo o(dimension). -/
  plus {A B a} (h : e.Fits a (A + B)) (G : e.Gen A) (H : e.Gen B) :
    e.value a (G.plus H) = e.value a G + e.value a H
  /-- Off-diagonal block only increases volume on the tagged sum. -/
  triangular {A B a} (h : e.Fits a (A + B)) (G : e.Gen A) (H : e.Gen B)
      (y : Op A H.col) (surj : (block G.row y 0 H.row).Surj) :
    e.value a (G.plus H) ≤ e.value a ⟨_, e.sum G.lay H.lay, _, surj⟩
  ten {A B} (G : e.Gen A) (H : e.Gen B) :
    e.total (G.ten H) = B.dim * e.total G + A.dim * e.total H
  empty (G : e.Gen 0) : e.total G = 0

  /-- Upper semicontinuity at full rank. -/
  usc {A B} (L : e.Layer B) (i) :
    UpperSemicontinuousOn (e.raw (A:=A) L i) {m | ∃ n : Matrix (B i) (A i) ℂ, m * n = 1}
  /-- Subharmonic maximum on disk, after subtracting harmonic. -/
  disk {A B} (L : e.Layer B) (i) (M : ℂ → Matrix (A i) (B i) ℂ) (g : ℂ → ℂ)
      (hm : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ a b, DifferentiableAt ℂ (fun t => M t a b) z)
      (hg : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ g z)
      (hr : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ n : Matrix (B i) (A i) ℂ, M z * n = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      e.raw (A:=A) L i (M 0) - (g 0).re ≤ e.raw (A:=A) L i (M z) - (g z).re

  portal_base (A) : e.Portal (e.base A)
  portal_plus {A B} {G : e.Gen A} {H : e.Gen B} :
    e.Portal G → e.Portal H → e.Portal (G.plus H)
  portal_ten {A B} {G : e.Gen A} {H : e.Gen B} :
    e.Portal G → e.Portal H → e.Portal (G.ten H)
  portal_zero {A a} (h : e.Fits a A) {G : e.Gen A} : e.Portal G → e.value a G = 0
  opp_ten {A B} (G : e.Gen A) (H : e.Gen B) :
    e.opp (G.ten H) = B.dim * e.opp G + A.dim * e.opp H
  complement {A B C a} (u : BasisChange A (B + C)) (hu : u.Unitary)
      (h : e.Fits a A) {G : e.Gen A} (hG : e.Portal G) :
    e.value a (G.push ((surj_snd (A:=B)).mm u.symm.surj)) =
    e.coValue a (G.push (surj_transpose (u.inj.mm (inj_inl (A:=B)))))

end RowData

/-- A cloud environment. -/
structure Env extends RowData where
  law : toRowData.Valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
