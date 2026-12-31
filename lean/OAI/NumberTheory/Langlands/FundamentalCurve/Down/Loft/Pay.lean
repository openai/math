module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Base
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Read
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyAPI

/-! Euler pays. On every file we have the Studio rectangular energy
inequality for its list of charged parcels; on single probes the
charge is exactly the square bonus of polarization. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft

open Spindle Var Entangle
open scoped Ac Matrix.Norms.Elementwise

noncomputable section

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem pay_euler {K : Set V} {s : State V}
    (hs : Legal K s) (he : s.e = 0)
    {X Y} {t : ℝ} (hx : X ∈ K) (hy : t • Y ∈ K) :
    s.w X + 2 * t * s.h X Y ≤ s.w (X + t • Y) := by
  have h := hs.euler hx hy
  rw [State.r, State.b, he, zero_add, Form.sub_app, State.r,
    Form.add1, Form.add2, Form.add2, Form.sym s.g (t • Y) X, Form.smul2 s.h] at h
  linarith [hs.g_pos (t • Y)]

end

variable {C : Ac.{0}} {M : ModeAlg} {w : Tree} {X : C}
variable [Abel C] [Tensor C] [Measured C] [LengthComplete C]
  {s : Studio M X} (hs : s.Valid)
variable {G : Ac.{0}} [Abel G] [Measured G] {Z : G} {g : AF G C}
  {i : Lens g Z (w.eval X)}
  {S : Atelier G (Ticket M w)} {x : S.M Z}
variable (hi : S.Illustration x s i)
  (p : Phase M w) (c : Col) {n : ℕ} (F : FlagChain (Sb (c.eval Z)) n)

def lifted (_hi : S.Illustration x s i)
    (F : FlagChain (Sb (c.eval Z)) n) : FlagChain (Studio.cut X w c) n where
  cut := (i.col c).cut ∘ F.cut
  mono := (i.col c).cut_mono.comp F.mono
  cut_zero := by simp [Lens.cut_bot]
  cut_last := by simp [Lens.cut_top]

local notation "P" => s.d w c p
local notation "d" => S.fees (S.col c x)
local notation "file" => List.ofFn (fun k => parcel d (F.lo k) (F.hi k))
local notation "H" => lifted c hi F
local notation "π" => Lens.cut (i.col c)

include hs hi

theorem read_cost (t : Ticket M w) (A)
    (on : ∀ U, (P).deg (π U) A = d t U) :
    (P).gW H A = costs file t := by
  rw [Chart.gW, FlagChain.chainFuel, costs, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact cell (P).reg π
    (fun _ _ => (i.col c).cut_le hi.shell.toTightAF.faithful)
    (hi.shell.toTightAF.cut_rk _) (range hs hi p c) on
    (F.lo k) (F.hi k) _

omit hs in
theorem read_degree xs U : (P).deg (π U) (bundle xs) = d ⟨p,xs⟩ U :=
  (hi.charge ⟨p,xs⟩ c U).symm

variable [EnergyTheory.{0}]

theorem good (qs) (rich : Rich qs)
    (finite : costs file ⟨p,qs⟩ ≠ ⊤) : (P).Good H := by
  obtain ⟨A,hA,e⟩ := bundle_pad rich
  refine EnergyTheory.good (hs.ax w c p) (fun _ => regular hs hi ..) hA ?_
  refine (read_cost hs hi p c F ⟨p,qs⟩ A ?_).trans_ne finite
  intro U
  rw [← read_degree hi p c qs]
  exact hs.only _ _ _ (reg_cut hi.shell ..) _ _ e

local notation "St" => Chart.state P (Studio.β M) 0 H

theorem spend (qs) (rich : Rich qs) (xs ys)
    (r : Parcel (Ticket M w) → ℝ)
    (rebate : Legal (tests _) St →
      ((file).map r).sum ≤ (St).h (bundle xs) (bundle ys)) :
    Funded file ⟨p,qs⟩ ⟨p,xs⟩ (Ticket.blend p xs ys) r := by
  intro fin
  have g := good hs hi p c F qs rich fin
  have l := EnergyTheory.legal (hs.ax w c p) g
  have e := read_cost hs hi p c F ⟨p,xs⟩ _ (read_degree hi p c xs)
  rw [← e]
  refine ⟨g.finite _ (bundle_mem xs), fun t ht => ?_⟩
  have hY := (tests_cone _).smul ht.1.le (bundle_mem ys)
  have hZ := (tests_cone _).add (bundle_mem xs) hY
  have on (U) : (P).deg (π U) (bundle xs + t • bundle ys) =
      d (Ticket.blend p xs ys t) U := by
    rw [map_add, map_smul, read_degree hi p c, read_degree hi p c]
    exact (Currency.Legal.blend (hi.currency _ U) p xs ys ht.1.le).symm
  rw [← read_cost hs hi p c F _ _ on]
  refine ⟨g.finite _ hZ, ?_⟩
  have hw (A) (hA : A ∈ tests _) : (St).w A = ((P).gW H A).toReal :=
    ite_eq_left hA
  rw [← hw _ (bundle_mem xs), ← hw _ hZ]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rebate l)
    (by linarith [ht.1]))).trans (pay_euler l rfl (bundle_mem xs) hY)

local notation "rwd" u:max v:max =>
  bonus M.a⁻¹ (Ticket.hit p u) (Ticket.hit p v) (Ticket.hit p (u+v))

omit hs [EnergyTheory.{0}] in
theorem rebate_eq (u v) :
    ((file).map (rwd u v)).sum = (St).h (bundle [u]) (bundle [v]) := by
  have triv (z : w.channel → ℝ) : bundle [z] = probe 0 z := by simp [bundle]
  change _ = cross (Studio.β M) ((P).g H) _ _
  rw [List.map_ofFn, List.sum_ofFn, triv, triv, cross_probe, ite_eq_left rfl,
    Chart.g_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e z : (P).θ H k (probe 0 z) =
      ((H).mass k)⁻¹ * (parcel d (F.lo k) (F.hi k)).due (Ticket.hit p z) := by
    rw [Chart.θ, LinearMap.smul_apply, LinearMap.sub_apply, ← triv, smul_eq_mul]
    change _ * ((P).deg (π (F.hi k)) _ - (P).deg (π (F.lo k)) _) = _
    rw [read_degree hi p c, read_degree hi p c]
    rfl

  have em : (H).mass k = (parcel d (F.lo k) (F.hi k)).size := by
    change rk (π (F.hi k)) - rk (π (F.lo k)) = _
    rw [hi.shell.toTightAF.cut_rk, hi.shell.toTightAF.cut_rk]
    rfl
  rw [Function.comp_apply, bonus, mix_polar, map_smul, smul_eq_mul, map_sub, map_sub,
    e, e, e, em, show Studio.β M 0 = M.a⁻¹ from rfl]
  ring

omit [EnergyTheory.{0}] in
theorem total t : d t ⊤ = 0 := by
  rw [Atelier.fees, hi.charge, Ticket.degree, Lens.cut_top, hs.top]
  rfl

theorem pay (qs) (rich : Rich qs) (xs ys) :
    S.Pays (S.col c x) ⟨p,qs⟩ ⟨p,xs⟩ (Ticket.blend p xs ys) 0 := by
  intro U V ps h
  refine funded _ _ _ _ (fun t => S.d_bot ..) (total hs hi c) (hi.nonpos · c)
    (fun _ _ => rfl) ?_ h
  intro n F
  refine spend hs hi p c F _ rich _ _ _ (fun l => ?_)
  simpa [List.sum_ofFn] using l.h_pos (bundle_mem xs) (bundle_mem ys)

theorem rebate (qs) (rich : Rich qs) (u v) :
    S.Pays (S.col c x) ⟨p,qs⟩ (.hit p u) (Ticket.blend p [u] [v]) (rwd u v) := by
  intro U V ps h
  refine funded _ _ _ _ (fun t => S.d_bot ..) (total hs hi c) (hi.nonpos · c)
    (fun _ hz => by simp [bonus,hz]) ?_ h
  intro n F
  exact spend hs hi p c F _ rich [u] [v] (rwd u v)
    (fun _ => (rebate_eq hi p c F u v).le)
