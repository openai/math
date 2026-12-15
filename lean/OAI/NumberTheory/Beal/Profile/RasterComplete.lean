module
public import OAI.NumberTheory.Beal.Profile.RasterDensity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

/-- Completion of the correspondence. -/
structure Completion (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  step (ε : ℝ) (hε : 0 < ε) :
    ∃ g R, Cert a g R ∧ cost ν f g ≤ ε ∧ cost ν g f ≤ ε ∧ R.Close P (C ε)

variable [Bose]

namespace Completion

omit [Bose] in
lemma of_cert (hf : Cert a f P) : Completion a f P := by
  refine ⟨hf.radial, fun ε hε => ⟨_, _, hf, ?_⟩⟩
  simp [Probe.Close, hε.le]

lemma ex (hf : Radial a f) : ∃ P : L.Screen I S, Completion a f P := by
  obtain ⟨δ, hδ, hδt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (n : ℕ) : ∃ g, ∃ R : L.Screen I S,
      Cert a g R ∧ cost ν f g ≤ δ n ∧ cost ν g f ≤ δ n := by
    obtain ⟨g, ⟨R, c⟩, h⟩ := cert_dense (L := L) (I := I) (S := S) hf (hδt.1 n)
    exact ⟨_, _, c, h⟩
  choose g R hc hfε hgε using hex

  have hcauchy (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, (R m).defect (R n) ≤ C ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hδt.2.eventually (ge_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [(hc m).defect (hc n), Asymptotic.const_le]
    exact (cost_triangle ν (hc m).radial hf (hc n).radial).trans
      (add_halves ε ▸ add_le_add ((hgε m).trans (hN m hm)) ((hfε n).trans (hN n hn)))
  obtain ⟨P, hp⟩ := Probe.exists_limit ⟨_, tendsto_prec⟩ R hcauchy
  refine ⟨P, hf, fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((hδt.2.eventually (ge_mem_nhds hε)).and (hp ε hε)).exists
  exact ⟨_, _, hc n, (hfε n).trans hn, (hgε n).trans hn, hn'⟩

lemma defect (hf : Completion a f P) (hg : Completion a g R) :
    P.defect R = C (cost ν f g) := by
  apply Asymptotic.eq_of_forall_abs_sub_le_const
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have he : d + d + d + d = ε := by dsimp [d]; ring
  obtain ⟨f', P', cf, ff, ff', pf, pf'⟩ := hf.step d hd
  obtain ⟨g', R', cg, gg, gg', pg, pg'⟩ := hg.step d hd
  have pc {p r p' r' : L.Screen I S} (h₁ : p.defect p' ≤ C d) (h₂ : r'.defect r ≤ C d) :
      p.defect r ≤ C d + (p'.defect r' + C d) :=
    (Probe.defect_triangle _ _ _).trans (add_le_add h₁
      ((Probe.defect_triangle _ _ _).trans (add_le_add le_rfl h₂)))
  have cc {x y x' y' : ℝ → ℝ} (hx : Radial a x) (hy : Radial a y)
      (hx' : Radial a x') (hy' : Radial a y')
      (h₁ : cost ν x x' ≤ d) (h₂ : cost ν y' y ≤ d) :
      C (cost ν x y) ≤ C d + (C (cost ν x' y') + C d) := by
    rw [← map_add, ← map_add, Asymptotic.const_le]
    exact (cost_triangle ν hx hx' hy).trans (add_le_add h₁
      ((cost_triangle ν hx' hy' hy).trans (add_le_add le_rfl h₂)))
  rw [← he, map_add, map_add, map_add, abs_le]
  have hm := cf.defect cg
  constructor
  · rw [neg_le, neg_sub, sub_le_iff_le_add]
    apply (cc hf.radial hg.radial cf.radial cg.radial ff gg').trans
    rw [← hm]
    exact (add_le_add le_rfl (add_le_add (pc pf pg') le_rfl)).trans_eq (by abel)
  · rw [sub_le_iff_le_add]
    apply (pc pf' pg).trans
    rw [hm]
    exact (add_le_add le_rfl (add_le_add
      (cc cf.radial cg.radial hf.radial hg.radial ff' gg) le_rfl)).trans_eq (by abel)

lemma uniq (hf : Completion a f P) (hg : Completion a f R) : P = R :=
  le_antisymm (by simpa using hf.defect hg) (by simpa using hg.defect hf)

lemma res (hf : Completion a f P) (h : J ≤ I) : Completion a f (P.res J) := by
  refine ⟨hf.radial, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.res h,
    (cost_mono_measure _ hf.radial cg.radial (μShape_mono h)).trans h₁,
    (cost_mono_measure _ cg.radial hf.radial (μShape_mono h)).trans h₂,
    (Probe.defect_res_le _ _ h).trans h₃,
    (Probe.defect_res_le _ _ h).trans h₄⟩

lemma pull (hf : Completion a f P) (hh : a ≤ h) (hc : Score L c k) :
    Completion h (bend h k f) (P.pull (up h) (sc L S c)) := by
  refine ⟨radial_bend hf.radial hh hc.nonneg, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.pull hh hc,
    (cost_bend_le _ hf.radial cg.radial hh hc.nonneg).trans h₁,
    (cost_bend_le _ cg.radial hf.radial hh hc.nonneg).trans h₂,
    (Probe.defect_pull_le ..).trans h₃,
    (Probe.defect_pull_le ..).trans h₄⟩

lemma shift (hf : Completion a f P) (t : ℝ) :
    Completion (a + t) (fun r => f r + t) (P.shift (up t)) := by
  refine ⟨hf.radial.shift _, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃⟩ := hf.step ε hε
  refine ⟨_, _, cg.shift t, ?_, ?_, ?_⟩
  · rwa [cost_shift]
  · rwa [cost_shift]
  · simpa only [Probe.Close, Probe.defect_shift]

end Completion

lemma _root_.OAI.NumberTheory.Beal.LocalModel.raster_laws (L : LocalModel B p) : L.RasterLaws L.raster := by
  have key (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
      ∃ P : L.Screen I S, Radial a f → Completion a f P := by
    by_cases hf : Radial a f
    · obtain ⟨P, hp⟩ := Completion.ex (L := L) (I := I) (S := S) hf
      exact ⟨P, fun _ => hp⟩
    · exact ⟨Probe.tap (up a), fun h => (hf h).elim⟩
  choose W hW using key
  have un {I : Sector} {S : Shape} {a f} {P : L.Screen I S} (c : Completion a f P) :
      W I S a f = P :=
    (hW _ _ _ _ c.radial).uniq c
  exact L.raster_choice ⟨W, {
    const := un (.of_cert .const)
    hinge hs := un (.of_cert (.line hs))
    defect hf hg := (hW _ _ _ _ hf).defect (hW _ _ _ _ hg)
    tilt hf hh _ _ hc hk := (un ((hW _ _ _ _ hf).pull hh ⟨hc, hk⟩)).symm
    res hf h := (un ((hW _ _ _ _ hf).res h)).symm
    shift hf t := (un ((hW _ _ _ _ hf).shift t)).symm
  }⟩

end OAI.NumberTheory.Beal.LocalModel.G
