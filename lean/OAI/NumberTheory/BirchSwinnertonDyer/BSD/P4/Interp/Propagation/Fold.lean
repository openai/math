module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Core

/-!
From core estimates to disk estimates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic PowerSeries
open BasisRatio Metric
open Real (exp sqrt)
namespace Propagation
open Scene
open DivTable
variable {T : Tower} {S U : DivTable T} {C : Scene T} {M : C.Mark S}
  {N : C.Mark U} {σ : Emb} {n : ℕ+} {L : Link T C.τ σ}
  {D : Stadium M} {d m : ℕ} {φ : Form C S d} {B E K : ℝ} {R : Reading S S} {P : Reading S U}

namespace Fold

/-- Peak bed result with suppression on the whole core, useful also for moving targets. -/
@[expose] public def CoreBed (M : C.Mark S) (hs : L.Sync S) (n : ℕ+)
    (d : ℕ) (η J K : ℝ) : Prop :=
  ∃ p : S.Index n → Submodule ℂ (S.Mon n d → ℂ), ∀ keep : Set (S.Index n),
    Masks.DimGE (⨆ a ∈ keep, p a) (mass keep - η) ∧
    ∀ z ∈ ⨆ a ∈ keep, p a, ‖z‖ ≤ 1 → ∀ G : Ride C L n,
      (∀ l : C.Word, l.length ≤ K*J^2 →
        ∀ b, (G.move l).Hits M b → b ∉ keep) →
      Display (G.form hs z) ((K - J*η)*d)

public theorem core_bed (D : Stadium M) :
    ∀ᶠ K in atTop, ∀ σ (L : Link T C.τ σ) (hs : L.Sync S) (n : ℕ+) {η J : ℝ},
      0 < η → η ≤ 1/3 → 1 ≤ J → ∀ᶠ d in atTop, CoreBed M hs n d η J K := by
  filter_upwards [core_thread D] with K h σ L hs n η J hη hη' hj
  filter_upwards [h σ L hs n hη hη' hj] with d hd
  obtain ⟨p,hp⟩ := hd
  refine ⟨p,fun keep => ⟨(hp keep).1,fun z hz hn G far => ?_⟩⟩
  obtain ⟨Y,y0,out⟩ := (hp keep).2 (le_refl 0) 0 (fun _ _ => Bobbin.zero)
  have dpy := out z hz hn G.g G.lifts 1 (Bobbin.one le_rfl)
    (fun l hl a ha m => (far l hl a ha m).elim) G.lifts
  rw [zero_add,y0 rfl,LinearMap.zero_apply] at dpy
  intro x hx hr
  have ze : (G.form hs (0 : S.Mon n d → ℂ)).t x = 0 := by
    unfold Ride.form Ride.printRef
    dsimp
    erw [map_zero,gr_ok _ (G.onRef hr),map_zero]
  specialize dpy x hx hr
  change ‖(G.form hs (0 : S.Mon n d → ℂ)).t x - 1 * _‖ ≤ _ at dpy
  rwa [ze,zero_sub,norm_neg,one_mul] at dpy

end Fold

lemma fit_out {w : ℚ} {k : ℕ} {hs : L.Sync S} {G : Ride C L n}
    {z y : S.Col n w k → ℂ} {f : C.D → ℂ} {F : ℝ}
    (h : Display ((G.form hs z).error (G.form hs y) f) E)
    (hc : Correct N L P) (hscr : Screen N S F)
    (hb : E + F * S.degAt n w k ≤ B) :
    FitDisk N P z y G.g f B := by
  intro a touch x hx
  simp only [hc.eqn G touch]
  exact (h.showDisk hc.aligned.radial hscr _ x hx).trans (Real.exp_le_exp.mpr hb)

lemma screen_large (h : Radial N) (S : DivTable T) :
    ∀ᶠ F in atTop, Screen N S F := by
  obtain ⟨F,_,s⟩ := screen h S
  filter_upwards [eventually_ge_atTop F] with _ hf a x hx
  exact (s a x hx).trans (Real.exp_le_exp.mpr hf)

public lemma spins {ι : Type} [Finite ι] {W : ι → DivTable T} (H : Venue S W) :
    ∀ᶠ K in atTop, ∀ σ (L : Link T H.scene.τ σ) src dst,
      Correct H.source L src → (∀ i, Correct (H.dest i) L (dst i)) →
      Spins H.toBackdrop (L.access H.scene) src dst K := by
  obtain ⟨F,s,t⟩ := ((screen_large H.stadium.radial S).and
    (eventually_all.mpr fun i => screen_large (H.goal i) S)).exists
  obtain ⟨A,h⟩ := (core_thread H.stadium).exists
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (4*(A+F))]
    with K ha hk σ L src dst hs ht n w hw J hj η hη hη'
  filter_upwards [S.eventually_degAt n hw.le,(S.degAt_top n hw).eventually
    (h σ L hs.aligned.sync n hη hη' (show 1 ≤ (J:ℝ) by exact_mod_cast hj))] with m he hd
  have cost : A * J^2 ≤ K * J^2 := by gcongr
  obtain ⟨p,hp⟩ := hd
  refine ⟨p,fun keep => ⟨(hp keep).1,fun {V} hv c hc => ?_⟩⟩
  obtain ⟨Y,y0,out⟩ := (hp keep).2 hv c (fun a ha => (hc a ha).mono cost)
  refine ⟨Y,y0,fun z hz hn g lift f hf align => ?_⟩
  have dpy := out z hz hn g lift f (hf.mono cost)
    (fun l hl a ha hq _ hx => align l (hl.trans cost) a ha hq (H.scene.explore_mono cost hx)) lift
  let k := m.factorial
  let d := S.degAt n w k
  have hb : V + (A-J*η)*d + F*d ≤ V + k*(K*w/4-J*η*w) := by
    have low : A + F ≤ K/4 := by linarith
    calc
      _ = V + (A+F-J*η)*d := by ring
      _ ≤ V + (K/4-J*η)*d := by gcongr
      _ = _ := by rw [he]; ring
  exact ⟨fit_out dpy hs s hb,fun i => fit_out dpy (ht i) (t i) hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
