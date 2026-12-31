module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Defense
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.LightCast
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Aligned.Recall
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Shooter

/-!
# Charged independence of goalie tails

Defense: if a sum of tails dies, the sum of pivots has to lift from
a global section (`recall`). Trace this using the finite scalar moves
on the first column against finite global inputs there. Thus we can use
`save` (Y-game trial + scale Afterimage) to get cheap forcing of the
source values.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Scale _root_.Filter Horizontal
open Y hiding badge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable {r : A.Rink R χ} {I : Batch}
variable {s : A.Shines R} {a : A.Alloy} {q : QBatch I} {S : Finset (Place ℚ)}
variable (g : r.Goalie s a q S)
variable {x : ℕ} {v : Place ℚ}
variable {ι : Type} [Fintype ι] {p : ι → d → GaussRat}

namespace Goalie

variable (hx : r.active x)

include hx in
private lemma kickRep {p} (hp : OnPitch χ p) {t l} (ht : r.lamp.scope.Rep 1 t l)
    {d : ℝ} (hd : 1 ≤ HB.const I d) {f}
    (tf : A.Tableau (perch x berth v (HB.const I d)) f) :
    ∃ y, (s.rubbing q tf).Rep Flash y
        ((g.pin x p (r.lamp.insert I l)).pivot v (HB.const I d)) ∧
      ∀ᶠ ω in A.T.env, (A.T.rep y ω (I.first _)).val =
        r.hit _ x p v d (A.T.rep t ω) := by
  obtain ⟨y, hy, k⟩ := g.critical hx hp Den.one (r.lamp.insert_rep I ht) hd (HB.draw_const d) tf
  rw [mul_one] at hy
  refine ⟨_, (s.rubbing_rep q tf).mpr hy, ?_⟩
  filter_upwards [k, A.solo_ae I t] with ω hw eq
  simpa [ray, eq] using hw (I.first _)

variable (s q) in
private lemma globalRep {h} (hh : 1 ≤ h) {f} (tf : A.Tableau (perch x berth v h) f)
    (w : (A.dust I).X.W 0) :
    ∃ y, (s.rubbing q tf).Rep Flash y ((A.dust I).X.Wup (perch_nonneg hh) w) ∧
      ∀ᶠ ω in A.T.env, (A.T.rep y ω (I.first _)).val ∈ A.D.X (dark _) 0 := by
  have t0 : A.Tableau (0 : HD I K) (fun _ _ => 0) := ⟨rfl, A.perch_zero, draw_zero⟩
  let up := perch_nonneg (K := K) (x := x) (aux := berth) (v := v) hh
  obtain ⟨u, hu⟩ := (s.lit q t0.high).lightWin.exists_rep Flash w
  have k := (s.lit q t0.high).up den_flash hu (s.lit q tf.high) up
  refine ⟨_, (s.rubbing_rep q tf).mpr k, ?_⟩
  have tr : s.toStageLights.Traces q t0 u
      (fun ω i => (A.T.rep (s.readEtch q t0 u) ω i).val) :=
    Eventually.of_forall fun _ _ => rfl
  exact (tr.rise tf up).mono fun ω hw =>
    (hw (I.first _)).symm ▸ (A.T.rep (s.readEtch q t0 u) ω (I.first _)).property

open Afterimage

theorem strong : g.Strong := by
  intro x v hx hv ι _ p hp he ε hε
  let pk := r.k.peak (Fintype.card ι)
  obtain ⟨m, hm, ha⟩ := ((eventually_ge_atTop 2).and (afford pk.cost hε)).exists
  have hd := pk.depth_ge m
  have hh : 1 ≤ HB.const I (pk.depth m) :=
    (HB.draw_one.le (HB.draw_const _)).mpr (Eventually.of_forall fun _ _ => hd)
  refine ⟨_, hd, g.stop_of_fixed hx hv hp hh ?_⟩
  intro l zero
  obtain ⟨w, e⟩ := (s.boarded q).X_use.loom.toAligned.recall
    (a := pun_le (zero_le_one.trans hh) hv) (A := A)
    (fun i => g.fits hx (hp i) (r.lamp.insert I (l i))) hx.2 hh hv zero
  let tf := A.perch_table (x := x) (v := v) hh (HB.draw_const _)
  obtain ⟨y, hy, k⟩ := globalRep s q hh tf w
  rw [e] at hy
  exact save hx pk rfl hε.le hm ha he (perch_lane hh (HB.draw_const _))
    (fun i _ ht => g.kickRep hx (hp i) ht hh tf) hy k

end Goalie
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
