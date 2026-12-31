module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Afterimage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Kick

/-!
# Depth-charge independence on critical-width windows
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Y Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable {r : A.Rink R χ}
variable {ι : Type} [Fintype ι] {I : Batch}
variable {x : ℕ} {v : Place ℚ} {f : RowSeq I (Paint K)}
variable {p : ι → d → GaussRat}
variable (hx : r.active x)

open Afterimage

variable {ε : ℝ} {m : ℕ}
variable (pk : Peaks)
variable (hpk : pk = r.k.peak (Fintype.card ι))
variable (he : 0 ≤ ε) (hm : 2 ≤ m) (ha : Affordable ε pk.cost m)
variable (hp : Ensemble χ p) (lane : r.Lane I x v (fun _ _ => pk.depth m) f)
variable {g : Gauge (fun _ => A.E) (A.etching f)}
variable {Z : Type} [AddCommGroup Z] [Module A.Z.R Z]
variable {u : Window (g.ball A.T) Z}
variable {t : ι → A.T.Obj A.shot} {l : ι → r.lamp.X}
variable (ht : ∀ i, r.lamp.scope.Rep 1 (t i) (l i))

include hx hpk he hm ha hp lane ht

lemma shoot {y} (hy : u.Rep Flash y 0)
    (discrepancy : ∀ᶠ ω in A.T.env, (∑ i, r.hit _ x (p i) v (pk.depth m) (A.T.rep (t i) ω)) -
        (A.T.rep y ω (I.first _)).val ∈ A.D.X (dark _) 0)
    (i : ι) : A.Z.Force ε (fun j => j • l i = 0) := by
  refine window _ _ ha he (pk.gain_ge m) ht hy ?_ i
  filter_upwards [discrepancy, A.T.eventually lane.ok,
    A.T.eventually (room_flash (C := pk.gain m) (k := pk.cost))] with ω hz hn room j
  intro B C hB hC high hl low
  let n := A.T.idx ω
  have law := (r.laws n).independent ι (p := p)
  rw [← hpk] at law
  apply law hp hx v hm (flash_pos n) room hB hC high hl (zsmul_mem hz j)
  change ((∑ i, r.hit n x (p i) v (pk.depth m) (j • A.T.rep (t i) ω)) - _) ∈
    A.dye.low _ ((r.round n).crit x v (pk.depth m)).1 _
  simp only [map_zsmul, ← Finset.smul_sum, smul_sub]
  rw [sub_sub_cancel, ← (hn (I.first _)).2]
  exact low (I.first n)

omit ht in
/-- If the sum of the critical lifts can be represented by a global section at
precision Flash, the inputs are essentially zero. -/
lemma save {z : ι → Z}
    (critical : ∀ i t, r.lamp.scope.Rep 1 t (l i) →
      ∃ y, u.Rep Flash y (z i) ∧ ∀ᶠ ω in A.T.env, (A.T.rep y ω (I.first _)).val =
        r.hit _ x (p i) v (pk.depth m) (A.T.rep t ω))
    {w} (globalLift : u.Rep Flash w (∑ i, z i))
    (base : ∀ᶠ ω in A.T.env, (A.T.rep w ω (I.first _)).val ∈ A.D.X (dark _) 0)
    (i : ι) : A.Z.Force ε (fun j => j • l i = 0) := by
  classical
  choose t ht using fun i => r.lamp.scope.exists_rep 1 (l i)
  have pivot (s : Finset ι) : ∃ y, u.Rep Flash y (∑ i ∈ s, z i) ∧
      ∀ᶠ ω in A.T.env, (A.T.rep y ω (I.first _)).val =
        ∑ i ∈ s, r.hit _ x (p i) v (pk.depth m) (A.T.rep (t i) ω) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨0, by simpa using u.rep_π Flash 0, by
        filter_upwards [A.T.rep_zero (X := A.etch f)] with ω e; rw [e]; rfl⟩
    | @insert j s jn ih =>
      obtain ⟨y, hy, yi⟩ := ih
      obtain ⟨w, hw, wi⟩ := critical _ _ (ht j)
      simp only [Finset.sum_insert jn]
      refine ⟨_, hw.add hy, ?_⟩
      filter_upwards [wi, yi, A.T.rep_add w y] with ω ew ey e
      rw [e, ← ew, ← ey]; rfl
  obtain ⟨y, hy, yi⟩ := pivot Finset.univ
  have lift := hy.sub globalLift
  rw [sub_self] at lift
  refine shoot hx pk hpk he hm ha hp lane ht lift ?_ i
  filter_upwards [yi, base, A.T.rep_sub y w] with ω ey b e
  rw [e, ← ey, Pi.sub_apply, Submodule.coe_sub, sub_sub_cancel]
  exact b

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
