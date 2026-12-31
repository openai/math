module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.PrintOK.Deal
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer.LobeCongr

/-!
# Read a deck of unary deals
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter Grid

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


namespace Sheet

variable {P : Packets K} {b : ℕ → ℝ}
variable {I J : ℕ → Type} {d : ∀ n, I n → Paint K} {e : ∀ n, J n → Paint K}
variable {E : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer E κ}
variable {s : Space (Pole K) (Seam K)} {M : ∀ n, Model s (E n)}

theorem deck
    {low : ∀ n, Paint K → ℝ → Set (M n).V} {C : ℝ}
    (g : ∀ n, PrintOK b (E n) (M n).W (mg n) C (low n))
    (hs : s.bed = P.bed b)
    (hd : Sheet P b d) (he : Sheet P b e)
    {x : ℕ} {c : ∀ n, J n → Card (I n) (Pole K)}
    (v : ∀ᶠ n in uf.f, ∀ j, s.Valid x (d n) (e n j) (c n j))
    {r : HR}
    {z w} (hz : z ∈ T.lobe (pan (fun n => (M n).W) d) (coating low d) r)
    (hw : w ∈ T.submodule (pan (fun n => (M n).W) e))
    (read : ∀ᶠ ω in T.env, ∀ j, (M (T.idx ω)).Read x (d _) (e _ j) (c _ j)
      (T.rep z ω) (T.rep w ω j)) :
    w ∈ T.lobe (pan (fun n => (M n).W) e) (coating low e) r := by
  let H (n : ℕ) := max 2 (C * sheetMass P b e n)
  have hc : 0 ≤ C := zero_le_one.trans (g 0).one_le
  have h2 (n) : 2 ≤ H n := le_max_left ..
  have h1 (n) : 1 ≤ H n := le_trans (by norm_num) (h2 n)
  refine T.lobe_read_self (hd.gauge g) (he.gauge g) hw (l := fun n => H n ^ C)
    (Eventually.of_forall fun n => Real.one_le_rpow (h1 n) hc) ?_ ?_ hz
  · have hH : 1 ≤ uf.cls H := by ultra; simp [h1]
    dsimp [H] at hH ⊢
    growth [he.qp, huge_N, hH, hc]
  rw [T.mem_submodule] at hw
  filter_upwards [hw,read,T.eventually v,T.eventually hd.quarto,T.eventually he.quarto]
    with ω hw' read' v' d' e'
  intro a r hr hz
  have := he.finite (T.idx ω)
  exact (g _).deals hs d' e' v' (fun j => (Submodule.mem_pi.mp hw') j (Set.mem_univ _))
    read' (h2 _) (le_max_right ..) a hr hz

end Sheet

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
