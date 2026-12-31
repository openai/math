module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sheet
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer.LobeCongr

/-!
# Passing paid rows to transfer
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


namespace Sheet

variable {P : Packets K} {b : ℕ → ℝ}

private lemma force_batch {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
    {low : Paint K → ℝ → Set V} {I : Type} [Finite I] {d e : I → Paint K}
    {f : I → Module.End E.R V} {L B : ℝ} (hL : 2 ≤ L)
    (pay : ∀ i, Expense E (low (d i)) (low (e i)) (f i) B
      ((Raw.vol P b (d i) + Raw.vol P b (e i)) / L))
    (budget : (∑ᶠ i, Raw.vol P b (d i)) + (∑ᶠ i, Raw.vol P b (e i)) ≤ L)
    {x y : I → V} (read : ∀ i, y i = f i (x i)) (a : ℤ)
    {t : ℝ} (ht : 1 ≤ t) (hx : ∀ i, a • x i ∈ low (d i) t) :
    E.Force 1 (fun m => ∀ i, m • a • y i ∈ low (e i) (B * t)) := by
  let := Fintype.ofFinite I
  have h := Point.Force.pi fun i => Point.Force.of_h (pay i).nonneg ((pay i).le _ ht) (hx i)
  refine (h.mono ?_).imp fun m hm i => ?_
  · rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp only [finsum_eq_sum_of_fintype] at budget
    exact (div_le_one (by linarith)).mpr budget
  · rw [read i, ← map_zsmul, ← E.equivar_linearMap]
    exact hm i


variable {I : ℕ → Type} {d e : ∀ n, I n → Paint K}
variable {E : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer E κ}
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module (E n).R (V n)]
variable {X : ∀ n, Paint K → Submodule (E n).R (V n)}
variable {low : ∀ n, Paint K → ℝ → Set (V n)}

theorem pays
    {C : ℝ} (g : ∀ n, PrintOK b (E n) (X n) (mg n) C (low n))
    (hd : Sheet P b d) (he : Sheet P b e)
    (f : ∀ n, I n → Module.End (E n).R (V n))
    (map : ∀ᶠ n in uf.f, ∀ i, Set.MapsTo (f n i) (X n (d n i)) (X n (e n i)))
    (pay : ∀ L : ℕ → ℝ, (∀ n, 2 ≤ L n) → QP' L →
      ∃ B : ℕ → ℝ, QP' B ∧
        ∀ᶠ n in uf.f, 1 ≤ B n ∧ ∀ i, Expense (E n) (low n (d n i)) (low n (e n i))
          (f n i) (B n) ((Raw.vol P b (d n i) + Raw.vol P b (e n i)) / L n))
    {r : HR}
    {z w : T.Obj (fun n => I n → V n)}
    (hz : z ∈ T.lobe (pan X d) (coating low d) r)
    (read : ∀ᶠ ω in T.env, ∀ i, T.rep w ω i = f _ i (T.rep z ω i)) :
    w ∈ T.lobe (pan X e) (coating low e) r := by
  let L (n) := max 2 (sheetMass P b d n + sheetMass P b e n)
  have hl (n) : 2 ≤ L n := le_max_left ..
  obtain ⟨B,hB,h⟩ := pay L hl (by unfold L; growth [hd.qp, he.qp, huge_N])
  refine T.lobe_read_self (hd.gauge g) (he.gauge g) ?_ (h.mono fun _ e => e.1) hB ?_ hz
  · have vz := T.lobe_le _ _ _ hz
    rw [T.mem_submodule] at vz ⊢
    filter_upwards [vz,read,T.eventually map] with ω vz' r' m'
    rw [pan,Submodule.mem_pi] at vz' ⊢
    intro i hi
    rw [r' i]
    exact m' i (vz' i hi)
  · filter_upwards [read,T.eventually h] with ω r' h'
    have := he.finite (T.idx ω)
    intro a t ht hx
    exact force_batch (hl _) h'.2 (le_max_right ..) r' a ht hx

end Sheet

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
