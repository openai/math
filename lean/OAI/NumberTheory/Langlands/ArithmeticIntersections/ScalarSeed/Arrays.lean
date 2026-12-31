module

public import OAI.NumberTheory.Langlands.SeedTransport

/-!
# Mixing and measuring array flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed

open bipro Finset
open scoped Ac

variable {C : Ac} [Abel C] {P : C} {m : ℕ}
    {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H] {X : J → C}

def mix (F : ∀ j, NFlag m (Sb (copies I (X j)))) :
    NFlag m (Sb (copies I (bipro X))) :=
  (NFlag.direct F).along (copies.mix I X)

theorem mix_ge (F : ∀ j, NFlag m (Sb (copies I (X j)))) (k : ℕ) :
    (mix F).ge k = Sb.mix (fun j => (F j).ge k) := rfl

theorem mix_loss [QLinear C] (F : ∀ j, NFlag m (Sb (copies I (X j))))
    {w : Matrix I I ℚ} {c : ℕ} (hw : ∀ j, (F j).MatLoss w c) :
    (mix F).MatLoss w c := by
  intro i x
  obtain ⟨y,rfl⟩ : ∃ y : I → ∀ j, El (X j), tuple (fun i => tuple (y i)) = x :=
    ⟨fun i j => (proj _ j).act ((proj _ i).act x), by simp⟩
  have hh k : ∑ i, w k i • tuple (y i) = tuple (fun j => ∑ i, w k i • y i j) :=
    el_ext (fun j => by simp [Mor.map_sum])
  simp only [scalar_tuple, hh, mix_ge, Sb.mem_mix]
  intro h j
  simpa only [scalar_tuple] using hw j i (h j)

theorem tile_mix (U : ∀ j, Sb (copies I (X j))) (e : K ≃ H × I) :
    (Sb.mix U).tile e = Sb.mix fun j => (U j).tile e :=
  Sb.ext_tuple₂ (fun x => by simp; exact forall_comm)

theorem group_replicate (U : Sb (copies I P)) :
    (U.replicate J).group (Equiv.prodComm J I) = Sb.mix fun _ => U :=
  Sb.ext_tuple₂ (fun x => by simp)

variable [Measured C]

theorem rk_sub {Y Z : C} (e : IsoA Y Z) (U : Sb Y) : rk (e.sub U) = rk U :=
  (len C).sb_push_monic e.hom_monic _

theorem rk_mix (U : ∀ j, Sb (copies I (X j))) : rk (Sb.mix U) = ∑ j, rk (U j) :=
  (rk_sub _ _).trans ((len C).sb_prodPi _)

theorem rd_sub {Y Z : C} (e : IsoA Y Z) (U V : Sb Y) :
    rdist (e.sub U) (e.sub V) = rdist U V := by
  rw [rdist_eq, rdist_eq, ← map_inf, ← map_sup, rk_sub, rk_sub]

theorem rd_prod (U V : ∀ j, Sb (X j)) :
    rdist (Sb.prodPi U) (Sb.prodPi V) = ∑ j, rdist (U j) (V j) := by
  simp_rw [rdist_eq]
  rw [← Sb.prodPi_inf, ← Sb.prodPi_sup]
  simp_rw [Sb.rk_eq, Length.sb_prodPi, sum_sub_distrib]

theorem rd_tile (U V : Sb (copies I P)) (e : K ≃ H × I) :
    rdist (U.tile e) (V.tile e) = Fintype.card H * rdist U V := by
  rw [Sb.tile, Sb.tile, Sb.packProd, Sb.packProd, rd_sub, rd_prod]
  simp

def exch (U : Sb (copies I P)) : ℝ :=
  rdist (U.replicate I) (U.tile (Equiv.prodComm I I))

theorem exch_nonneg (U : Sb (copies I P)) : 0 ≤ exch U := rdist_nonneg ..

theorem exch_lip (U V : Sb (copies I P)) :
    exch U ≤ exch V + 2 * Fintype.card I * rdist U V := by
  let e := Equiv.prodComm I I
  have g := rdist_triangle (U.replicate I) (V.replicate I) (U.tile e)
  have h := rdist_triangle (V.replicate I) (V.tile e) (U.tile e)
  unfold Sb.replicate at g
  rw [rd_tile] at g
  rw [rd_tile, rdist_comm V] at h
  simp only [exch, Sb.replicate, e] at *
  linarith

theorem exch_mix (U : ∀ j, Sb (copies I (X j))) : exch (Sb.mix U) = ∑ j, exch (U j) := by
  rw [exch, Sb.replicate, tile_mix, tile_mix, Sb.mix, Sb.mix, rd_sub, rd_prod]
  rfl

theorem d1_sum (F : NFlag m (Sb (copies I P))) :
    F.switchD1 = ∑ k ∈ range m, exch (F.ge (k+1)) := by
  rw [NFlag.switchD1, NFlag.other_eq_tile]
  rfl

theorem d1_mix (F : ∀ j, NFlag m (Sb (copies I (X j)))) :
    (mix F).switchD1 = ∑ j, (F j).switchD1 := by
  simp_rw [d1_sum, mix_ge, exch_mix]
  exact sum_comm

def ample (U : Sb (copies I P)) : Prop :=
  len C (copies (I × I) P) / 5 ≤ exch U

theorem len_copies (P : C) (I : Type) [Fintype I] :
    len C (copies I P) = Fintype.card I * len C P := by
  rw [Length.apply_bipro]
  simp

theorem ample_of_interval (U : Sb (copies I P))
    (hU : 0.4 * len C (copies (I × I) P) ≤ exch U)
    {L V : Sb (copies (J × I) P)} (hl : L ≤ U.replicate J) (hv : U.replicate J ≤ V)
    (hr : rk V - rk L ≤ len C (copies (J × I) P) / 10)
    {R : Sb (copies I (copies J P))} (hrl : L.group (Equiv.prodComm J I) ≤ R)
    (hrv : R ≤ V.group (Equiv.prodComm J I)) :
    ample R := by
  let e := Equiv.prodComm J I
  let G := (copies.packProd P e).symm
  let W := (U.replicate J).group e
  have hd : rdist W R ≤ rk V - rk L := by
    rw [rdist_eq]
    conv_rhs => rw [← rk_sub G V, ← rk_sub G L]
    exact sub_le_sub (rk_mono (sup_le (G.sub.monotone hv) hrv))
      (rk_mono (le_inf (G.sub.monotone hl) hrl))
  have lip := exch_lip W R
  have hw : exch W = Fintype.card J * exch U := by
    rw [show W = _ from group_replicate U, exch_mix]
    simp
  rw [hw] at lip
  have h := mul_le_mul_of_nonneg_left (hd.trans hr) (show 0 ≤ (Fintype.card I : ℝ) by positivity)
  have g := mul_le_mul_of_nonneg_left hU (show 0 ≤ (Fintype.card J : ℝ) by positivity)
  simp only [ample, len_copies, Fintype.card_prod, Nat.cast_mul] at g h ⊢
  linarith only [g, h, lip]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed
