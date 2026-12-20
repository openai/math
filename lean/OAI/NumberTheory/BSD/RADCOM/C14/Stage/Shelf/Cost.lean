module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Systems
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Spans
import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
open Sheet OAI.NumberTheory.ShaFiniteness Mix Translation Terrain OAI.NumberTheory.HeckeWeil.AR
open Finset (univ)

open Ob Cut Coh

variable {W : Coh} [BackAPI]

section Common
variable [W.Metric] [W.Strict] [Affordable.Rules W]

omit [W.Strict] in
private theorem costLE {A : W.C.Ob} {U : W.G.Cut} {F : ℝ}
    (u : U ≤ (W.η.ob A).full)
    (h : W.Affordable A F ((W.η.ob A).perp U))
    (hF : 0 ≤ F) :
    CostLE A U F := by
  have r := h.reg
  rw [orth_perp u] at r
  refine ⟨r, ?_⟩
  have le := len_mono h.le
  rw [len_full, rk_H] at le
  have bound := h.cost_bound
  rw [r.cost_perp] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left le hF)

private theorem swap_affordable {A B : W.C.Ob} {U V : W.G.Back.Cut} {F : ℝ}
    (x : W.Affordable (A*B) F (U*V))
    (u : U ≤ (W.H A).full) (v : V ≤ (W.H B).full)
    (b : W.Bundle (B*A)) :
    W.Affordable (B*A) F (V*U) := by
  have h := Affordable.map x b (f := A.back.swap B.back) (by wt)
  rwa [Harr_swap, map_swap_mul u v] at h

omit [BackAPI] [W.Strict] in
private theorem affordable_spanned {A : W.C.Ob} {F : ℝ}
    (a : W.Bundle A) {X : W.G.Back.Cut}
    {ι : Type} {s : Set ι} {f : ι → W.G.Back.Cut}
    (h : Spans X (fun P => ∀ i ∈ s, P (f i)))
    (on_gens : ∀ i ∈ s, W.Affordable A F (f i)) :
    W.Affordable A F X := by
  have bdd : BddAbove (f '' s) := ⟨X, by
    rintro _ ⟨i, hi, rfl⟩; exact h.gens i hi⟩
  have eq : X = sSup (f '' s) := eq_of_forall_ge_iff fun _ => by
    rw [h.le_iff, (Spans.sSup bdd).le_iff]
    simp
  rw [eq]
  exact Affordable.join _ a (by
    rintro _ ⟨i, hi, rfl⟩
    exact on_gens i hi)

/-- To pay for a horizontal test it suffices to bound every rectangle. -/
private theorem pay {Λ R : Type} [Fintype R]
    {A S : W.C.Ob} (a : W.Bundle A) (s : W.Bundle S)
    (P : ℕ → Λ → ℝ → W.G.Cut) (Z : Finset ℕ) (τ : R → ℕ → Λ)
    (K : R → W.G.Back.Cut) (k : ∀ r, K r ≤ (W.H S).full)
    (e : ℝ) {F : ℝ} (hF : 0 ≤ F)
    (rect : ∀ r (x : ℕ → ℝ), ∑ i ∈ Z, x i ≤ e →
      W.Affordable (S * A) F (K r * fmeet (W.H A).full Z
        (fun i => (W.η.ob A).perp (P i (τ r i) (x i))))) :
    CostLE (A*S)
      ((W.η.ob A).horizontalTest P Z (W.η.ob S) univ τ
        (fun r => (W.η.ob S).orth (K r)) e) F := by
  unfold horizontalTest
  have eq : W.η.ob (A*S) = W.η.ob A * W.η.ob S := W.η.ob_mul (by wt) (by wt)
  refine costLE ?_ ?_ hF
  · rw [eq]
    exact fmeet_le_self ..
  rw [eq, perp_fmeet]
  apply Affordable.finset_sup (a.mul s)
  intro r _
  have le : (W.η.ob A).horizontal P Z (τ r) e ≤ (W.η.ob A).full :=
    csInf_le (OrderBot.bddBelow _) (Set.mem_insert _ _)
  rw [perp_cross_mul le (orth_le _ _), perp_orth (k r), horizontal]
  exact affordable_spanned (a.mul s) ((perp_infimum _ _ _).mul _) fun x hx => by
    rw [perp_fjoin, perp_bot]
    exact swap_affordable (rect r x hx.2) (k r) (fmeet_le_self ..) (a.mul s)

end Common

variable {T : Tower} [T.Laws] [T.CoreBridge] [W.Coords]
  {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
  [Mix.PacketAPI] [Mix.MarkerAPI] [JetLaw] [Affordable.API]
  {p : Param} {k : Fin p.d → Post a}

theorem budget (hk : Spread k)
    {L : Lodge W (Labels T.E p)} {v : W.Place} (hn : Noon T.E p L) (lg : L.Good v) :
    Budget M (frames k).mark p.A0 (L.pkt * L.sep) univ
      (off k) (primal L) (gate p) 3 := by
  intro w hw e he
  have pos := (AposQ p).trans_le hw.1
  have wid : (w : ℝ) ∈ Set.Icc (A p) (2 * A p) :=
    ⟨by unfold Terrain.A; exact_mod_cast hw.1, by unfold Terrain.A; exact_mod_cast hw.2⟩
  let H := backdrop M k (Mix.marks k) (diag p k w)
  have eq : H = pure W p T.E (tag p k) w := backdrop_pure M p hk pos
  have b : W.Bundle H.E := by
    rw [eq]
    exact (pure_good W _ _ _ (Rat.cast_pos.mpr pos)).reg.bundle
  refine pay b (lg.pkt.mul lg.sep).bundle
    (M.hpacket (Mix.marks k) (diag p k w)) (frames k).mark (off k)
    L.K (fun r => (lg.regular_K r).le) e (by norm_num) ?_
  intro r x hx
  rw [mark_eq, Finset.sum_image (spike_inj hk).injOn] at hx
  rw [mark_eq, fmeet_image]
  simp only [off_spike hk]
  change W.Affordable (_ * H.E) _ (L.K r * H.rect (T.E.stageSites p r) (x ∘ spike k))
  rw [eq]
  obtain ⟨_, _, lit⟩ := pure_lit (tag p k) hn lg wid
  exact (lit r _ (hx.trans he.2)).1

end OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
