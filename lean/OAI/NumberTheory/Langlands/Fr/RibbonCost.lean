module

public import OAI.NumberTheory.Langlands.Fr.RibbonSlice
public import OAI.NumberTheory.Langlands.Fr.RibbonFare
public import OAI.NumberTheory.Langlands.Digit.Geometry.Distance

/-!
A one-link price identity.

In a framed interval lower y, upper x through depth D, suppose M is
sandwiched between lag_d y and y. Adding lag_d x lowers the
cut cost by (D-d) times the degree difference. Proof: lag_d y is
the whole intersection of y with the depth d floor (in rank), by
the clip cost. Thus lag_d x and M too meet in lag_d y, and the
cost decrease is exactly the cost difference of the two lagged
decks. We write this via the gap square law rather than meets.

The sorted-shell cost in each fiber. Peel a maximum pick within a cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Matrix Digit LatticeModifications.Period

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

section

section Geometry

variable {X : Type} [Lattice X] (G : Geometry X) [G.Laws] {x y : X}

lemma gap_eq_cost_sup (hx : G.valid x) (hy : G.valid y) :
    G.gap x y = G.cost y - G.cost (x ⊔ y) := by
  rw [← G.gap_sup hx hy]
  have h := G.valid_sup hx hy
  exact G.gap_eq_cost_sub hy h (G.gap_of_le hy h le_sup_right)

private lemma cost_delta_sup (hx : G.valid x) (hy : G.valid y) (d D : ℝ) :
    G.cost (G.delta d x ⊔ G.delta D y) =
      G.cost (x ⊔ G.delta (D-d) y) + d * G.mass := by
  have h := G.gap_shift hy hx D d
  rw [gap_eq_cost_sup G (G.valid_delta _ hy) (G.valid_delta _ hx),
    gap_eq_cost_sup G (G.valid_delta _ hy) hx, G.cost_delta d hx,
    sup_comm (G.delta D _), sup_comm (G.delta (D-d) _)] at h
  linarith only [h]

private lemma cost_fill {b v t : X} (hb : G.valid b) (hv : G.valid v)
    (hx : G.valid x) (hy : G.valid y) (ht : G.valid t)
    (hbv : b ≤ v) (hvy : v ≤ y) (hbx : b ≤ x) (hxt : x ≤ t)
    (he : G.cost b - G.cost t = G.cost y - G.cost (y ⊔ t)) :
    G.cost (x ⊔ v) - G.cost v = G.cost x - G.cost b := by
  have sq := G.gap_square hx hb ht hy hxt (hbv.trans hvy)
  rw [sup_comm, ← gap_eq_cost_sup G ht hy,
    ← G.gap_eq_cost_sub hb ht (G.gap_of_le hb ht (hbx.trans hxt))] at he
  rw [he, add_le_add_iff_right] at sq
  have hgap := le_antisymm (G.gap_le_right hx hb hv (G.gap_of_le hb hv hbv))
    (sq.trans (G.gap_le_right hx hv hy (G.gap_of_le hv hy hvy)))
  rw [gap_eq_cost_sup G hx hv, gap_eq_cost_sup G hx hb, sup_eq_left.mpr hbx] at hgap
  linarith only [hgap]

end Geometry

variable [Fintype ι] [DecidableEq ι]
variable (g b : GL ι ℚ_[p])
local notation "G" => fiber p (DA p (Rel g b))
local notation "st" => Digit.std p (DA p (Rel g b))
variable {d D : ℝ}

variable {x y : Fr p ι}

variable {g b}

variable [API p] [(fiber p (DA p (Rel g b))).Laws]

lemma cost_slice_deck (hlat : lat b ≤ lat g) (hD : 0 ≤ D)
    (hl : SubAt D (rat b) x) (hu : SubAt D x (rat g)) :
    (G).cost (slice g b D (deck x)) = D * fare g x := by
  rw [Geometry.cost, (G).gap_of_le (slice_valid g b hD _) (G).valid_std (shape_le_std ..),
    sub_zero]
  change boxGap p st (raw g b x D) = _
  rw [← raw_rat g b D, raw, raw, boxGap, boxOut_shape hlat le_rfl hl.span deep_le_span]
  exact boxGap_span hD hu

private lemma cost_slice_deck_floor (hlat : lat b ≤ lat g) (hd : d ∈ Set.Icc 0 D)
    (hl : SubAt D (rat b) x) (hu : SubAt D x (rat g)) :
    (G).cost (slice g b D (deck x) ⊔ (G).delta d (G).std) = d * fare g x := by
  change (G).cost (_ ⊔ shift d st) = _
  rw [← slice_shorten g b hd.1 hd.2 (deck_le_span.trans hu.span),
    cost_slice_deck hlat hd.1 (hl.mono hd.2) (hu.mono hd.2)]

private lemma cost_slice_lag (hlat : lat b ≤ lat g) (hd : d ∈ Set.Icc 0 D)
    (hl : SubAt D (rat b) x) (hu : SubAt D x (rat g)) :
    (G).cost (slice g b D (lag d (deck x))) = (D-d) * fare g x + d * (G).mass := by
  have hD := hd.1.trans hd.2
  rw [slice_lag g b hD hd.1 (deck_le_span.trans hu.span),
    ← cost_slice_deck_floor hlat ⟨sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩ hl hu]
  exact cost_delta_sup G (slice_valid g b hD _) (G).valid_std d D

lemma price_lag (hlat : lat b ≤ lat g) (hd : d ∈ Set.Icc 0 D)
    (hl : SubAt D (rat b) y) (hu : SubAt D x (rat g))
    (hyx : deck y ≤ deck x)
    {M : Mod} (ha : lag d (deck y) ≤ M) (hb : M ≤ deck y) :
    (G).cost (slice g b D (lag d (deck x) ⊔ M)) - (G).cost (slice g b D M) =
      (D-d) * (fare g x - fare g y) := by
  have hD := hd.1.trans hd.2
  have valid := slice_valid g b hD
  have hxy := subAt_of_deck_le hyx D
  rw [slice_sup g b (lag_le_self.trans (deck_le_span.trans hu.span)),
    cost_fill G (valid _) (valid _) (valid _) (valid _) ((G).valid_delta d (G).valid_std)
      (slice_mono g b ha) (slice_mono g b hb) (slice_mono g b (lag_mono hyx))]
  · rw [cost_slice_lag hlat hd (hl.trans hxy) hu, cost_slice_lag hlat hd hl (hxy.trans hu)]
    ring
  · change _ ≤ shift d st
    rw [slice, ← shape_deep g b hd.1]
    exact shape_mono g b (sup_le lag_le_deep (deep_anti hd.2))
  · rw [cost_slice_lag hlat hd hl (hxy.trans hu), (G).cost_delta d (G).valid_std, (G).cost_std,
      cost_slice_deck_floor hlat hd hl (hxy.trans hu), cost_slice_deck hlat hD hl (hxy.trans hu)]
    ring

end

variable [Fintype ι] [DecidableEq ι]
variable (g b : GL ι ℚ_[p])
local notation "G" => fiber p (DA p (Rel g b))
local notation "st" => Digit.std p (DA p (Rel g b))
variable {d D : ℝ}

variable [API p] [(fiber p (DA p (Rel g b))).Laws]

namespace Cell

lemma price (hlat : lat b ≤ lat g) {c : Cell p ι} (hc : c.Fit)
    (hl : SubAt D (rat b) c.lower) (hu : SubAt D c.frame (rat g))
    {f : ι → ℝ} (hf : ∀ i ∈ c.pick, f i ∈ Set.Icc 0 D)
    {M : Mod} (ha : ∀ i ∈ c.pick, lag (f i) (deck c.lower) ≤ M) (hb : M ≤ deck c.lower) :
    (G).cost (slice g b D (c.paint f ⊔ M)) - D * fare g c.frame =
      ((G).cost (slice g b D M) - D * fare g c.lower) + ∑ i ∈ c.pick, f i := by
  induction hen : c.pick.card using Nat.strong_induction_on generalizing c with
  | h n ih =>
    rcases c.pick.eq_empty_or_nonempty with he | hne
    · have hf' : c.lower = c.frame := by
        simp only [lower, he, Finset.notMem_empty, ↓reduceIte]
        rw [show (fun _ : ι => (1 : Rˣ)) = 1 from rfl, map_one, mul_one]
      simp [hf', he, paint]
    obtain ⟨i, hi, hi'⟩ := Finset.exists_max_image c.pick f hne
    let k := c.erase i
    have hk := hc.erase i
    have he : k.lower = c.lower := erase_lower hi
    have hk' : deck k.frame ≤ deck c.frame := (hc.onePick i).lower_le
    have hsub : k.pick ⊆ c.pick := Finset.erase_subset _ _
    have hlt : k.pick.card < n := (Finset.card_erase_lt_of_mem hi).trans_eq hen
    have hkl : deck c.lower ≤ deck k.frame := he ▸ hk.lower_le
    have hs : ∀ j ∈ k.pick, lag (f j) (deck k.lower) ≤ M := fun j hj =>
      he.symm ▸ ha _ (hsub hj)
    specialize ih _ hlt hk (he.symm ▸ hl) ((subAt_of_deck_le hk' _).trans hu)
      (fun _ hj => hf _ (hsub hj)) hs (he.symm ▸ hb) rfl
    have vlo : lag (f i) (deck k.frame) ≤ k.paint f ⊔ M :=
      (lag_frame_le (fun _ hj => hi' _ (hsub hj))).trans (sup_le_sup le_rfl (he.symm ▸ ha i hi))
    have hprice := price_lag hlat (hf i hi) (hl.trans (subAt_of_deck_le hkl _)) hu hk' vlo
      (sup_le paint_le_deck (hb.trans hkl))
    have hf' : fare g k.frame = fare g c.frame + 1 := hc.fare_erase g i
    have sum : f i + ∑ j ∈ k.pick, f j = ∑ j ∈ c.pick, f j :=
      Finset.add_sum_erase _ _ hi
    rw [he, hf'] at ih
    rw [hf'] at hprice
    rw [paint_peel hi hi' (ha i hi), ← sum]
    linarith only [ih, hprice]

end Cell

namespace Ribbon

variable {α : Type} {r : Ribbon p ι α} {c : α → Cell p ι} {f f' : α → ι → ℝ}

/-- Based at one clock, through depth D. -/
structure Band (D : ℝ) (r : Ribbon p ι α) (c : α → Cell p ι) : Prop where
  fit : r.Fit c
  le : lat b ≤ lat g
  lower : SubAt D (rat b) r.last
  upper : SubAt D r.first (rat g)

/-- Ribbon output at one clock. -/
def bead (r : Ribbon p ι α) (c : α → Cell p ι) (D : ℝ) (f : α → ι → ℝ) :
    Raw p (DA p (Rel g b)) := slice g b D (r.melt c f)

variable {g b}

omit [API p] [(fiber p (DA p (Rel g b))).Laws] in
lemma Band.mono (hr : Band g b D r c) (h : d ≤ D) : Band g b d r c :=
  ⟨hr.fit, hr.le, hr.lower.mono h, hr.upper.mono h⟩

omit [API p] [(fiber p (DA p (Rel g b))).Laws] in
lemma Band.melt_le (hr : Band g b D r c) (f : α → ι → ℝ) : r.melt c f ≤ span D (rat g) :=
  (hr.fit.melt_le_first f).trans (deck_le_span.trans hr.upper.span)

lemma Band.cost (hr : Band g b D r c) (hD : 0 ≤ D) (hf : r.Ordered c f D) :
    (G).cost (bead g b r c D f) = D * fare g r.first + r.sum c f := by
  unfold bead
  refine hr.fit.induction (motive := fun r =>
    Band g b D r c → r.Ordered c f D →
    (G).cost (slice g b D (r.melt c f)) = D * fare g r.first + r.sum c f) ?_ ?_ hr hf
  · intro r h he hr _
    rw [melt_nil h, ← he, cost_slice_deck hr.le hD (hr.lower.trans
      (subAt_of_deck_le he.ge _)) hr.upper]
    simp [sum, h]
  · intro r s a h hl hu hd hc hs ih hr hf
    have hcu : SubAt D (c a).frame (rat g) :=
      (subAt_of_deck_le hu.ge _).trans hr.upper
    have hsu : SubAt D s.first (rat g) :=
      hd.symm ▸ (subAt_of_deck_le hc.lower_le _).trans hcu
    have hsl : SubAt D (rat b) s.last := hl ▸ hr.lower
    have hcl : SubAt D (rat b) (c a).lower :=
      hd ▸ hsl.trans (subAt_of_deck_le hs.last_le_first _)
    rcases hf with ⟨hm, hp⟩
    rw [h, List.forall_mem_cons] at hm
    rw [h, List.pairwise_cons] at hp
    specialize ih ⟨hs, hr.le, hsl, hsu⟩ ⟨hm.2, hp.2⟩
    have hmelt := hs.melt_le_first f
    rw [hd] at hmelt ih
    have hprice := Cell.price g b hr.le hc hcl hcu hm.1
      (fun i hi => hd ▸ hs.lag_first_le (fun _ hb => hp.1 _ hb _ hi)) hmelt
    rw [melt_cons h hl, fare_of_deck_eq g hu,
      show r.sum c f = (∑ i ∈ (c a).pick, f a i) + s.sum c f by simp [sum, h]]
    rw [ih] at hprice
    linarith only [hprice]

end Ribbon
end OAI.NumberTheory.Langlands.Fr
