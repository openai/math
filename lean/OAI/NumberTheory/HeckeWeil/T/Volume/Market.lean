module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Broadcast

/-!
# Lot bounds at a hub
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {K R : Type} [Field K] [Finite R]

open Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g : Gen K R}
variable {J : ℝ}

namespace Gen.Ctx

/-- Sites in the zone plus the row site. -/
def market (r : ℝ) (s : Finset Plane) (a : Site) := insert a (zone r s)

lemma market_ne (r : ℝ) (s : Finset Plane) (a : Site) : (market r s a).Nonempty :=
  Finset.insert_nonempty ..

lemma cloud0 (r : ℝ) : cloud r 0 = 0 := by simp [cloud]

lemma zone_base (r : ℝ) (s : Finset Plane) : (0 : Site) ∈ zone r s :=
  Finset.mem_image.mpr ⟨0, Finset.mem_insert_self .., cloud0 _⟩

lemma market_low (r : ℝ) (s : Finset Plane) (a : Site) :
    ‖a‖ ≤ width (market r s a) := by
  rw [← dist_zero_right a, ← width_pair]
  exact width_mono (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr (zone_base ..)))

lemma market_high (C : Tariff K) (r : ℝ) (s : Finset Plane) (a : Site) :
    width (market r s a) + C.c + (market r s a).card * C.c ≤ ‖a‖ + C.c + C.unit r s := by
  have h := Width.insert_le (zone_base r s) a
  rw [dist_zero_right] at h
  have n : ((market r s a).card : ℝ) ≤ (insert 0 s).card + 1 := by
    exact_mod_cast (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)
  unfold market at *
  linarith [zone_bill C r s, mul_le_mul_of_nonneg_right n C.c_nonneg]

lemma zone_price (C : Tariff K) (r : ℝ) (s : Finset Plane) :
    width (zone r s) + C.c ≤ C.unit r s :=
  (le_add_of_nonneg_right (mul_nonneg (by positivity) C.c_nonneg)).trans (zone_bill ..)

omit [Field K] [Finite R]

lemma zone_supp (ig : g.In s) (r : ℝ) :
    (g.view.map (cloud r)).supp ⊆ zone r s := by
  rw [View.supp_map]
  rintro _ ⟨x, hx, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_insert.mpr (ig hx))

lemma market_supp (ig : g.In s) (r : ℝ) (a : Site) :
    (g.place r a).supp ⊆ market r s a := by
  refine (View.supp_prod ..).trans ?_
  rintro b (h | h)
  · rw [show b = a from View.supp_atom _ _ h]; exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (zone_supp ig r h)

end Gen.Ctx

open Ctx

namespace Price
variable (P : Price Site C) (r)
variable {I : Type}

/-- Fee prices on label fibers. -/
def bLots (g : Gen K R) (a : Site) (w : R → ℝ) (f : R × g.X → I) :=
  P.lots (g.place r a) (pairScore w g.s) g.tensor f

lemma band_upper [Fintype I] (ig : g.In s) (a : Site) (w : R → ℝ) (f : R × g.X → I) :
    P.band r g a w ≤ soft (‖a‖ + C.c) (P.bLots r g a w f) +
      ↑(C.unit r s * Real.log (Nat.card I)) :=
  P.lots_upper (market_ne ..) (market_supp ig r a) (sc_band ..)
    (add_nonneg (norm_nonneg _) C.c_nonneg) (C.unit_nonneg r s) (market_high ..) _ _

lemma band_lower [Fintype I] (ig : g.In s) (a : Site) (w : R → ℝ) {f : R × g.X → I}
    (kn : Known (g.place r a) g.tensor f 0) (row : Known (g.place r a) g.tensor f a) :
    soft (‖a‖ + C.c) (P.bLots r g a w f) ≤ P.band r g a w +
      ↑(C.unit r s * Real.log (Nat.card I)) := by
  refine (soft_mono_width (add_nonneg (norm_nonneg _) C.c_nonneg)
    (add_le_add_left (market_low r s a) _) _).trans ?_
  refine (P.lots_lower (Ctx.sep_place ..) (sc_band ..) (zone_base ..)
    (market_supp ig r a) (Finset.subset_insert ..) kn ?_).trans
      (add_le_add_right (WithBot.coe_le_coe.mpr
        (mul_le_mul_of_nonneg_right (zone_price ..) (Real.log_natCast_nonneg _))) _)
  intro b hb hn
  rcases Finset.mem_insert.mp hb with rfl | k
  · exact row
  exact (hn k).elim

omit [Finite R] in
lemma row_hub (g : Gen K R) (a : Site) (l : R → I) :
    Known (g.place r a) g.tensor (l ∘ Prod.fst) a :=
  fun _ _ _ _ e => congrArg l (e.1 rfl)

omit [Finite R] in
lemma row_zero (a : Site) {l : R → I} (hl : g.Sees l) :
    Known (g.place r a) g.tensor (l ∘ Prod.fst) 0 :=
  fun _ _ hx hy e => hl _ _ _ _ hx hy (e.2 _ (cloud0 r))

lemma row_lots (g : Gen K R) (a : Site) (w : R → ℝ) (l : R → I) (i : I) :
    P.bLots r g a w (l ∘ Prod.fst) i =
      P.band r (g.rows (Subtype.val : {x // l x = i} → R)) a (w ∘ Subtype.val) := by
  symm
  refine P.sc_embed (fun x => (x.1.val, x.2)) ?_ ?_ (fun _ _ => rfl) ?_ ?_
  · exact fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.mk.inj e).2
  · intro b x y
    exact and_congr (imp_congr_right fun _ => Subtype.ext_iff) Iff.rfl
  · intro x; rw [Set.indicator_of_mem]; · rfl
    exact x.1.property
  · rintro ⟨j, x⟩ h
    exact ⟨(⟨j, (mem_of_indicator_ne h).1⟩, x), rfl⟩

lemma band_empty [IsEmpty R] (g : Gen K R) (a : Site) (w : R → ℝ) :
    P.band r g a w = ⊥ := by rw [band, Subsingleton.elim g.tensor 0, P.sc_zero]

lemma band_const (g : Gen K R) (J c : ℝ) :
    P.band r g (hub J) (fun _ => c) = P.hubPrice r g J + ↑c := by
  simpa [hub_band] using P.band_add r g (hub J) 0 c

lemma concat_lots [Finite I] (g : I → Gen K R) (s : Finset Plane) (a : Site) (w : R → ℝ) (i : I) :
    P.bLots r (concat s g) a w (fun x => x.2.1) i = P.band r (g i) a w := by
  symm
  refine P.sc_embed (fun x => (x.1, ⟨i, x.2⟩)) ?_ ?_ (fun _ _ => rfl) ?_ ?_
  · intro x y e
    exact Prod.ext (Prod.mk.inj e).1
      (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd e)).2)
  · intro b x y
    exact and_congr Iff.rfl (forall_congr' fun _ =>
      imp_congr_right fun _ => (rel_sumView ..).symm)
  · intro; rw [Set.indicator_of_mem] <;> rfl
  · rintro ⟨k, ⟨j, x⟩⟩ h
    obtain rfl : j = i := (mem_of_indicator_ne h).1
    exact ⟨(k, x), rfl⟩

lemma log_factor (C : Tariff K) (r : ℝ) (s : Finset Plane) (n : ℕ) :
    C.unit r s * Real.log n ≤ 10 * C.unit r s * Real.log n :=
  mul_le_mul_of_nonneg_right (by linarith [C.unit_nonneg r s]) (Real.log_natCast_nonneg _)

lemma fee_stack [Fintype I] [Nonempty I]
    {g : I → Gen K R} (hg : ∀ i, (g i).tensor ≠ 0)
    (ig : ∀ i, (g i).In s) (ht : t ⊆ s)
    (hJ : 0 < J) (w : R → ℝ) :
    P.feeReal r (concat t g) J w ≤
      (J + C.c) * Real.log (∑ i, Real.exp (P.feeReal r (g i) J w / (J + C.c))) +
      10 * C.unit r s * Real.log (Nat.card I) := by
  have hn : (concat t g).tensor ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact fun h => hg i (funext fun x => congrFun h (x.1, ⟨i, x.2⟩))
  rw [← WithBot.coe_le_coe, P.fee_coe r hn, WithBot.coe_add,
    ← Gibbs.soft_real (add_pos_of_pos_of_nonneg hJ C.c_nonneg)]
  refine (P.band_upper r (in_concat ig ht) _ _ (fun x => x.2.1)).trans ?_
  rw [norm_hub, abs_of_pos hJ]
  exact add_le_add (le_of_eq (soft_congr fun i => by rw [concat_lots, P.fee_coe r (hg i)]))
    (WithBot.coe_le_coe.mpr (log_factor ..))

lemma fee_bridge [Fintype R] (hJ : 0 < J) (w : R → ℝ) :
    P.feeReal r (Gen.wire K R 0) J w =
      (J + C.c) * Real.log (∑ x, Real.exp (w x / (J + C.c))) := by
  rw [fee_band, band_wire, dist0, abs_of_pos hJ]
  cases isEmpty_or_nonempty R
  · simp
  rw [Gibbs.soft_real (add_pos_of_pos_of_nonneg hJ C.c_nonneg)]
  rfl

end Price

end OAI.NumberTheory.HeckeWeil.T
