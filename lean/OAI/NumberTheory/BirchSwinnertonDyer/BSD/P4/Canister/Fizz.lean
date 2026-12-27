module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Bundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Crown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Lip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Dials
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdm

/-!
# Economy of weight atoms
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Canister

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic Probe P3 Vol Local Filling Parity _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal

variable {P : Probe.{0}}

namespace Foam

abbrev due (p : ℕ) (X : P.RAb) := (cokernel (p • 𝟙 X)).entropy

variable {p : ℕ} {X Y : P.RAb}

lemma due_epi (p) (f : X ⟶ Y) [Epi f] : due p Y ≤ due p X :=
  price_coker_le (show (p • 𝟙 X) ≫ f = f ≫ (p • 𝟙 Y) by simp)

lemma due_clip (p) (g : X ⟶ X) (f : X ⟶ Y) [Epi f]
    (h : g ≫ f = 0) : due p Y ≤ due p (cokernel g) :=
  have := epi_of_epi_fac (cokernel.π_desc g f h)
  due_epi p (cokernel.desc g f h)

lemma cost (p) (f : X ⟶ Y) :
    due p (cokernel f) = (cokernel ((Red.functor p).map f)).entropy := by
  let f₀ := cokernel.π f ≫ Adic.mk p _
  let f₁ := Adic.mk p Y ≫ cokernel.π (Red.map p f)
  obtain ⟨a, ha⟩ : ∃ a, f₀ ≫ a = f₁ := by
    have k : f ≫ f₁ = 0 := by rw [← Red.mk_map_assoc, cokernel.condition, comp_zero]
    have z : p • (cokernel.desc f f₁ k) = 0 := by
      rw [← cancel_epi (cokernel.π f), comp_nsmul, cokernel.π_desc, comp_zero]
      rw [← nsmul_comp, nsmul_mk, zero_comp]
    exact ⟨Red.desc _ _ z, by rw [assoc, Red.mk_desc, cokernel.π_desc]⟩
  obtain ⟨b, hb⟩ : ∃ b, f₁ ≫ b = f₀ := by
    exact ⟨cokernel.desc _ (Red.map p (cokernel.π f))
      (by rw [← cancel_epi (Adic.mk p _)]
          simp), by rw [assoc, cokernel.π_desc, Red.mk_map]⟩
  change (Red p (cokernel f)).entropy = (cokernel (Red.map p f)).entropy
  exact RAb.entropy_iso ⟨a, b,
    by rw [← cancel_epi f₀, comp_id, ← assoc, ha, hb], by rw [← cancel_epi f₁, comp_id, ← assoc, hb, ha]⟩

lemma cost_iter (p) (x : ℕ → (X ⟶ X))
    (z : x 0 = 𝟙 _)
    (w : ∀ n, x (n + 1) = x n ≫ x 1) (n) :
    due p (cokernel (x n)) ≤ n * due p (cokernel (x 1)) := by
  rw [cost, cost]
  induction n with
  | zero =>
    rw [z, (Red.functor p).map_id, RAb.entropy_eq_zero.mpr (isZero_cokernel_of_epi _)]
    exact bot_le
  | succ n ih =>
    rw [w, Functor.map_comp, Nat.cast_succ, add_mul, one_mul]
    exact (price_coker_comp_le ..).trans (add_le_add ih le_rfl)

lemma speed_mul {X Y : ℤ → P.RAb} (g : Speed p X) (n : ℤ → ℕ)
    (hn : Poly (↑) (fun i => (n i : ℝ)))
    (h : ∀ i, due p (Y i) ≤ n i * due p (X i)) :
    Speed p Y := by
  intro b hb
  refine lt_of_le_of_lt ?_ (g (fun i => b i * n i) (by simpa using hb.mul hn))
  exact ENNReal.tsum_le_tsum fun i => by
    rw [Nat.cast_mul, mul_assoc]; exact mul_le_mul_right (h i) _

lemma finite {X : ℤ → P.RAb} (g : Speed p X) (i) :
    due p (X i) ≠ ⊤ := by
  have gt : ∑' i, due p (X i) < ⊤ := by simpa using g (fun _ => 1) (.const ..)
  exact ((ENNReal.le_tsum i).trans_lt gt).ne

end Foam

open Foam P3.Paired

variable [P.Saturated]
variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}

namespace Froth

abbrev row (r : Radius p) (A : PairedSlot p H) (n i) :=
  cokernel (Stock.x (A.lane i) r.cut n)

lemma first (h : Froth r A) : Speed p (row r A 1) := by
  refine speed_mul h (fun _ => 1) (.const ..) fun i => ?_
  rw [Nat.cast_one, one_mul]
  let B := A.lane i
  let inc := ofLE _ _ (B.anti r.cut zero_le_one)
  have e : imageSubobject inc ≤ imageSubobject (Stock.x B r.cut 1) := by
    rw [← push_le_push_iff (B.U r.cut 0).arrow, ← image_comp, ofLE_arrow,
      imageSubobject_mono, mk_arrow, ← image_comp, Stock.x_arrow]
    simpa [push] using B.le_push_x 1 r.cut 0
  have z := image_le_kernel_iff.mp (e.trans (image_le_kernel_iff.mpr (cokernel.condition _)))
  have := epi_of_epi_fac (cokernel.π_desc _ _ z)
  exact due_epi _ (cokernel.desc _ _ z)

lemma row_speed (h : Froth r A) (n : ℤ → ℕ) (hn : Poly (↑) (fun i => (n i : ℝ))) :
    Speed p (fun i => row r A (n i) i) :=
  speed_mul h.first n hn (fun _ => cost_iter _ _ (Stock.x_zero ..) (fun _ => Stock.x_add ..) _)

lemma row_finite (h : Froth r A) (n i) : due p (row r A n i) ≠ ⊤ :=
  Foam.finite (h.row_speed (fun _ => n) (.const ..)) i

end Froth

namespace Bulb.High

variable {T : Plan r j A} {R : CochainComplex P.RAb ℤ}
  {M L : ∀ i, Subobject (R.X i)} {B : Bulb T R M L}
  {S : ℤ → ℝ} (h : B.High S)

lemma ref_aux (i) : ∃ (g : Stock.stage r (A.lane i) 0 ⟶ (h.ref i : P.RAb)),
    g ≫ (h.ref i).arrow = h.route 0 i ∧ IsSplitEpi g := by
  obtain ⟨w, ew⟩ := h.start_section i
  obtain ⟨g, eg⟩ := from_image
    (show imageSubobject (h.route 0 i) ≤ imageSubobject (h.ref i).arrow by
      rw [origin, imageSubobject_mono, mk_arrow])
  exact ⟨g, eg, ⟨⟨w, by rw [← cancel_mono (h.ref i).arrow, assoc, eg, ew, id_comp]⟩⟩⟩

lemma cover {f : ℤ → ℝ} (h : Poly (↑) f) :
    ∃ n : ℤ → ℕ, Poly (↑) (fun i => (n i : ℝ)) ∧ ∀ i, f i ≤ n i := by
  apply Big.choose_poly (P := fun i n => f i ≤ n)
  exact h.imp fun _ p i _ g => (le_abs_self _).trans ((p i).trans g)

lemma ref_speed (s : Poly (↑) S) (w : Froth r A) :
    Speed p (fun i => (h.ref i : P.RAb)) := by
  obtain ⟨n, hn, b⟩ := cover (f := fun i => 2 * S i * (p : ℕ)) (by growth_bound)
  refine speed_mul (w.row_speed n hn) (fun _ => 1) (.const ..) fun i => ?_
  rw [Nat.cast_one, one_mul]
  obtain ⟨g, eg, sg⟩ := h.ref_aux i
  refine due_clip _ _ g ?_
  rw [← cancel_mono (h.ref i).arrow, assoc, eg, zero_comp]
  apply h.cut_off
  rw [Stock.x_arrow]
  exact le_trans ((A.lane i).push_x_le ..)
    ((A.lane i).anti _ (by rw [zero_add]; exact (le_div_iff₀ (by exact_mod_cast p.2.pos)).mpr (b i)))

lemma rapid (s : Poly (↑) S) (w : Froth r A) :
    Rapid p h.ref where
  rational i := (Frac.isLocal_some_iff ..).mpr (h.rat i)
  span i := (h.ref_spans i).isIso
  speed := h.ref_speed s w
  compact i := by
    obtain ⟨g, eg, ⟨⟨z, ez⟩⟩⟩ := h.ref_aux i
    exact (PCompact.of_red ((Stock.complete_roll ..).of_retract z g ez)
      (Foam.finite (h.ref_speed s w) i)).compact

lemma coin_close (s : Poly (↑) S) (k : ℤ) :
    Close p (↑) (fun i => h.coin (i + k) i) h.ref := by
  refine ⟨?_, .of_le fun i => (h.ref_gold i).trans (h.gold_coin _ _)⟩
  have e : Poly (↑) (fun i => (B.m.swell (i + k - 1) : ℝ)) :=
    Poly.trans (by push_cast; growth_bound) (B.m.poly_swell.comp (fun i => i + k - 1))
  obtain ⟨n, hn, c⟩ := cover (((Poly.const _ (fast r)).mul s).add e)
  refine Lighter.of_poly hn fun i => (scale_anti _ ?_ _).trans (h.coin_ref _ _)
  exact_mod_cast (add_le_add_left (Int.floor_le _) _).trans (c i)

lemma gold_close (s : Poly (↑) S) : Close p (↑) h.gold h.ref :=
  ⟨(h.coin_close s 0).1.mono_left (fun _ => h.gold_coin ..), .of_le h.ref_gold⟩

lemma coin_gold (s : Poly (↑) S) (k : ℤ) :
    Close p (↑) (fun i => h.coin (i + k) i) h.gold :=
  (h.coin_close s k).trans (h.gold_close s).symm

lemma X_close (s : Poly (↑) S) :
    Close p (↑) h.X (h.bank.total h.gold) := by
  have v := (h.coin_gold s 1).reindex (v := (↑)) (· - 1) (by push_cast; growth_bound)
  simp only [sub_add_cancel] at v
  have w := h.coin_gold s 0
  simp only [add_zero] at w
  rw [show h.X = _ from funext h.X_eq]
  exact (v.push (fun i => (h.bank i).inl)).sup (w.push (fun i => (h.bank i).inr))

end Bulb.High

end BSD.P4.Canister

namespace BSD.P4.Canister

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic Probe P3 Vol Local Filling P3.Paired

variable {P : Probe.{0}} [P.Saturated]
  {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}
  {T : Plan r j A} {R : CochainComplex P.RAb ℤ}
  {M L : ∀ i, Subobject (R.X i)}

namespace Froth

lemma compactPiece (f : Froth r A) (T : Plan r j A) (i n) {s}
    (h : ∀ k ∈ s, (k : Bin p).2 < n) :
    PCompact p ((T.box i).piece 0 s : P.RAb) := by
  let F := T.box i
  let u := F.blade s ≫ F.lay
  have im : imageSubobject u = F.piece 0 s := by
    rw [show u = _ from rfl, image_comp, F.range_blade, F.rest_lay]
  have z : Stock.x (A.lane i) r.cut n ≫ u = 0 := by
    have k : Stock.x (A.lane i) r.cut n ≫ F.blade s = 0 := by
      refine F.π_ext fun a => ?_
      rw [assoc, zero_comp]
      by_cases ha : a ∈ s
      · rw [F.blade_in ha]
        exact F.image_le_rest.mp ((T.lane i).image_x r.cut n).le a (not_le.mpr (h a ha))
      · rw [F.blade_out ha, comp_zero]
    rw [show u = _ from rfl, ← assoc, k, zero_comp]
  apply PCompact.of_red (F.complete_piece F.fits_zero s)
  rw [← im]
  refine ne_top_of_le_ne_top (f.row_finite n i)
    (Foam.due_clip _ _ (factorThruImageSubobject u) ?_)
  rw [← cancel_mono (imageSubobject u).arrow]; simp [z]

lemma atom (f : Froth r A) (T : Plan r j A) (m i n) :
    PCompact p (T.atom m i n : P.RAb) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((n : ℝ) + m.shoulder i + 1) * r.Q)
  refine f.compactPiece T i N fun k hk => ?_
  change (m.b r i k).toNat = n at hk
  have w : wt (fast r) k ≤ n + m.shoulder i := by unfold Meter.b at hk; omega
  have l : fast r * dep k ≤ (n : ℝ) + m.shoulder i + 1 := by
    exact (Int.lt_floor_add_one _).le.trans (add_le_add_left (by exact_mod_cast w) _)
  have g : (1 : ℝ) ≤ fast r * k.1.η * r.Q := by linarith [(pace_fast r).margin k.1]
  have : (k.2 : ℝ) ≤ fast r * dep k * r.Q := by
    unfold dep
    nlinarith [show 0 ≤ (k.2 : ℝ) by positivity]
  exact_mod_cast this.trans_lt ((mul_le_mul_of_nonneg_right l (by positivity)).trans_lt hN)

lemma whole (f : Froth r A) (B : Bulb T R M L) (pc : ∀ i, PCompact p (M i : P.RAb))
    (i n) : PCompact p (B.K i n) := by
  refine ((f.atom ..).biprod (f.atom ..)).biprod ?_
  cases n
  · exact pc i
  · unfold Crate.single
    exact (pc i).of_epi 0 ((pc i).separated.of_mono 0)

end Froth

lemma Bulb.Ktf (B : Bulb T R M L) (i n) : TF p (B.K i n) := by
  let R := B.wetCrate i
  let u : B.K i n ⟶ B.ED.X i := R.lift (fun k =>
    if e : n = k then eqToHom (congrArg (B.K i) e) else 0)
  have eu : u ≫ R.pr n = 𝟙 _ := by simp [u]
  have := mono_of_mono_fac eu
  have := B.rat_vase i
  exact (show TF p (B.vase.X i) from inferInstanceAs (Mono _)).of_mono (u ≫ (B.trunk i).arrow)

end BSD.P4.Canister

end OAI.NumberTheory.BirchSwinnertonDyer
