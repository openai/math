module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord.Repertoire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Stroke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CartierVp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockHand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockWeights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse.Radical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rational

/-!
# Adjacent Kummer classes and the central bracket

An impulse that vanishes on the Tate line and on the Tate module
induces a map from rational points to the Tate module, by differentiating
Kummer classes. We compute the bracket of two such impulses on the marked
period realization, in terms of this map (`Echo.bracket`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord
open P5.Raw P6.Higher Common AV CategoryTheory Module
open scoped Dyadic TensorProduct

open Impulse
variable (A : AV ℚ) [A.BlochSetup] (f : A.Hom A.dual)
local notation "D" => ℚ_[little]

private lemma chord [IsIso f] (i : Fin A.rank)
    (he : A.blochQ i = f.onPts ℚ (A.blochP i)) :
    ∃ (e : Module.Dual ℂ (W A)), ∃ z,
      (∀ j, e (tor A j) = if j = i then 1 else 0) ∧
      A.IsKummer little (A.blochMult • A.blochP i) z ∧
      ∀ g w, cycC g * e (ρW A g⁻¹ w) =
        e w + strum A f (pack A (z g)) (proj A w) := by
  obtain ⟨e, τ, hk, ht, hg⟩ := A.bloch_t_column A.classG little i
  let z g := (inv f).onTp little (τ g)
  let e' := e.baseChange D
  let e'' := e'.baseChange ℂ
  refine ⟨tateBasis.symm.toLinearMap ∘ₗ e'', z, ?_, ?_, ?_⟩
  · intro j
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, tor, tateBasis_apply,
      GS.onVpC_tmul, GS.onVp_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      torG, GS.onTp_comp, LinearMap.comp_apply, ht, ← LinearMap.comp_apply, ← GS.onTp_comp]
    by_cases h : j = i
    · subst j
      rw [_root_.ite_eq_left rfl, GS.piι_π_same, GS.onTp_id, tateBasis_apply]
      rfl
    · rw [_root_.ite_eq_right h, GS.piι_π_ne _ h, GS.onTp_zero]
      simp
  · have eq : (inv f).onPts ℚ (A.blochQ i) = A.blochP i := by
      rw [he]
      exact congr($(IsIso.hom_inv_id f).onPts ℚ (A.blochP i))
    have h := hk.map (inv f)
    rwa [classG_apply, map_nsmul, eq] at h
  · intro g w
    have k : f.onVpC little (pack A (z g)) =
        (1 : ℂ) ⊗ₜ ((1 : D) ⊗ₜ[ℤ_[little]] τ g) := by
      have e : f.onTp little (z g) = τ g := by
        unfold z
        rw [← LinearMap.comp_apply, ← GS.onTp_comp, IsIso.inv_hom_id, GS.onTp_id]
        rfl
      rw [← e]
      rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, strum_apply, k,
      ← smul_eq_mul, ← map_smul, ← rhoGm, ← map_add]
    refine congrArg _ ?_
    induction w using _root_.TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, h, h']; exact add_add_add_comm ..
    | tmul _ v =>
      rw [ρW, GS.ρVC_tmul, LinearMap.baseChange_tmul, GS.ρVC_tmul,
        LinearMap.baseChange_tmul, proj, GS.onVpC_tmul, weilVC_tmul_tmul, one_mul,
        ← TensorProduct.tmul_add]
      refine congrArg _ ?_
      induction v using _root_.TensorProduct.inductionOn with
      | add _ _ h h' => simp only [map_add, h, h']; exact add_add_add_comm ..
      | tmul =>
        rw [GS.ρV_tmul, LinearMap.baseChange_tmul, GS.ρV_tmul, hg,
          LinearMap.baseChange_tmul, GS.onVp_tmul, weilV_tmul_tmul, one_mul, TensorProduct.tmul_add]

/-- An impulse gives an infinitesimal Kummer translation. -/
structure Echo (t : Impulse) (b : Notes A →ₗ[ℂ] V A) : Prop where
  silent : kick (ρV A) t = 0
  cyclo : t.apply cycC = 0
  hears : ∀ {x z}, A.IsKummer little x z → b (note A x) = t.tap (fun g => pack A (z g))

variable {A} {t s : Impulse} {b c : Notes A →ₗ[ℂ] V A}

namespace Echo

private lemma proj_kick (ht : Echo A t b) (w : W A) :
    proj A (kick (ρW A) t w) = 0 := by
  rw [t.intertwine _ _ _ (Filter.Eventually.of_forall (proj_rhoW A)), ht.silent]
  rfl

private lemma into_kick (t : Impulse) (w : W A) :
    into A (kick (ρW A) t w) = kick (ρU A) t (into A w) :=
  t.intertwine _ _ _ (Filter.Eventually.of_forall (into_rhoW A)) w

omit [A.BlochSetup] in
private lemma note_nsmul (n : ℕ) (x : A.pts ℚ) :
    note A (n • x) = n • note A x :=
  map_nsmul (TensorProduct.mk ℤ ℂ _ 1) _ _

private lemma to_slot (ht : Echo A t b) (i : Fin A.rank) :
    ∃ w, into A w = kick (ρU A) t (column A (.inr i)) ∧
      proj A w = (2 : ℂ) • b (note A (A.blochP i)) := by
  obtain ⟨z, hz, e⟩ := column_kummer A i
  choose w hw hp using e
  refine ⟨t.tap w, ?_, ?_⟩
  · let u := column A (.inr i)
    have h : (fun g => into A (w g)) = (fun g => ρU A g u) - fun _ => u := funext hw
    rw [map_tap, h, map_sub, tap_const, sub_zero, tap_orbit]
  · rw [map_tap, show (fun g => proj A (w g)) = (fun g => pack A (z g)) from funext hp,
      ← ht.hears hz, note_nsmul, map_nsmul, two_smul, two_smul]

private lemma local_rep {M : Type} [AddCommGroup M] [Module ℂ M]
    (r : Representation ℂ (GalAbs ℚ) M) : LocalRep r :=
  ⟨map_one _, Filter.Eventually.of_forall fun _ => map_mul ..⟩

private lemma cyc_pulses : Pulses cycC := by
  let r : Representation ℂ (GalAbs ℚ) ℂ := (algebraMap ℂ _).toMonoidHom.comp cycC
  have h : ⇑cycC = (fun g => (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (r g 1)) := by
    ext g
    exact (mul_one (cycC g)).symm
  rw [h]
  exact (local_rep r).pulses ..

variable [IsIso f]
  (he : ∀ i, A.blochQ i = f.onPts ℚ (A.blochP i))
include he

private lemma to_tor (ht : Echo A t b) (w : W A) :
    kick (ρW A) t w =
      ∑ i, (-(A.blochMult : ℂ) *
        strum A f (b (note A (A.blochP i))) (proj A w)) • tor A i := by
  have mem : kick (ρW A) t w ∈ (proj A).ker := ht.proj_kick w
  rw [ker_proj, Submodule.mem_span_range_iff_exists_fun] at mem
  obtain ⟨c, hc⟩ := mem
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e, z, hz, hk, h⟩ := chord A f i (he i)
  have l := t.product cyc_pulses ((local_rep (ρW A)).pulses_inv e w)
  rw [funext (fun g => h g w), t.plus, t.const, map_one, t.apply_inv (local_rep _),
    ht.cyclo, mul_zero, add_zero, one_mul, zero_add] at l
  have a := (t.row_tap ((strum A f).flip (proj A w)) (fun g => pack A (z g))).trans l
  rw [← ht.hears hk, note_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, LinearMap.flip_apply, ← hc] at a
  simp [hz] at a
  rw [neg_mul, a, neg_neg]

private lemma twice (ht : Echo A t b) (hs : Echo A s c) (u : U A) :
    kick (ρU A) t (kick (ρU A) s u) =
      ∑ j, ∑ i, (-2 * A.blochMult *
        strum A f (b (note A (A.blochP j))) (c (note A (A.blochP i)))) •
        slot A u i • into A (tor A j) := by
  let r := slot A u
  have lift : ∃ w, u = into A w + ∑ i, r i • column A (.inr i) := by
    suffices h : slot A (u - ∑ i, r i • column A (.inr i)) = 0 by
      obtain ⟨w, hw⟩ := (into_slot A _).mp h
      exact ⟨w, sub_eq_iff_eq_add.mp hw.symm⟩
    simp [slot_column_inr]; ext i; simp [r, Finset.sum_apply, Pi.single_apply]
  obtain ⟨w, e⟩ := lift
  have zero : kick (ρU A) t (kick (ρU A) s (into A w)) = 0 := by
    rw [← into_kick, ← into_kick, ht.to_tor f he, hs.proj_kick]
    simp
  nth_rw 1 [e]
  rw [map_add, map_add, zero, zero_add, map_sum, map_sum, Finset.sum_comm (f := fun j i =>
    (-2 * A.blochMult *
        strum A f (b (note A (A.blochP j))) (c (note A (A.blochP i)))) •
        slot A u i • into A (tor A j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨v, hv, h⟩ := hs.to_slot i
  rw [map_smul, map_smul, ← hv, ← into_kick, ht.to_tor f he, h, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, ← mul_smul, ← mul_smul]
  simp only [r]
  congr 1
  ring

lemma bracket (hf : IsPolarization f)
    (ht : Echo A t b) (hs : Echo A s c) (u : U A) :
    kick (ρU A) (t.bracket s) u =
      ∑ j, ∑ i, (-2 * A.blochMult *
        (strum A f (b (note A (A.blochP j))) (c (note A (A.blochP i))) +
         strum A f (b (note A (A.blochP i))) (c (note A (A.blochP j))))) •
        slot A u i • into A (tor A j) := by
  rw [kick_bracket _ _ (local_rep _), ht.twice f he hs, hs.twice f he ht]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [strum_skew A f hf (c _), mul_neg, neg_smul, sub_neg_eq_add, mul_add, add_smul]

end Echo

omit [A.BlochSetup]
variable {ι : Type} (X : ι → AV ℚ)

lemma grab (A : AV ℚ) (x : A.pts ℚ) : ∃ z, A.IsKummer little x z := by
  obtain ⟨_, h⟩ := A.exists_isKummer little x
  exact ⟨_, h⟩

lemma pack_cocycle {x z} (h : A.IsKummer little x z) (g k) :
    pack A (z (g*k)) = pack A (z g) + ρV A g (pack A (z k)) := by
  rw [← pack_rho, ← map_add]
  refine congrArg _ (Tate.ext fun n => ?_)
  obtain ⟨_, _, _, e⟩ := h
  rw [Tate.add_apply, GS.ρT_apply_apply, e, e, e, smul_sub, mul_smul]
  abel

/-- Impulses vanishing on pure Tate modules in the family, and on the Tate line. -/
def muted : Submodule ℂ Impulse where
  carrier := { t | (∀ i, kick (ρV (X i)) t = 0) ∧ t.apply cycC = 0 }
  zero_mem' := ⟨fun _ => map_zero _, rfl⟩
  add_mem' {t s} h k := by
    refine ⟨fun i => by rw [map_add, h.1, k.1, zero_add], ?_⟩
    exact add_eq_zero_iff_eq_neg.mpr (h.2.trans (by rw [k.2, neg_zero]))
  smul_mem' a t h := by
    refine ⟨fun i => by rw [map_smul, h.1, smul_zero], ?_⟩
    exact smul_eq_zero_of_right a h.2

private lemma sound (hs : kick (ρV A) t = 0)
    {x z w} (h : A.IsKummer little x z) (k : A.IsKummer little x w) :
    t.tap (fun g => pack A (z g)) = t.tap (fun g => pack A (w g)) := by
  obtain ⟨u, e⟩ := (h.sub k).coboundary_iff.mpr (by simp)
  rw [← sub_eq_zero, ← map_sub]
  have d : (fun g => pack A (z g)) - (fun g => pack A (w g)) =
      (fun g => ρV A g (pack A u)) - fun _ => pack A u := by
    funext g
    rw [Pi.sub_apply, ← map_sub, ← Pi.sub_apply, e, map_sub, pack_rho]
    rfl
  rw [d, map_sub, tap_const, tap_orbit, hs, LinearMap.zero_apply, sub_zero]

private lemma exists_music (i : ι) :
    ∃ r : muted X →ₗ[ℂ] Notes (X i) →ₗ[ℂ] V (X i),
      ∀ t : muted X, Echo (X i) t.val (r t) := by
  choose z hz using grab (X i)
  let r (x) : muted X →ₗ[ℂ] V (X i) :=
    tap.flip (fun g => pack (X i) (z x g)) ∘ₗ (muted X).subtype
  have spec (t : muted X) {x w} (h : (X i).IsKummer little x w) :
      r x t = t.val.tap (fun g => pack (X i) (w g)) :=
    sound (t.property.1 i) (hz _) h
  have add (x y) : r (x+y) = r x + r y := by
    refine LinearMap.ext fun t => ?_
    rw [spec t ((hz x).add (hz y)), LinearMap.add_apply, spec t (hz x), spec t (hz y), ← map_add]
    refine congrArg _ (funext fun _ => map_add ..)
  let r' := (AddMonoidHom.mk' r add).toIntLinearMap
  refine ⟨(r'.liftBaseChange ℂ).flip, fun t =>
    ⟨t.property.1 i, t.property.2, fun {_ _} h => ?_⟩⟩
  rw [LinearMap.flip_apply, note, LinearMap.liftBaseChange_tmul, one_smul]
  exact spec t h

@[no_expose] def music (i : ι) : muted X →ₗ[ℂ] Notes (X i) →ₗ[ℂ] V (X i) :=
  (exists_music X i).choose

lemma echo (i : ι) (t : muted X) : Echo (X i) t.val (music X i t) :=
  (exists_music X i).choose_spec t

@[elab_as_elim] lemma notes_induction {motive : Notes A → Prop} (x : Notes A)
    (single : ∀ y, motive (note A y))
    (smul : ∀ (c : ℂ) x, motive x → motive (c • x))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add => apply add <;> assumption
  | tmul c y => simpa [note, TensorProduct.smul_tmul'] using smul c _ (single y)

lemma Echo.natural (ht : Echo A t b) (u : A.Hom A) (x : Notes A) :
    b (key A u x) = u.onVpC little (b x) := by
  induction x using notes_induction with
  | smul | add => simp [*]
  | single y =>
    obtain ⟨z, hz⟩ := grab A y
    change b (note A (u.onPts ℚ y)) = _
    rw [ht.hears (hz.map u), ht.hears hz, map_tap]
    rfl

lemma transpose (g) (t : muted X) :
    ∃ s, ∀ i x, music X i s x = ρV (X i) g (music X i t x) := by
  have hm : t.val.turn g ∈ muted X := by
    constructor
    · intro i
      refine LinearMap.ext fun _ => ?_
      rw [kick_turn _ _ (H := ⊤) (Filter.Eventually.of_forall (fun _ => trivial))
        ⟨map_one _, fun _ _ _ _ => map_mul _ _ _⟩ trivial, t.property.1 i]
      simp
    · refine Eq.trans ?_ t.property.2
      change t.val.apply (fun h => cycC (g*h*g⁻¹)) = _
      refine congrArg _ (funext fun h => ?_)
      rw [map_mul, map_mul, mul_comm _ (cycC h), mul_assoc, ← map_mul, mul_inv_cancel,
        map_one, mul_one]
  refine ⟨⟨_, hm⟩, fun i x => ?_⟩
  induction x using notes_induction with
  | smul | add => simp [*]
  | single y =>
    obtain ⟨z, hz⟩ := grab (X i) y
    rw [(echo ..).hears hz, (echo ..).hears hz]
    change (t.val.turn g).tap _ = _
    rw [tap_cocycle _ _ _ (pack_cocycle hz), hm.1 i, LinearMap.zero_apply, sub_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord
