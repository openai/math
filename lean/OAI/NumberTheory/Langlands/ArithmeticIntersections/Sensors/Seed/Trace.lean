module

import OAI.NumberTheory.Langlands.EN.ReadLine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Hear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Square
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EntropyTensorBasic
public import OAI.NumberTheory.Langlands.EN.DispAlg
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Comparing local readings by prediction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open LatticeModifications ArithmeticShtukas.Pulse Fr Fold Meters
open _root_.Filter

variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}
variable {W : WorldF F} (d : Seed W) {t : ℝ}

namespace Seed

variable [Good d] [Standard W] [EchoKit] [PredictionResults]
variable {x : State (W.loc w) A} {m : ℕ}

lemma predict (h : Witness w y I b) (ht : 0 ≤ t)
    (r : Ready w.p.val I t m) (low : LowAll x 0)
    {z : A → 𝓞 F}
    (emit : Emit (Dig _ m) (textMap h.split m z) x (d.raw w m I t)) :
    dist x (d.ray h.split y I t) ^ 2 ≤
      dist x 0 ^ 2 - t^2 * I.len + t^2 * (4 * ent (y - z)) := by
  rw [← d.raw_size ht r h.len]
  refine le_trans (predict_heard (z := mark h.split m z) ht low
    (d.raw_caps ht r).high (d.raw_even ht r) (d.hears h ht r) emit) ?_
  have e : mark h.split m y - mark h.split m z = mark h.split m (y - z) :=
    funext fun i => (map_sub (listenAt h.split m) (y i) (z i)).symm
  rw [e]
  gcongr
  exact (FinLaw.unif A).entropy_comp_le (y-z) (listenAt h.split m)

lemma detect (h : Witness w y I b) (ht : 0 ≤ t)
    (r : Ready w.p.val I t m) (low : LowAll x 0) (size : dist x 0 ^ 2 = t^2 * I.len)
    (emit : Emit (Dig _ m) (textMap h.split m y) x (d.raw w m I t)) :
    d.ray h.split y I t = x := by
  have p := d.predict h ht r low emit
  rw [size, sub_self, sub_self, show ent (0 : A → 𝓞 F) = 0 from ent_const _] at p
  exact (dist_eq_zero.mp (by nlinarith : dist x (d.ray h.split y I t) = 0)).symm

lemma relabel (h : Witness w y I b) (ht : 0 ≤ t) (e : Gate A C) :
    d.ray h.split (y ∘ e.symm) I t = push e (d.ray h.split y I t) := by
  obtain ⟨m,r⟩ := (Fold.eventually w.p.val I t).exists
  refine d.detect (h.gate _) ht r ((d.low_ray h ht).push e) ?_ ?_
  · rw [dist_push_zero, d.size_ray h ht]
  · rw [emit_push_iff]
    convert d.emits h ht r using 1
    ext i
    change listenAt _ _ (y (e.symm (e i))) = _
    rw [e.symm_apply_apply]; rfl

lemma ray_mul (h : Witness w y I b) (ht : 0 ≤ t)
    {a : 𝓞 F} (ha : ‖emb h.split a‖ = 1) :
    d.ray h.split (fun i => a * y i) I t = d.ray h.split y I t := by
  obtain ⟨_,r⟩ := (Fold.eventually w.p I t).exists
  exact d.detect (h.mul ha) ht r (d.low_ray h ht) (d.size_ray h ht)
    (d.sends_mul h ht r r le_rfl _)

lemma duplicate (h : Witness w y I b) (ht : 0 ≤ t) (C : Letter) :
    d.ray h.split (fun i : A.prod C => y i.1) I t =
      d.ray h.split y I t ⊗ₑ 0 := by
  obtain ⟨_,r⟩ := (Fold.eventually w.p I t).exists
  exact d.detect (h.comp Equip.prod_fst) ht r
    ((d.low_ray h ht).tens (lowAll_zero _ _))
    (by rw [dist_tens_zero_sq, d.size_ray h ht]; simp)
    ((emit_fst_iff _ _ _ _ _).mpr (d.emits h ht r))

omit [PredictionResults] [Standard W] in
lemma raw_anchor (ht : 0 ≤ t) (r : Ready w.p.val I t m)
    (f : Map C (Dig _ m).lab) :
    Emit (Dig _ m) f (anchor (W.loc w) C t) (d.raw w m I t) :=
  (lowAll_anchor _ _ t _ f).emit_of (d.raw_caps ht r).high le_rfl

lemma ray_digit {n : ℕ} {z : A.prod C → 𝓞 F}
    (h : Witness w z J b) (read : ReadsDigit h.split y z n) (c : Nat.card C = w.q ^ n)
    (hl : 0 ≤ I.len) (lo : J.lo = I.lo) (hi : J.hi = I.hi + n * log w.q)
    (ht : 0 ≤ t) (lt : t ≤ log w.q * exp I.hi) :
    d.ray h.split z J t = d.ray h.split y I t ⊗ₑ anchor (W.loc w) C t := by
  have e : J.len = I.len + n * log w.q := by unfold Band.len; rw [hi,lo]; ring
  have l := h.down read c hl e
  obtain ⟨m,r,s⟩ := ((Fold.eventually w.p I t).and (Fold.eventually w.p J t)).exists
  refine d.detect h ht s ((d.low_ray l ht).tens ((lowAll_anchor _ _ _).mono ht)) ?_ ?_
  · rw [dist_tens_zero_sq, d.size_ray l ht, dist_anchor_zero_sq, Standard.loc_rate, c, e]
    rw [Nat.cast_pow, log_pow, mul_add]
  · obtain ⟨u,v,p⟩ := read.decode m
    rw [h.split.q_eq_p] at hi lt
    have g := Fold.lag w.p hl n lo hi lt
    convert (d.sends l ht r s g u).row (d.raw_anchor ht s (sender _ v)) using 1
    ext ⟨i,j⟩; exact p i j

omit [Good d] [EchoKit] [PredictionResults] [Standard W] in
lemma row_text {w : FinPlace F} (hs : w.Split) (m) (y : A → 𝓞 F) (z : C → 𝓞 F) :
    textMap hs m (pad y z) =
      valueRow (Dig _ m) (textMap hs m y) (textMap hs m z) := by
  ext i; exact map_add (listenAt hs m) (y i.1) (z i.2)

lemma pad_bound (h : Witness w y I b) (ht : 0 ≤ t) (z : C → 𝓞 F) :
    dist (d.ray h.split y I t ⊗ₑ anchor (W.loc w) C t)
      (d.ray h.split (pad y z) I t)^2 ≤ t^2 * log (Nat.card C) := by
  obtain ⟨_,r⟩ := (Fold.eventually w.p I t).exists
  have p := d.predict (h.pad z) ht r
    ((d.low_ray h ht).tens ((lowAll_anchor _ C _).mono ht))
    (z := pad y z)
    (by rw [row_text]; exact (d.emits h ht r).row (d.raw_anchor ht r _))
  refine p.trans ?_
  rw [dist_tens_zero_sq, d.size_ray h ht, dist_anchor_zero_sq, Standard.loc_rate,
    sub_self, show ent (0 : A.prod C → 𝓞 F) = 0 from ent_const _]
  exact le_of_eq (by ring)

omit [EchoKit] [PredictionResults] in
private lemma perm_pad (h : Witness w y I b) (z : C → 𝓞 F) :
    ∃ e : Gate (A.prod C) (A.prod C),
      (∀ i, (e i).2 = i.2) ∧
      ∀ i, mark h.split b (pad y z) (e i) = mark h.split b y i.1 := by
  obtain ⟨S,g,hg⟩ := h.equip
  let f (j : C) : Equiv.Perm A :=
    g.trans ((Equiv.prodCongr (Equiv.addRight (-mark h.split b z j)) (Equiv.refl S)).trans
      g.symm)
  refine ⟨⟨⟨fun i => (f i.2 i.1, i.2), fun i => ((f i.2).symm i.1,i.2), by intro; simp,
    by intro; simp⟩,trivial⟩,fun _ => rfl,fun i => ?_⟩
  refine (map_add (listenAt h.split b) (y (f i.2 i.1)) (z i.2)).trans ?_
  change mark h.split b y (f i.2 i.1) + mark h.split b z i.2 = _
  change ∀ a, mark h.split b y a = _ at hg
  rw [hg,hg]
  simp [f]

lemma pad_early (h : Witness w y I b) (ht : 0 ≤ t) (s : Ready w.p.val I t b)
    (z : C → 𝓞 F) :
    dist (d.ray h.split (pad y z) I t) (0 ⊗ₑ anchor (W.loc w) C t)^2 =
      t^2 * (I.len + log (Nat.card C)) := by
  obtain ⟨e,ec,em⟩ := perm_pad h z
  have a : d.ray h.split (pad y z) I t = push e (d.ray h.split y I t ⊗ₑ 0) := by
    refine d.detect (h.pad z) ht s
      (((d.low_ray h ht).tens (lowAll_zero _ _)).push _) ?_ ?_
    · rw [dist_push_zero,dist_tens_zero_sq,d.size_ray h ht]; simp
    · rw [emit_push_iff]
      convert (emit_fst_iff _ _ _ _ (0 : State (W.loc w) C)).mpr (d.emits h ht s) using 1
      ext i; exact em i
  have p := push_readLine (W.loc w) e (.snd ..) (.snd ..) (fun i j => by
    change i.2 = j.2 ↔ (e i).2 = (e j).2; rw [ec,ec]) ht
  rw [readLine_snd] at p
  rw [a, ← p, dist_push, dist_tens_sq, dist_comm 0 (anchor ..), d.size_ray h ht,
    dist_anchor_zero_sq, Standard.loc_rate, mul_add]

end Seed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
