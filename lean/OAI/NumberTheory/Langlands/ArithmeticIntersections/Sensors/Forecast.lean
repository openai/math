module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Install
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Prediction: dither the sources
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open LatticeModifications ArithmeticShtukas.Pulse Fr Fold Meters
open _root_.Filter
variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}
variable {W : WorldF F} {d : Seed W} {t : ℝ}

lemma exists_uniform (σ : w.Split) (b : ℕ) :
    ∃ (C : Letter) (u : C → 𝓞 F), UniformMod u w b := by
  choose u hu using listen_onto σ b
  refine ⟨(Dig w.p.val b).lab, u, (listen_equip σ).mp ?_⟩
  have e : listenAt σ b ∘ u = id := funext hu
  rw [e]
  exact Equip.equiv (Equiv.refl _)

lemma Witness.prepend (h : Witness w y I b) (z : C → 𝓞 F) :
    Witness w (Sensors.pad z y) I b :=
  ⟨h.split, h.len, h.cover, h.even.add' z⟩

lemma exists_witness (σ : w.Split) (hi : 0 ≤ I.len) :
    ∃ (C : Letter) (u : C → 𝓞 F) (b : ℕ), Witness w u I b := by
  obtain ⟨b,hb⟩ := exists_nat_gt (I.len / log w.q)
  obtain ⟨C,u,h⟩ := exists_uniform σ b
  exact ⟨C,u,b,σ,hi,(div_le_iff₀ (log_pos (by exact_mod_cast w.one_lt_q))).mp hb.le,h⟩

namespace Seed

private structure Shift (d : Seed W) (σ : w.Split) (I : Band)
    (x : State W.gen A) (z : A → 𝓞 F)
    (X : State W.gen (A.prod C)) (u : C → 𝓞 F) : Prop where
  size : dist X 0 ^ 2 = dist x 0 ^ 2
  back : coneAdd X (0 ⊗ₑ anchor W.gen C 1) = x ⊗ₑ anchor W.gen C 1
  low {t : ℝ} : 0 < t → LowAll (flow w t X) 0
  send {t : ℝ} : 0 < t → ∀ᶠ n in atTop,
    Emit (Dig _ n) (textMap σ n (pad z u)) (flow w t X) (d.raw w n I t)

variable [Standard W]
  {A' C' : Letter} {x : State W.gen A} {z : A → 𝓞 F}

private lemma Shift.pair {σ : w.Split} {x' : State W.gen A'} {z' : A' → 𝓞 F}
    {u : C → 𝓞 F} {u' : C' → 𝓞 F} {X X'}
    (h : d.Shift σ I x z X u) (g : d.Shift σ I x' z' X' u') :
    d.Shift σ I (x ⊗ₑ x') (pad z z')
      (push (.shuffle ..) (X ⊗ₑ X')) (pad u u') where
  size := by rw [dist_push_zero, dist_tens_zero_sq, dist_tens_zero_sq, h.size, g.size]
  back := by
    rw [anchor_prod, ← zero_tens_zero W.gen A A', ← push_shuffle, ← push_coneAdd,
        coneAdd_tens, h.back, g.back, push_shuffle]
  low ht := by
    rw [flow_push, flow_tens]
    exact ((h.low ht).tens (g.low ht)).push _
  send {t} ht := by
    filter_upwards [h.send ht, g.send ht] with n a b
    rw [flow_push, flow_tens, emit_push_iff]
    have e := a.row b
    rw [← row_text] at e
    convert e using 1
    ext i
    apply congrArg (listenAt σ n)
    exact add_add_add_comm _ _ _ _

variable [Recognizable W] [EchoKit] [Good d] [PredictionResults]
  {Q : Query W} (k : Installed d Q)
include k

private lemma shift_source (σ : w.Split) (h : Q.Source I x z) :
    ∃ (C : Letter) (u : C → 𝓞 F), ∃ X, d.Shift σ I x z X u := by
  induction h with
  | empty A =>
    refine ⟨A,0,0, ?_, by simp, ?_, ?_⟩
    · simp
    · intro t ht; rw [flow_zero]; exact lowAll_zero _ _
    intro t ht
    filter_upwards with n
    have e : textMap σ n (pad (A := A) (C := A) 0 0) =
        .const _ _ (0 : Dig _ n) := by
      ext i
      change listenAt σ n (0 + 0) = 0
      simp
    rw [e]
    exact emit_zero ..
  | pair _ _ a b =>
    obtain ⟨_,_,_,a⟩ := a
    obtain ⟨_,_,_,b⟩ := b
    exact ⟨_,_,_,a.pair b⟩
  | @query A y J l le a =>
    obtain ⟨C,u,b,g⟩ := exists_witness σ l.len
    have h := g.prepend y
    refine ⟨C,(fun c => a * u c),_,?_,k.pad_rule l u,?_,?_⟩
    · rw [(k h.lit).size h.lit, (k l).size l]
    · intro t ht; rw [k h.lit h ht]; exact d.low_ray h ht.le
    intro t ht
    have e : pad (fun i => a * y i) (fun c => a * u c) = fun p => a * pad y u p :=
      funext fun _ => (mul_add ..).symm
    filter_upwards [Fold.eventually w.p.val J t, Fold.eventually w.p.val I t] with n r s
    rw [e, k h.lit h ht]
    exact d.sends_mul h ht.le r s le a

lemma source_predict (l : Lit y I) (s : Q.Source I x z) :
    I.len - 2 * ent (y - z) ≤ pairing x (Q.q y I) := by
  obtain ⟨w,b,h⟩ := l
  obtain ⟨C,u,X,g⟩ := shift_source k h.split s
  have h' := h.pad u
  have a : dist X (Q.q (pad y u) I) ^ 2 ≤
      dist x 0 ^ 2 - I.len + 4 * ent (y - z) := by
    apply recognize_le w
    intro t ht
    obtain ⟨n,r,e⟩ := ((Fold.eventually w.p.val I t).and (g.send ht)).exists
    rw [k h'.lit h' ht]
    apply (d.predict h' ht.le r (g.low ht) e).trans
    have du : pad y u - pad z u = (y-z) ∘ (Piece.fst A C) :=
      funext fun _ => add_sub_add_right_eq_sub ..
    rw [flow_speed _ ht.le, du, ent_comp, g.size]
    exact le_of_eq (by ring)
  have dxy : dist x (Q.q y I) ≤ dist X (Q.q (pad y u) I) := by
    rw [← dist_tens_tens_right x _ (anchor W.gen C 1), ← g.back, ← k.pad_rule h.lit u]
    exact (dist_coneAdd_le ..).trans (by simp)
  rw [pairing, (k h.lit).size h.lit]
  linarith [(pow_le_pow_left₀ dist_nonneg dxy 2).trans a]

lemma queryLaws : Q.Laws where
  low l := (k l).low l
  relabel e l := k.relabel l e
  duplicate C l := k.duplicate l C
  unit u l := k.unit l u
  size l := (k l).size l
  lon l := (k l).lon l
  nested l l' := (k l).nested (k l') l.len l'
  predict := source_predict k
  pad z l := k.pad_rule l z
  early := k.early
  digit := k.digit

end Seed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
