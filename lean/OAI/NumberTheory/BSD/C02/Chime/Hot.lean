module

public import OAI.NumberTheory.BSD.C02.Chime.API
public import OAI.NumberTheory.BSD.C02.Chime.Echo
import OAI.NumberTheory.BSD.C02.Chime.Plate
import OAI.NumberTheory.BSD.C02.Chime.Spread

/-!
# The hot encoding API
-/

noncomputable section
open OAI.NumberTheory.RankCircuits (Cp Band Sensor Scene)
open OAI.NumberTheory.RankCircuits.Aero
open Filter NumberField

namespace OAI.NumberTheory.BSD.C02.Chime

open Bell Mill

section
variable {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p)
variable {α β : Type} [Finite α]

local notation "Tab" => Config (Objects.cash K) scene K

lemma enc_mints (x : Tab α) :
    Mints (enc v x) (fun t P => P.counter.basket v t x) := by
  induction x using Config.induction_on with
  | zero => simp only [map_zero,enc_zero]; exact Mints.one
  | add x y h k => simp only [map_add, enc_add]; exact h.mul k
  | record => simp only [Counter.basket_record,enc_record]; exact Mints.record ..
  | mask =>
    rw [Config.mask,enc_sensor]
    exact Mints.byDev fun t P => (P.counter.basket_sensor ..).symm
  | matrix =>
    rw [Config.matrix,enc_invoice]
    exact Mints.byDev fun t P => (P.counter.basket_invoice ..).symm

lemma enc_plate {x : Tab α} {d} (h : ∀ t, Plate v t x (d t)) :
    enc v x = mk p d :=
  (enc_mints v x).eq (.dev ..) (.of_forall fun t P => (h t P.counter).symm)

public lemma enc_settle (x : Tab α) : enc v x = mk p (settle v x) :=
  enc_plate v fun t => Plate.settle v t x

lemma mask_zero (b : Band) (f : α → 𝓞 K) (c) :
    enc v (Config.mask b f c 0) = record p f (scene.core c) := by
  have m := enc_mints v (Config.mask b f c 0)
  have n := Mints.record p f (scene.core c)
  cases isEmpty_or_nonempty α
  · exact m.eq n (.of_forall fun _ P => P.counter.items_eq ..)
  refine le_antisymm (m.le n (.of_forall fun _ P => P.counter.mask_le ..))
    ((n.le_iff m).mpr fun ε he => ?_)
  exact (Counter.mask_recover v b f c (fun x => Real.log ‖x‖) he).mono
    fun _ h P => h _ P.log_v

lemma basket_mix {x y z : Tab α} {u} (hu : u ∈ Set.Icc 0 1) (h : Config.Mix u x y z) :
    Mix u (enc v x) (enc v y) (enc v z) := by
  choose a b c hx hy hz hm using fun t => plate_mix v t hu h
  rw [enc_plate v hx,enc_plate v hy,enc_plate v hz]
  exact .of (.of_forall hm)

lemma basket_shift (d) (x : Tab α) :
    enc v (Config.shift d x) = slide (Scene.xy d 0) (enc v x) := by
  choose a hx hy using fun t => plate_shift v t d x
  rw [enc_plate v hx]
  exact enc_plate v hy

lemma enc_absorbs {x : Tab α} {p' : Site} {f : α → β} (h : x.Holds p' f) :
    (enc v x).Absorbs (record p f p') :=
  ((enc_mints ..).mul (.record ..)).le (enc_mints ..)
    (.of_forall fun t P => (P.counter.basket_held v t h).eq.le)

lemma good_enc {x : Tab α} (hx : x.Good) :
    1 ≤ enc v x ∧ (enc v x).Upper := by
  obtain ⟨b,h⟩ := Counter.bounds v hx
  exact ⟨Mints.one.le (enc_mints ..) (h.mono fun _ ht P => (ht P.counter).1),
    b, (enc_mints ..).le ((Mints.record ..).mul (.cash _))
      (h.mono fun _ ht P => (ht P.counter).2)⟩

lemma valid_enc {x : Tab α} (hx : x.Valid) : (enc v x).Safe := by
  classical
  obtain ⟨lo,hi⟩ := good_enc v hx.good
  let I := {r // r ∈ x.records}
  let : Fintype I := by unfold I; infer_instance
  let f (i : I) := Quotient.mk i.val.eqv
  have h (i : I) : x.Holds i.val.site (f i) :=
    fun _ _ k => Quotient.sound (k _ i.property rfl)
  have g : (enc v x).Absorbs (∏ i : I, record p (f i) i.val.site) :=
    .prod fun i _ => enc_absorbs v (h i)
  refine ⟨(Pays.of_le ((le_mul_of_one_le_left' lo).trans g.le)).trans ?_,hi⟩
  have m (i : I) : Pays (record p (f i) i.val.site) (record p (f i) 0) :=
    ⟨_, Inquire.record_move _ _ _ _⟩
  refine (Pays.prod (fun i _ => m i)).trans (.of_le ?_)
  rw [← record_pi]
  exact record_le _ _ (fun _ _ e => hx.sep fun r hr =>
    Quotient.exact (congrFun e (⟨r,hr⟩ : I)))

end

public theorem api : API where
  bounded := Inquire.bounded
  tendsto_cost := fun M => fun hx => (Inquire.judged_dev M hx).lim
  cost_bound := fun M => fun hx hy => fun h => Inquire.cost_bound M hx hy h
  cost_pair := fun M => fun x y => Inquire.cost_pair M x y
  cost_pull := fun M => fun hx => fun e => Inquire.cost_pull M hx e
  cost_times := fun M => fun hx => fun hy => Inquire.cost_times M hx hy
  cost_pi := Inquire.cost_pi
  cost_slide := fun M => fun d => fun hx => Inquire.cost_slide M d hx
  convex := fun M => fun hx hy hz => fun ht h => Inquire.convex M hx hy hz ht h
  record_move := fun p => fun f x y => Inquire.record_move p f x y
  cancel_pi := fun h => Inquire.cancel_pi h
  enc_as_mask := fun v => fun _ hz => (enc_mints ..).eq (.mask _ (Lens.below hz))
    (.of_forall fun t P => P.counter.basket_glass v t hz)
  enc_pull := fun v => fun f x => (enc_mints ..).eq ((enc_mints v x).pull f)
    (.of_forall fun _ P => P.counter.basket_pull ..)
  enc_shift := fun v => fun c x => basket_shift v c x
  enc_mix := fun v => fun ht h => basket_mix v ht h
  one_le_enc := fun v => fun h => (good_enc v h).1
  enc_upper := fun v => fun h => (good_enc v h).2
  enc_safe := fun v => fun h => valid_enc v h
  enc_holds := fun v => fun h => enc_absorbs v h

public theorem repeats : Repeats where
  records_le := fun p => fun hr => fun hs hst => fun f => Inquire.records_le hr hs hst p f
  cost_records := fun M => fun hr => fun hs α => Inquire.cost_records hr hs M α
  enc_mask_zero := fun v => fun b f c => mask_zero v b f c

end OAI.NumberTheory.BSD.C02.Chime
