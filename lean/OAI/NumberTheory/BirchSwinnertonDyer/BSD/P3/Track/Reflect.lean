module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Readout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.OrdinaryRed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-! # Compatibility of the refining operators -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat Common.Hodge
open scoped Cut RootOrder

attribute [local irreducible] QSlot
open Daylight TopologicalSpace
variable {R : Realization} [R.World]
  {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {c : Nat.Primes} (p : Nat.Primes) {n m : ℕ}
  {B : AxBlock ℝ (Option I)} {C : AxBlock ℝ (Option J)}
  {τ : TMap (Root I) (Root J)}
  {F : boothCat R c n B ⥤ boothCat R c m C}

local notation "r[" I "]" => Atlas.rays (Option I) Seam (atlas Pole)

structure Reflects (S : Txn F τ (wall R c n B) (wall R c m C)) (a : I ↪ J) : Prop where
  extend (d) : τ.lin d = d.extend a.optionMap
  sound : S.Sound r[I] r[J] (poolTest R c n B) (poolTest R c m C)
  win : (R.windowActs c n B none).Rel (R.windowActs c m C none) S.TowerRel

namespace Reflects

theorem regular (R : Realization) [R.World] (c p : Nat.Primes) (n : ℕ)
    (B : AxBlock ℝ (Option I)) :
    QSlot.Regular (wall R c n B) [seat p R.b] :=
  R.window_regular p (c.val ^ n) B none _

variable {S : Txn F τ (wall R c n B) (wall R c m C)} {a : I ↪ J} (H : Reflects S a)
include H

theorem map_seat : τ.cut (seat p R.b) = seat p R.b := by
  apply Subtype.ext
  change τ.lin (Twist.unary _ _) = _
  rw [H.extend, Twist.extend_unary]
  rfl

theorem map_w (s : Clopens (PhasePlace p)) :
    τ.cut (w R.b s) = w R.b s := by
  apply Subtype.ext
  change τ.lin (Twist.unary _ _) = _
  rw [H.extend, Twist.extend_unary]
  rfl

theorem map_stamp (D : Root I) (i : I) (t : Stamp) :
    τ (D - (stamp i t).val) = τ D - (stamp (a i) t).val := by
  rw [τ.sub,H.extend]
  simp [stamp]

theorem slotExists : S.Descends [seat p R.b] [seat p R.b] := by
  let := H.sound.carries.left
  let := H.sound.carries.right
  have hx := (R.framem (c.val ^ n)).isPMat B
  have hy := (R.framem (c.val ^ m)).isPMat C
  exact S.descends H.sound.rays hx.toIsWeak hy.toIsWeak hx.conc_high
    (regular _ _ _ _ _) (regular _ _ _ _ _) (by simp [H.map_seat p])

abbrev ray (D) :
    F.obj ((film R c p n B).obj D) ⟶ (film R c p m C).obj (τ D) :=
  ((S.qslot (H.slotExists p)).app D).hom

@[reassoc]
theorem ray_π (D) :
    F.map ((filmπ R c p n B).app D) ≫ H.ray p D =
      (S.app D).hom ≫ (filmπ R c p m C).app (τ D) :=
  S.qslot_π (H.slotExists p) D

theorem ray_naturality {D E : Root I} (h : D ≤ E) :
    F.map ((film R c p n B).map (homOfLE h)) ≫ H.ray p E =
      H.ray p D ≫ (film R c p m C).map (homOfLE (τ.monotone h)) :=
  (S.qslot (H.slotExists p)).naturality h

theorem ray_acts (k : WindowActions.Key c) (D) :
    F.map (((acts R c n B).eval k).app D) ≫ H.ray c D =
      H.ray c D ≫ ((acts R c m C).eval k).app (τ D) := by
  rw [acts,acts, WindowActions.map_eval, WindowActions.map_eval]
  exact H.win k (regular _ _ _ _ _) (regular _ _ _ _ _) (seatLive R c c n B)
    (seatLive R c c m C) (S.natRel_π (H.slotExists c)) D

theorem ray_shade (s : Clopens (PhasePlace p)) (D) :
    ∃ u, F.map (QSlot.inc (film R c p n B) (w R.b s) D) ≫ H.ray p D =
      u ≫ QSlot.inc (film R c p m C) (w R.b s) (τ D) := by
  have hk : τ (D - (w R.b s).val) = τ D - (w R.b s).val := by
    rw [τ.sub, ← H.map_w p s]
    rfl
  refine ⟨H.ray p _ ≫ (film R c p m C).map (homOfLE hk.le), ?_⟩
  rw [QSlot.inc, QSlot.inc, H.ray_naturality, Category.assoc, ← Functor.map_comp]
  rfl

variable [F.Additive]

theorem ray_place (s : Clopens (PhasePlace p)) (D) :
    F.map ((place R c p n B s).app D) ≫ H.ray p D =
      H.ray p D ≫ (place R c p m C s).app (τ D) :=
  (((tint R c p n B s).splits D).map F).commute ((tint R c p m C s).splits _)
    (H.ray_shade p s D) (H.ray_shade p sᶜ D)

theorem ray_time (t : Set ℝ) (ht : MeasurableSet t) (D) :
    F.map ((time R c p n B t).app D) ≫ H.ray p D =
      H.ray p D ≫ (time R c p m C t).app (τ D) := by
  by_cases e : c = p
  · subst c
    rw [time_hit,time_hit]
    exact H.ray_acts (.time t) D
  rw [time_miss _ _ _ _ _ e, time_miss _ _ _ _ _ e, Events.dirac_apply _ _ ht, Events.dirac_apply _ _ ht]
  split
  · change F.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    simp
  · change F.map 0 ≫ _ = _ ≫ 0
    simp

theorem ray_tone (e : c = p) (x : SeatTone p) (D) :
    F.map ((tone R n B e x).app D) ≫ H.ray p D =
      H.ray p D ≫ (tone R m C e x).app (τ D) := by
  subst c
  change F.map ((wave R p n B x).app D) ≫ _ = _ ≫ (wave R p m C x).app _
  rw [wave_eq,wave_eq]
  induction x using Events.simple_induction with
  | scalar a =>
    rw [signal_const,signal_const]
    exact H.ray_acts (.t a) D
  | event s =>
    rw [signal_taut,signal_taut,time_hit,time_hit]
    exact H.ray_acts (.time s) D
  | add x y hx hy =>
    rw [map_add,map_add]
    change F.map (_+_) ≫ _ = _ ≫ (_+_)
    rw [F.map_add,Preadditive.add_comp,Preadditive.comp_add,hx,hy]
  | mul x y hx hy =>
    rw [map_mul,map_mul]
    change F.map (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
    rw [F.map_comp,Category.assoc,hx,← Category.assoc,hy,Category.assoc]

theorem ray_read (s : SeatMode p) (D l) (b : PhaseBlock p l) :
    F.map (((plate R c p n B s).read D l).e b) ≫ H.ray p D =
      H.ray p D ≫ ((plate R c p m C s).read (τ D) l).e b := by
  change F.map (((ribbon R c p n B s).read D l).e b) ≫ _ =
    _ ≫ ((ribbon R c p m C s).read _ l).e b
  rw [ribbon_eq,ribbon_eq]
  change F.map (((dial R c p n B s).event b).app D) ≫ _ =
      _ ≫ ((dial R c p m C s).event b).app _
  rw [event_eq,event_eq]
  change F.map ((place R c p n B b.places).app D ≫ (time R c p n B (s.time ⁻¹' b.times)).app D) ≫ _ =
    _ ≫ (place R c p m C b.places).app _ ≫ (time R c p m C (s.time ⁻¹' b.times)).app _
  rw [F.map_comp,Category.assoc,H.ray_time p _ (s.measurable b.measurableSet_times), ← Category.assoc,
    H.ray_place, Category.assoc]

theorem ray_spark {D} {k : Lamp c p I} (h : On R.ref D k) (h' : On R.ref (τ D) (k.map a)) :
    F.map (spark R n B h) ≫ H.ray p D =
      H.ray p D ≫ spark R m C h' := by
  cases k with
  | witt e x => exact H.ray_tone p e x D
  | unary s i f r =>
    exact (plate R c p n B s).flash_naturality (plate R c p m C s)
      F τ τ.monotone _ (H.ray_naturality p) rfl H.sound.carries.continues
      (H.map_stamp D i) h.passive h'.passive h.lit h'.lit
      (H.sound.carries.repr (Tray.Clean.rep h.passive h.lit.fits))
      (H.ray_read p s D)

theorem mirrors : Mirrors p S a := by
  intro D k h h'
  have := filmIso R m C h'
  rw [← cancel_mono ((filmπ R c p m C).app (τ D)), Category.assoc, Category.assoc,
    glow_π, ← H.ray_π_assoc, ← H.ray_π, ← F.map_comp_assoc, glow_π, F.map_comp,
    Category.assoc,H.ray_spark p h h']

end Reflects

public theorem relays.impl (R : Realization) [R.World] (c p : Nat.Primes) :
    Relays R c p where
  grow := by
    intro n I J _ _ _ _ B C a h
    apply Reflects.mirrors
    exact ⟨(fun _ => rfl), R.sound_grow (c.val ^ n) _ h, R.window_grow c n _ h none⟩
  stack := by
    intro n I J K _ _ _ _ _ _ B C D a b h k hd t s
    apply Reflects.mirrors
    exact ⟨(fun _ => rfl), R.sound_stack_right (c.val ^ n) _ b h k hd s,
      R.window_stack_right c n _ b h k hd s none⟩
  stackLeft := by
    intro n I J K _ _ _ _ _ _ B C D a b h k hd t s
    apply Reflects.mirrors
    exact ⟨(fun _ => rfl), R.sound_stack_left (c.val ^ n) a _ h k hd s,
      R.window_stack_left c n a _ h k hd s none⟩
  red := by
    intro m n h I _ _ B
    apply Reflects.mirrors
    refine ⟨?_, R.sound_red (pow_dvd_pow c.val h) B, R.window_red c h B none⟩
    have e : (Function.Embedding.refl I).optionMap = .refl _ := by
      ext i; cases i <;> rfl
    simp [e]

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
