module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Prices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Tint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JumpOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-! Actual readouts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat Common.Hodge
open scoped Cut RootOrder

variable (R : Realization) [R.World] {I : Type} [Finite I] [LinearOrder I]

namespace Daylight
open TopologicalSpace QSlot
attribute [local irreducible] QSlot

section
variable {p : Nat.Primes}

/-- Cut at a sector. -/
abbrev w (b : ℝ) (S : Clopens (PhasePlace p)) : Cut (Root I) :=
  wsector S none (dur p b)

/-- Unary pole at a sector. -/
def shade (b : ℝ) (S : Clopens (PhasePlace p)) : Cut Pole :=
  ⟨Pole.wsector S (dur p b), map_nonneg _ (dur p b).coe_nonneg⟩

theorem apart_shade (b : ℝ) (S : Clopens (PhasePlace p)) :
    apart (shade b S).val (shade b Sᶜ).val := by
  intro w
  cases w <;> simp only [shade, Pole.wsector_inl, Pole.wsector_inr]
  · split_ifs <;> try simp
    rename_i h k
    exact absurd h k
  · exact Or.inl trivial

omit [Finite I] [LinearOrder I] in
theorem w_sup (b : ℝ) (S T : Clopens (PhasePlace p)) :
    w (I := I) b (S ⊔ T) ≤ w b S + w b T := by
  suffices (shade b (S ⊔ T)).val ≤ (shade b S).val + (shade b T).val by
    let f := Twist.unaryHom (P := Pole) (S := Seam) (none : Option I)
    change f _ ≤ f (shade b S).val + f (shade b T).val
    rw [← map_add]
    exact f.monotone' this
  have e (x : PhasePlace p) : x ∈ S ⊔ T ↔ x ∈ S ∨ x ∈ T := Iff.rfl
  intro w
  cases w <;> simp [shade, Pole.wsector_inl,e]
  have h := mul_nonneg (dur p b).coe_nonneg (Phase.period_pos p).le
  split_ifs <;> simp_all
  exact h

end

variable (c p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I))

abbrev X := (R.framem (c.val ^ n)).mat B

abbrev V := Rows p R.b (X R c n B)

theorem tint (S : Clopens (PhasePlace p)) :
    Tint (V R c p n B) (w R.b S) (w R.b Sᶜ) := by
  have hf := (R.framem (c.val ^ n)).frame B
  have hs := (R.framem (c.val ^ n)).isSheaf B
  have k {s t : Clopens (PhasePlace p)}
      (h : apart (shade R.b s).val (shade R.b t).val) :
      ∀ D, IsIso (inc (QSlot (X R c n B) [w R.b s]) (w R.b t) D) :=
    (hf.regular_single hs (w R.b s)).iso_of_mem hs List.mem_cons_self
      (@hf.cr none (shade R.b s) (shade R.b t) h)
  have e : w (I := I) R.b S + w R.b Sᶜ = seat p R.b := wsector_add_compl ..
  unfold V Rows
  rw [← e]
  exact (Tint.slot (p := w R.b S) (q := w R.b Sᶜ) (X R c n B)
    (k (apart_shade R.b S)) (k (Apart.symm (apart_shade R.b S)))).post (sections _ _)

def sectionAct {C : Type*} [Category* C] [Abelian C]
    (Y : Sh (Option I) (Root I) C) : End Y →+* End (Γ Y) where
  toFun := Γmap
  map_one' := Γmap_id
  map_zero' := Γmap_zero
  map_mul' f g := Γmap_comp g f
  map_add' f g := Γmap_add f g

abbrev seatLive := window_live (X R c n B) p none (dur p R.b)

def beam :
    TowerEnd (X R c n B) [window p none 1] →+* End (V R c p n B) :=
  (sectionAct _).comp (TowerEnd.slot _ (seatLive R c p n B))

def acts : WindowActions p (End (V R p p n B)) :=
  (R.windowActs p n B none).map (beam R p p n B)

theorem laws : (acts R p n B).Laws :=
  (R.broadcast p n B none rfl).laws.map _

def witt := (acts R p n B).t

def time : Events ℝ (End (V R c p n B)) :=
  if e : c = p then e.symm ▸ (acts R p n B).time else Events.dirac _ 0

theorem time_hit : time R p p n B = (acts R p n B).time := _root_.dite_eq_left rfl

theorem time_miss (h : c ≠ p) : time R c p n B = Events.dirac _ 0 := _root_.dite_eq_right h

def place (S : Clopens (PhasePlace p)) : End (V R c p n B) :=
  (tint R c p n B S).proj

theorem central (S : Clopens (PhasePlace p)) (a : End (V R c p n B)) :
    Commute (place R c p n B S) a :=
  (tint R c p n B S).central _

theorem time_range : time R c p n B (Set.Ico 0 (Phase.period p)) = 1 := by
  by_cases h : c = p
  · subst c
    rw [time_hit]
    exact (laws R p n B).time_range
  · rw [time_miss _ _ _ _ _ h, Events.dirac_apply _ _ measurableSet_Ico,
      _root_.ite_eq_left (Set.mem_Ico.2 ⟨le_rfl,Phase.period_pos _⟩)]

variable (s : SeatMode p)

def dial : Dial p (End (V R c p n B)) where
  time := (time R c p n B).push s.time s.measurable
  place := place R c p n B
  range := by
    rw [Events.push_apply _ _ _ measurableSet_Ico]
    simpa [time_range] using! (time R c p n B).mul_of_subset s.bound
      (s.measurable measurableSet_Ico)
  commute S _ := (tint R c p n B S).central _
  top := (tint R c p n B ⊤).proj_one (by simp [w])
  compl S := by
    unfold place
    have h := (tint R c p n B S).proj_symm
    apply Eq.trans _ h
    congr 1
    rw [compl_compl]
  meet S T := (tint R c p n B (S ⊓ T)).proj_mul _ _
    (wsector_mono _ _ (compl_le_compl inf_le_left))
    (wsector_mono _ _ (compl_le_compl inf_le_right))
    (by rw [compl_inf, sup_comm]; exact w_sup ..)

def reel : Reel p R.b (X R c n B) :=
  (dial R c p n B s).reel (fun S D => (tint R c p n B S).left D)

theorem acts_zero (S : Clopens (PhasePlace p)) (D) :
    inc (V R p p n B) (w R.b S) D ≫ ((acts R p n B).place S).app D = 0 :=
  (R.windowStamp p n B none).place_gamma [seat p R.b] (seatLive R p p n B) (dur p R.b)
    (killed _ List.mem_cons_self) S D

theorem place_hit (S : Clopens (PhasePlace p)) :
    place R p p n B S = (acts R p n B).place S := by
  apply (tint R p p n B S).unique _ (acts_zero R p n B S)
  intro D
  have h := acts_zero R p n B Sᶜ D
  rw [(laws R p n B).place_compl] at h
  change _ ≫ (𝟙 _ - _) = _ at h
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
  exact h.symm

theorem event_eq {l} (e : PhaseBlock p l) :
    (dial R c p n B s).event e =
      time R c p n B (s.time ⁻¹' e.times) * place R c p n B e.places := by
  change ((time R c p n B).push _ s.measurable) _ * place R c p n B _ = _
  rw [Events.push_apply _ _ _ e.measurableSet_times]

theorem event_hit {l} (e : PhaseBlock p l) :
    (dial R p p n B .absolute).event e =
      (acts R p n B).time e.times * (acts R p n B).place e.places := by
  rw [event_eq, time_hit, place_hit]
  rfl

theorem cross (s' : SeatMode p) {l m} (e : PhaseBlock p l) (f : PhaseBlock p m) :
    Commute ((dial R c p n B s).event e) ((dial R c p n B s').event f) := by
  rw [event_eq,event_eq]
  exact .mul_left (.mul_right ((time R c p n B).commute ..) (central ..).symm) (central ..)

open _root_.MeasureTheory MeasureTheory

def signal : SeatTone p →+* End (V R p p n B) :=
  ((acts R p n B).time).onSimple (witt R p n B) fun _ _ => ((laws R p n B).t_time ..).symm

theorem signal_const (a : AInf p) :
    signal R p n B (SimpleFunc.const ℝ a) = witt R p n B a :=
  Events.onSimple_const ..

theorem signal_taut (U : Set ℝ) :
    signal R p n B (Events.taut ℝ _ U) = time R p p n B U := by
  rw [time_hit]
  exact Events.onSimple_taut ..

theorem signal_commute (x : SeatTone p) {l} (e : PhaseBlock p l) :
    Commute (signal R p n B x) ((dial R p p n B s).event e) := by
  rw [event_eq, ← signal_taut]
  exact .mul_right ((Commute.all ..).map _) (central ..).symm

end Daylight
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
