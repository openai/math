module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalPanel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.DisplayImpl.DisplayImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

variable {K : Type} [Fintype K] [DecidableEq K]

public section

/-- Absorb anchor width at infinity once an anchor is fixed. -/
def std : Pole →+ Pole where
  toFun p := p.pin + p.anchor.width • Pole.H
  map_add' := by simp [Pole.width_add, add_smul]; intros; abel
  map_zero' := by simp

open Pole in
lemma std_mono : Monotone std := fun _ _ h =>
  add_le_add (pin_mono h) (smul_le_smul_of_nonneg_right (width_le_width (anchor_mono h)) H_nonneg)

lemma std_isPin (p : Pole) : (std p).IsPin :=
  (Pole.isPin_pin _).add (Pole.isPin_H.smul _)

lemma std_valid (p : Pole) : ∀ᶠ F in atTop, (std p).Valid F :=
  (std p).eventually_atLevel.mono fun _ h => ⟨std_isPin _, h⟩

lemma std_pin {p : Pole} (hp : p.IsPin) : std p = p := by
  change p.pin + _ = _
  simp [hp.pin_eq, hp.anchor_eq]

lemma std_gap {p q : Pole} (ha : p.anchor = q.anchor) : std q - std p = q - p := by
  rw [← map_sub]; apply std_pin
  intro z
  have := congrArg (fun v : Pole => v (.inr z)) ha.symm
  exact sub_eq_zero.mpr this

@[simp] lemma std_width (p : Pole) : (std p).width = p.width := by
  simp [std, Pole.width_add]
  rw [← Pole.width_add, Pole.pin_add_anchor]

abbrev cv (u : Factorial) (F : Level) : Canvas := ⟨u, F, 1, zero_lt_one⟩

variable (P : K → Pencil) (u : Factorial) (F : Level) (X : Rectangle K)
abbrev tape := (cv u F).obj P X.2 (std X.1)

abbrev leaf := (cv u F).mark P X.2 (std X.1)

lemma tape_len : len (tape P u F X) = X.vol := by
  simp [tape, Canvas.len_obj, cv, Canvas.volume, finprod_eq_prod_of_fintype, posPart, Rectangle.vol, Rectangle.factor]

end

open Canvas DisplayImpl

variable (P : K → Pencil) (u : Factorial) {F L : Level} {p q : Pole}

/- Cast-friendly transfer to the enlarged level, via any relative basis;
the copy factor is one. -/
variable (D : Deck (cv u F).F L) (a : K → ℚ) (hp : p.Valid F)

abbrev stage := D.carry P a Pole.Valid.zero Pole.width_zero

include hp in
lemma iso (hq : p + 0 = q) :
    IsIso ((stage P u D a).move.arrow F p L q) := by
  cases hq
  exact (stage P u D a).iso hp

def rise (hp : p.Valid F) (hq : p + 0 = q) :
    Transfer ((cv u F).obj P a p) ((cv u L).obj P a q) :=
  (D.copies K).transfer (@asIso _ _ _ _ _ (iso P u D a hp hq))

lemma riseGate [∀ i, (P i).IsArith] (hq : p + 0 = q)
    (e : Term (Marker P)) (he : ∀ m ∈ e.vars, m.AtLevel F) (t : ℝ) :
    (rise P u D a hp hq).cut ((e.eval ((cv u F).mark P a p)).level t) =
      (e.eval ((cv u L).mark P a q)).level t := by
  cases hq
  let A := stage P u D a
  let T := rise P u D a hp rfl
  have hs :
      (e.eval ((cv u F).mark P a p)).map T.cut (A.map hp) =
        e.eval ((cv u L).mark P a (p + 0)) := by
    rw [e.map_eval _ _ _ T.cut_inf T.cut_sup]
    apply e.eval_congr
    intro m hm
    have := A.marker hp m (he m hm)
    cases m <;> exact this
  rw [← hs, Score.level_map]

variable {P u} {X Y : Rectangle K} {S T : ∀ F, Subobject (tape P u F X)}

/-- Stable under every relative-basis field enlargement (with a fixed
scalar rebalancing), from every sufficiently large level to every
sufficiently large level above it. -/
public def Descends (S : ∀ F, Subobject (tape P u F X)) : Prop :=
  ∀ᶠ F in atTop, ∀ᶠ L in atTop, ∀ (D : Deck F L) (hp : (std X.1).Valid F),
    (rise P u D X.2 hp (add_zero _)).cut (S F) = S L

namespace Descends
public section

lemma stable (h : Descends S) : ∃ r : ℝ, ∀ᶠ F in atTop, size (S F) = r := by
  obtain ⟨F, h, hp⟩ := (Eventually.and h (std_valid X.1)).exists
  use size (S F)
  filter_upwards [h, eventually_ge_atTop F] with L hL hFL
  obtain ⟨D⟩ := Deck.nonempty hFL
  rw [← hL D hp, Transfer.size_cut]
  exact mul_one _

lemma congr (h : Descends S) (e : ∀ᶠ F in atTop, S F = T F) : Descends T := by
  filter_upwards [h, e] with F h eF
  filter_upwards [h, e] with L h eL D hp
  rw [← eF, ← eL]; exact h D hp

lemma inf (h : Descends S) (k : Descends T) : Descends (fun F => S F ⊓ T F) := by
  filter_upwards [h, k] with F h k
  filter_upwards [h, k] with L h k D hp
  rw [Transfer.cut_inf, h, k]

lemma sup (h : Descends S) (k : Descends T) : Descends (fun F => S F ⊔ T F) := by
  filter_upwards [h, k] with F h k
  filter_upwards [h, k] with L h k D hp
  rw [Transfer.cut_sup, h, k]

lemma top : Descends (fun F => (⊤ : Subobject (tape P u F X))) :=
  Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => Transfer.cut_top _

lemma bot : Descends (fun F => (⊥ : Subobject (tape P u F X))) :=
  Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => Transfer.cut_bot _

lemma gate [∀ i, (P i).IsArith] (e : Term (Marker P)) (t : ℝ) :
    Descends (fun F => (e.eval (leaf P u F X)).level t) := by
  have he : ∀ᶠ F in atTop, ∀ m ∈ e.vars, m.AtLevel F := by
    apply (eventually_all_finset _).mpr
    rintro (d | i) _
    · exact d.eventually_atLevel.mono fun _ h _ => h
    · exact Pencil.eventually_goodPoint ..
  filter_upwards [he] with F he
  exact Eventually.of_forall fun L D hp => riseGate P u D _ hp _ e he t

open Subobject in
lemma stamp (h : Descends S)
    (M : ∀ n, Matrix (Box P Y.2 n) (Box P X.2 n) Qbar)
    (hm : ∀ᶠ F in atTop, MatBound ((cv u F).scale K) F (std Y.1 - std X.1) M) :
    Descends (X := Y) (fun F => (S F).push (roomMap _ _ F _ _ M)) := by
  let f (F) : tape P u F X ⟶ tape P u F Y := roomMap _ _ _ _ _ M
  filter_upwards [h, hm, std_valid X.1] with F h hF hp
  filter_upwards [h, hm] with L h hL D hq
  let T := rise P u D X.2 hp (add_zero _)
  let R := rise P u D Y.2 hq (add_zero _)
  have sq : R.func.map (f F) ≫ R.iso.hom = T.iso.hom ≫ f L := by
    have s := (stage P u D X.2).safe hp
    have t := (stage P u D Y.2).safe hq
    rw [add_zero] at s t
    exact s.square t hF hL (fun n z => Deck.natural (C:=cv u F) D P X.2 Y.2 Pole.Valid.zero Pole.width_zero n (M n) z)
  change R.cut ((S F).push (f F)) = _
  rw [← h D hp, Transfer.cut, fmap_push, ← push_comp, sq]
  exact push_comp T.iso.hom (f L) (fmap T.func (S F))

end
end Descends
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
