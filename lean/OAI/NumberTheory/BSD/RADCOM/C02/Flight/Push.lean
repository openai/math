module

public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Basic

/-!
# Site transport and pricing syntax for Flights

Use `D.quote P k` for scored price at cutoff k, Plane sites embedded by `cloud 1`.
Use `D.push f d` to move sites via f and multiply scores by d.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.HeckeWeil.T

/-- Change the unit of account: divide tariff rate by `d`. -/
def OAI.NumberTheory.HeckeWeil.T.Tariff.inUnits {K : Type} [Field K] (C : Tariff K) {d : ℝ} (hd : 0 < d) :
    Tariff K :=
  { C with lam := C.lam / d, pos := div_pos C.pos hd }

namespace OAI.NumberTheory.BSD.RADCOM.Flight

def quote {K : Type} [Field K] (D : Flight Plane K) {C : Tariff K}
    (P : Price Site C) (k : ℕ) : WithBot ℝ :=
  P.score ((D.locY k).view.map (cloud 1)) (D.w ∘ D.inc k) (D.val ∘ D.inc k)

variable {S S' S'' A B C : Type} (D : Flight S A)

/-- Flight equality with same column alphabet and trimming data. -/
lemma extmk {X : Type} {Y : ℕ → Type} {fin : ∀ k, Finite (Y k)}
    {inc : ∀ k, Y k → X} {L M : Layout S X} {w v : X → ℝ} {f g : X → A}
    {hw hv hL hM hex}
    (hl : L = M) (hv' : ∀ x, w x = v x) (he : ∀ x, f x = g x) :
    @Flight.mk _ _ X L w hw f Y fin inc hL hex =
    @Flight.mk _ _ X M v hv g Y fin inc hM hex := by
  cases hl; cases funext hv'; cases funext he; rfl

lemma push_push (f : S → S') (d : ℝ) (g : S' → S'') (c : ℝ) :
    (D.push f d).push g c = D.push (g ∘ f) (c * d) := by
  apply extmk
  · exact (D.loc.map_comp ..).symm
  · exact fun _ => (mul_assoc ..).symm
  · intro; rfl

lemma push_id_one : D.push id 1 = D := by
  apply extmk
  · exact D.loc.map_id
  · exact fun _ => one_mul _
  · intro; rfl

lemma move_eq_push (f : S → S') : D.move f = D.push f 1 := by
  apply extmk
  · rfl
  · exact fun _ => (one_mul _).symm
  · intro; rfl

lemma push_move (f : S → S') (g : S' → S'') (d : ℝ) :
    (D.move f).push g d = D.push (g ∘ f) d := by
  rw [move_eq_push, push_push, mul_one]

lemma move_push (f : S → S') (g : S' → S'') (d : ℝ) :
    (D.push f d).move g = D.push (g ∘ f) d := by
  rw [move_eq_push, push_push, one_mul]

section push

variable (f : S → S') (d : ℝ)

lemma push_supp : (D.push f d).loc.supp = f '' D.loc.supp :=
  D.loc.supp_map f

lemma push_congr {f g : S → S'} (h : Set.EqOn f g D.loc.supp) :
    D.push f d = D.push g d := by
  apply extmk
  · exact D.loc.map_congr h
  · intro; rfl
  · intro; rfl

lemma push_map (g : A → B) :
    (D.map g).push f d = (D.push f d).map g := rfl

lemma push_bonus (c : ℝ) :
    (D.bonus c).push f d = (D.push f d).bonus (d * c) := by
  apply extmk
  · rfl
  · exact fun _ => mul_add ..
  · intro; rfl

lemma push_join (E : Flight S B) (g : A → B → C) :
    (D.join E g).push f d = (D.push f d).join (E.push f d) g := by
  apply extmk
  · exact D.loc.map_prod E.loc f
  · exact fun _ => mul_add ..
  · intro; rfl

lemma push_prod [Mul A] (E : Flight S A) :
    (D.prod E).push f d = (D.push f d).prod (E.push f d) :=
  push_join ..

lemma push_atom {X : Type} [Finite X] (s : S) (w : X → ℝ) (g : X → A) :
    (atom s w g).push f d = atom (f s) (fun x => d * w x) g := by
  apply extmk
  · exact Layout.map_atom ..
  · intro; rfl
  · intro; rfl

lemma push_pure (a : A) :
    (Flight.pure a).push f d = Flight.pure a := by
  apply extmk
  · ext
    exact iff_of_true (fun _ _ => True.intro) True.intro
  · exact fun _ => mul_zero _
  · intro; rfl

variable {I : Type} [Fintype I]

lemma push_family {T : I → Type} (D : ∀ i, Flight S (T i)) :
    (family D).push f d = family (fun i => (D i).push f d) := by
  apply extmk
  · exact Layout.map_pi ..
  · intro x
    exact Finset.mul_sum ..
  · intro; rfl

lemma push_pi [CommMonoid A] (D : I → Flight S A) :
    (pi D).push f d = pi (fun i => (D i).push f d) := by
  rw [pi, pi, push_map, push_family]

variable {R T K : Type} (D : Flight S (R → K))

lemma push_rows (g : T → R) :
    (D.rows g).push f d = (D.push f d).rows g := rfl

lemma push_tensor [Mul K] (E : Flight S (T → K)) :
    (D.tensor E).push f d = (D.push f d).tensor (E.push f d) :=
  push_join ..

lemma push_pack [CommMonoid K] {R : I → Type} (D : ∀ i, Flight S (R i → K)) :
    (pack D).push f d = pack (fun i => (D i).push f d) := by
  rw [pack, pack, push_map, push_family]

lemma push_singleLeg {X : Type} [Finite X] (s : S) (w : X → ℝ) (M : Matrix R X K) :
    (singleLeg s w M).push f d = singleLeg (f s) (fun x => d * w x) M :=
  push_atom ..

lemma push_wire (K R : Type) [Field K] [Finite R] (s : S) :
    (wire K R s).push f d = wire K R (f s) := by
  simp only [wire, push_singleLeg, mul_zero]

end push

end OAI.NumberTheory.BSD.RADCOM.Flight
