module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Bracket
public import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Off-diagonal corrections after heating

An outgoing and an incoming gate, with a temperature gap in their
thermometers, are composed using caps before heating to control a shear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN

variable {G : Geo finiteKit} [IsCone G] {A B : Type}
  [Finite A] [Finite B]

local notation "D" => clearFog G

section
variable [Nonempty A] [Nonempty B]

lemma send_cone (e : A ≃ B) (x y : Node G A) :
    sendBy e (coneAdd x y) = coneAdd (sendBy e x) (sendBy e y) :=
  push_coneAdd (regate e) x y

lemma cone_tandem (x x' : Node G A) (y y' : Node G B) :
    coneAdd (tandem x y) (tandem x' y') = tandem (coneAdd x x') (coneAdd y y') :=
  coneAdd_tens x y x' y'

end

variable [AddCommGroup A] [AddCommGroup B]

lemma feed_cone (x x' : Node G A) (y y' : Node G B) (f : A → B) :
    (D).feed (coneAdd x x') (coneAdd y y') f ≤ (D).feed x y f + (D).feed x' y' f := by
  unfold Fog.feed Fog.shakes Fog.trip
  rw [← cone_tandem, send_cone]
  simp only [clearFog]
  exact dist_coneAdd_le ..

lemma cone_temp (G : Geo finiteKit) [IsCone G] (s t : ℝ) :
    coneAdd (temp G A s) (temp G A t) = temp G A (s+t) :=
  (coneAdd_anchor ..).trans (warm_anchor ..)

/-- Off-diagonal correction. -/
lemma starch {x H : Node G A} {u a : ℝ} (hu : 0 ≤ u)
    (hx : Bracket x u a)
    (f : A →+ B) (g : B →+ A)
    (hf : ∀ i j, f (i + g j) = f i)
    (c : Equiv.Perm A) (hc : ∀ i, c i = i + g (f i))
    (t : ℝ)
    (send : (D).feed H (temp G B t) f = 0)
    (get : ∀ s : ℝ, t ≤ u+s → (D).feed (temp G B s) H g = 0) :
    sendBy c H = H ∧ (D).shakes (coneAdd x H) c ≤ 4*a := by
  constructor
  · have h := (D).loop H (temp G B t) f g (map_add g) hf c hc
    rw [send,get t (by linarith)] at h
    change dist (sendBy c H) H ≤ _ at h
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  · have h1 := feed_cone x H (temp G B 0) (temp G B t) f
    rw [cone_temp,zero_add,send] at h1
    have h2 := feed_cone (temp G B u) (temp G B (t-u)) x H g
    rw [cone_temp,show u+(t-u) = t by ring, get (t-u) (by linarith)] at h2
    have h := (D).loop (coneAdd x H) (temp G B t) f g (map_add g) hf c hc
    linarith only [h,h1,h2,hx.sends f,hx.gets g]


variable {C : Type} [Finite C] [AddCommGroup C]

/-- Heating pattern: moderate in A, hot in B and cold in C. -/
abbrev toast (G : Geo finiteKit) (A B C : Type)
    [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C] (u : ℝ) :=
  tandem (temp G A 0) (tandem (temp G B u) (temp G C (-u)))

lemma starch_in {x : Node G (A × B × C)} {u a : ℝ} (hu : 0 ≤ u)
    (hx : Bracket x u a)
    (c : Equiv.Perm (A × B × C)) (r : A →+ C)
    (hc : ∀ i, c i = (i.1,i.2.1,i.2.2 + r i.1)) :
    sendBy c (toast G A B C u) = toast G A B C u ∧
      (D).shakes (coneAdd x (toast G A B C u)) c ≤ 4*a := by
  refine starch hu hx (AddMonoidHom.fst ..)
    ((AddMonoidHom.inr ..).comp ((AddMonoidHom.inr ..).comp r))
    (fun _ _ => add_zero _) c (fun i => ?_) 0 ?_ ?_
  · rw [hc]
    exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)
  · exact ((D).feed_fst _ _ _ id).trans ((D).feed_temp le_rfl id)
  · intro s h
    exact ((D).feed_right _ _ _ (fun a => (0,r a))).trans <|
      ((D).feed_right _ _ _ r).trans ((D).feed_temp (by linarith) _)

lemma starch_out {x : Node G (A × B × C)} {u a : ℝ} (hu : 0 ≤ u)
    (hx : Bracket x u a)
    (c : Equiv.Perm (A × B × C)) (r : B →+ A)
    (hc : ∀ i, c i = (i.1 + r i.2.1,i.2)) :
    sendBy c (toast G A B C u) = toast G A B C u ∧
      (D).shakes (coneAdd x (toast G A B C u)) c ≤ 4*a := by
  refine starch hu hx ((AddMonoidHom.fst ..).comp (AddMonoidHom.snd ..))
    ((AddMonoidHom.inl ..).comp r)
    (fun _ _ => add_zero _) c (fun i => ?_) u ?_ ?_
  · rw [hc]
    exact Prod.ext rfl (add_zero _).symm
  · exact ((D).feed_snd _ _ _ Prod.fst).trans <|
      ((D).feed_fst _ _ _ id).trans ((D).feed_temp le_rfl id)
  · intro s h
    exact ((D).feed_left _ _ _ r).trans ((D).feed_temp (by linarith) _)

end OAI.NumberTheory.Langlands.BlochKato.Cal
