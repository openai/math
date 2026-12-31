module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Starch
public import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Heating and pressing

Projection, heating on three groups, and local steering of the operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab

variable {G : Geo finiteKit} {A B C D : Type}
  [Finite A] [Finite B] [Finite C] [Finite D]

section
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

/-- Retain A by split projection. -/
def keep (x : Node G (A × B)) : Node G A :=
  (split (A := ofFinite A) (B := ofFinite B) x).1

lemma keep_le (x y : Node G (A × B)) : dist (keep x) (keep y) ≤ dist x y :=
  dist_split_fst_le (A := ofFinite A) (B := ofFinite B) x y

lemma keep_send (x : Node G (A × B)) (e : A ≃ C) (f : B ≃ D) :
    keep (sendBy (e.prodCongr f) x) = sendBy e (keep x) :=
  congrArg Prod.fst (split_push_prod (regate e) (regate f) x)

lemma keep_interlace [Split G] (x : Node G (A × B)) (y : Node G (C × D)) :
    keep (sendBy interlace (tandem x y)) = tandem (keep x) (keep y) :=
  congrArg Prod.fst (Split.grouped (A := ofFinite A) (B := ofFinite B)
    (C := ofFinite C) (D := ofFinite D) x y)

lemma keep_pair (x : Node G A) (y : Node G B) :
    keep (tandem x y) = x :=
  congrArg Prod.fst (split_tens x y)

/-- This comparison can be passed through split projection. -/
def Drifts (d : Fog G) (η : ℝ) (x y : Node G (A × B)) : Prop :=
  ∀ (e : Equiv.Perm A) (f : Equiv.Perm B),
    d.trip e (keep x) (keep y) ≤ d.trip (e.prodCongr f) x y + η

lemma keeps_clear (x y : Node G (A × B)) : Drifts (clearFog G) 0 x y := by
  intro e f
  rw [add_zero,Fog.trip,← keep_send x e f]
  exact keep_le ..

/-- Heat all three, project onto the retained group. -/
def press (u : ℝ) (x : Node G (A × B × C)) : Node G A :=
  keep (coneAdd x (toast G A B C u))

lemma send_temp (G : Geo finiteKit) (e : A ≃ B) (s : ℝ) :
    sendBy e (temp G A s) = temp G B s :=
  push_anchor G (regate e) s

lemma temp_pair (G : Geo finiteKit) (s : ℝ) :
    temp G (A × B) s = tandem (temp G A s) (temp G B s) :=
  anchor_prod G (ofFinite A) (ofFinite B) s

variable {E F : Type} [Finite E] [Finite F] [Nonempty E] [Nonempty F]

lemma send_toast (G : Geo finiteKit) (e : A ≃ D) (f : B ≃ E) (g : C ≃ F) (u) :
    sendBy (e.prodCongr (f.prodCongr g)) (toast G A B C u) = toast G D E F u := by
  unfold toast
  rw [send_pair, send_pair, send_temp, send_temp, send_temp]

/-- (ABC × DEF) to (AD × BE × CF). -/
def trilace :
    (A × B × C) × (D × E × F) ≃ (A × D) × (B × E) × (C × F) :=
  interlace.trans ((Equiv.refl _).prodCongr interlace)

lemma toast_pair (G : Geo finiteKit) (u : ℝ) :
    toast G (A × D) (B × E) (C × F) u =
      sendBy trilace (tandem (toast G A B C u) (toast G D E F u)) := by
  unfold trilace toast
  rw [temp_pair, temp_pair, temp_pair, send_trans, send_interlace, send_pair,
    send_refl, send_interlace]

variable [IsCone G]

lemma press_send (u : ℝ) (x : Node G (A × B × C))
    (e : A ≃ D) (f : B ≃ E) (g : C ≃ F) :
    press u (sendBy (e.prodCongr (f.prodCongr g)) x) = sendBy e (press u x) := by
  rw [press, ← send_toast G e f g, ← send_cone, keep_send]; rfl

lemma press_pair [Split G] (u : ℝ) (x : Node G (A × B × C)) (y : Node G (D × E × F)) :
    press u (sendBy trilace (tandem x y)) = tandem (press u x) (press u y) := by
  rw [press, toast_pair, ← send_cone, cone_tandem,
    trilace, send_trans, keep_send, send_refl, keep_interlace]
  rfl

lemma press_le (u : ℝ) (x y : Node G (A × B × C)) :
    dist (press u x) (press u y) ≤ dist x y := by
  refine (keep_le ..).trans ?_
  simpa using dist_coneAdd_le x (toast G A B C u) y (toast G A B C u)

lemma press_tandem (u : ℝ) (x : Node G A) (y : Node G (B × C)) :
    press u (tandem x y) = x := by
  have eq : temp G A 0 = 0 := anchor_zero ..
  rw [press, toast, cone_tandem, keep_pair, eq, coneAdd_zero]

end

variable [Nonempty A] [Nonempty B] [Nonempty C]

/-- Comparison through pressing with window fogs d (input) and w (post heating).
The warmed inputs are within the same generic geometry. -/
structure Slides (u : ℝ) (d w : Fog G) (η : ℝ) (x y : Node G (A × B × C)) : Prop where
  heat (g : Equiv.Perm (A × B × C)) (hg : sendBy g (toast G A B C u) = toast G A B C u) :
    w.trip g (coneAdd x (toast G A B C u)) (coneAdd y (toast G A B C u)) ≤ d.trip g x y + η
  keep : Drifts w η (coneAdd x (toast G A B C u)) (coneAdd y (toast G A B C u))

lemma slides_clear [IsCone G] (u : ℝ) (x y : Node G (A × B × C)) :
    Slides u (clearFog G) (clearFog G) 0 x y where
  heat g hg := by
    unfold Fog.trip
    rw [send_cone,hg,add_zero]
    let h := toast G A B C u
    change dist (coneAdd _ h) (coneAdd _ h) ≤ dist (sendBy g x) y
    simpa using dist_coneAdd_le (sendBy g x) h y h
  keep := keeps_clear _ _

variable {x y : Node G (A × B × C)} {d w : Fog G} {u η : ℝ}

/-- With diagonal matching change. -/
lemma Slides.trip (h : Slides u d w η x y)
    (e : Equiv.Perm A) (f : Equiv.Perm B) (g : Equiv.Perm C) :
    w.trip e (press u x) (press u y) ≤ d.trip (e.prodCongr (f.prodCongr g)) x y + 2*η := by
  refine (h.keep e (f.prodCongr g)).trans ?_
  linarith only [h.heat _ (send_toast G e f g u)]

/-- With off-diagonal noise on output. -/
lemma Slides.trip_spiced (h : Slides u d w η x y) (e : Equiv.Perm A)
    (f : Equiv.Perm B) (g : Equiv.Perm C) (c : Equiv.Perm (A × B × C)) (t : ℝ)
    (hc : sendBy c (toast G A B C u) = toast G A B C u ∧
      (clearFog G).shakes (coneAdd y (toast G A B C u)) c ≤ t) :
    w.trip e (press u x) (press u y) ≤
      d.trip ((e.prodCongr (f.prodCongr g)).trans c) x y + t + 2*η := by
  let D := e.prodCongr (f.prodCongr g)
  let H := toast G A B C u
  have eq : sendBy (D.trans c) H = H := by
    rw [send_trans, send_toast, hc.1]
  have h2 := w.trip_trans (D.trans c) c.symm (coneAdd x H) (coneAdd y H) (coneAdd y H)
  rw [Equiv.trans_assoc,c.self_trans_symm,Equiv.trans_refl,w.trip_comm] at h2
  have h3 : w.trip c (coneAdd y H) (coneAdd y H) ≤ t := (w.le ..).trans hc.2
  refine (h.keep e (f.prodCongr g)).trans ?_
  linarith only [h.heat _ eq,h2,h3]

end OAI.NumberTheory.Langlands.BlochKato.Cal
