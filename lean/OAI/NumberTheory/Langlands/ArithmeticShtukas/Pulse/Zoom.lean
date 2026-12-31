module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Transversal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Duet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic

/-!
# Catalyst changes

The two moves needed for precision in `pulse:delete` and recoding.

* `Zoom.Dark` adds a cold precision slot, preserving catalyst entropy
  and exact observation.
* `Zoom.Dawn` adds a slot hot already at time t; the complementary
  reading ("residue") together with the new catalyst captures the old
  catalyst and hot slot. Thus subadditivity with the known entropy of
  this reading. If the old catalyst gave an exact observation then so
  does the new: heat via the energy inequality.

`dawn_listen` uses this in coordinates, composing Dark and Dawn.
It handles the carry in lifting a heated observation to a larger
lattice without needing carries to be strict. Then a specialization to
compression marks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

variable {A C D L : Lab finiteKit} {G : Geo finiteKit} {t : ℝ}

namespace Zoom

abbrev split (A : Lab finiteKit) (e : Gate C (D.prod L)) :
    Gate (A.prod C) ((A.prod D).prod L) :=
  ((Gate.refl A).prod e).trans (.symm (.assoc ..))

def Dark (u : State G (A.prod D)) (v : State G (A.prod C)) : Prop :=
  ∃ (L : Lab finiteKit) (e : Gate C (D.prod L)), push (split A e) v = u ⊗ₑ 0

variable {u : State G (A.prod D)} {v : State G (A.prod C)}

lemma Dark.equate (h : Dark u v) :
    entropy (.snd ..) v = entropy (.snd ..) u := by
  obtain ⟨L,e,h⟩ := h
  have k := congrArg (entropy ((Piece.snd ..).prod (.all L))) h
  rwa [entropy_push_of _ (.snd ..) _ (fun _ _ => e.injective.eq_iff.symm),
    entropy_prod, entropy_zero, add_zero] at k

lemma Dark.struck (h : Dark u v) : Struck v ↔ Struck u := by
  rw [Struck, h.equate, Struck]

lemma Dark.heard (h : Dark u v) (ht : 0 ≤ t) (y : State G A) :
    tap v t = y ⊗ₑ anchor G C t ↔ tap u t = y ⊗ₑ anchor G D t := by
  obtain ⟨L,e,h⟩ := h
  rw [← dist_eq_zero, tap, ← dist_push (split A e), push_heat _ _
    ((Piece.snd ..).prod (.all L)) (fun _ _ => e.injective.eq_iff.symm),
    h, heat_prod, heat_all _ ht, zero_warm]
  rw [split, push_trans, push_prod, push_anchor, push_refl, anchor_prod,
    push_assoc_symm, dist_tens_tens_right, dist_eq_zero]

variable {Q R : Lab finiteKit} {s : State G ((A.prod Q).prod C)}
    {e : Gate (Q.prod C) (D.prod R)}

abbrev chart (A : Lab finiteKit) (e : Gate (Q.prod C) (D.prod R)) :
    Gate ((A.prod Q).prod C) ((A.prod D).prod R) :=
  (.trans (.assoc ..) (split A e))

structure Dawn (u : State G (A.prod D)) (s : State G ((A.prod Q).prod C))
    (e : Gate (Q.prod C) (D.prod R)) (t : ℝ) : Prop where
  coord (c : C) : Function.Bijective (fun q => (e (q,c)).2)
  scene : push (chart A e) s = u ⊗ₑ anchor G R t

private def bijGate (f : A → C) (h : Function.Bijective f) : Gate A C :=
  ⟨Equiv.ofBijective f h, True.intro⟩

lemma Dawn.entropy_le [Duets] (h : Dawn u s e t) :
    entropy (.snd ..) u ≤ entropy (.snd ..) s := by
  let g : Q.prod C → C.prod R := fun a => (a.2,(e a).2)
  have bg : Function.Bijective g := by
    constructor
    · rintro ⟨q,c⟩ ⟨q',c'⟩ he
      change (c,_) = (c',_) at he
      obtain ⟨rfl,k⟩ := Prod.mk.inj he
      exact Prod.ext ((h.coord c).1 k) rfl
    · rintro ⟨c,r⟩
      obtain ⟨q,k⟩ := (h.coord c).2 r
      exact ⟨(q,c), Prod.ext rfl k⟩
  have d : Duet (.snd ..) ((Piece.snd ..).pull (chart A e))
      (((Piece.snd ..).prod (.all R)).pull (chart A e)) :=
    ⟨e.symm.trans (bijGate g bg), fun ⟨⟨_,q⟩,c⟩ => congrArg g (e.symm_apply_apply (q,c))⟩
  have a := (d.on s).sub
  rwa [← entropy_push, ← entropy_push, h.scene, entropy_prod, entropy_snd, entropy_all,
    add_le_add_iff_right] at a

lemma Dawn.rate_eq (h : Dawn u s e t) : rate G C = rate G D := by
  obtain ⟨c⟩ := (inferInstance : Nonempty C)
  have a := rate_gate G (bijGate _ (h.coord c))
  have b := rate_gate G e
  rw [rate_prod, rate_prod] at b
  linarith

lemma Dawn.heard [Duets] (h : Dawn u s e t) (ht : 0 ≤ t)
    (y : State G A) (k : tap u t = y ⊗ₑ anchor G D t) :
    tap s t = (y ⊗ₑ anchor G Q t) ⊗ₑ anchor G C t := by
  unfold tap at k
  apply heat_eq_of_le _ _ _ ht
  · rw [← dist_push (chart A e), h.scene, chart, split, push_trans, push_assoc, push_trans,
      ← anchor_prod, push_prod, push_anchor, push_refl, anchor_prod, push_assoc_symm,
      dist_tens_tens_right, ← k, dist_heat_self_sq _ _ ht, h.rate_eq]
  · rw [entropy_snd, lon_anchor]
    have a := entropy_heat (.snd ..) u ht
    rw [k, entropy_snd, lon_anchor] at a
    linarith [h.entropy_le]

end Zoom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Changing catalyst chart of an observation
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

namespace Zoom
open Canvas

variable {A P Q R : Lab finiteKit} {C D : ALab finiteKit} {G : Geo finiteKit} [Control G]
    {t : ℝ} {x : State G D.lab} {v : State G C.lab}

lemma dark_listen (e : Gate C.lab (D.lab.prod P))
    (k : push e v = x ⊗ₑ 0) (low : LowAll v 0) {z : A → D} {w : A → C}
    (law : ∀ a c, (e (c + w a)).1 = (e c).1 + z a) :
    Dark (listen D z x) (listen C w v) := by
  refine ⟨P,e,?_⟩
  rw [push_eq_iff]
  let core := tile (fun i : A.prod C.lab => (e i.2).1 + z i.1) x
  refine Fills.ext (c := core) ?_ ?_ (low_listen w low)
  · rw [tile_listen, tile_gen _ e, k, tile_tens]
    simp only [id_eq, law]
    exact ((fills_refl core).plus_right (fills_zero ..)).plus_left (fills_zero ..)
  · rw [tile_gate, tile_tens, tile_listen]
    exact ((fills_refl core).plus_left (fills_zero ..)).plus_right (fills_zero ..)

private def withZero (P : Lab finiteKit) {B : Lab finiteKit} (u : State G (A.prod B)) :
    State G (A.prod (B.prod P)) :=
  push (.assoc ..) (u ⊗ₑ 0)

omit [Control G] in
private lemma dark_withZero (P : Lab finiteKit) {B : Lab finiteKit}
    (u : State G (A.prod B)) : Dark u (withZero P u) := by
  refine ⟨P,.refl _,?_⟩
  change push (.symm (.assoc ..)) _ = _
  rw [withZero]
  simp

private def turn (e : Gate C.lab (R.prod (D.lab.prod P))) (f : Q → C) :
    Gate (Q.prod C.lab) ((D.lab.prod (Q.prod P)).prod R) :=
  let e' := e.trans (.swap ..)
  let σ : Gate (Q.prod (D.lab.prod P)) (D.lab.prod (Q.prod P)) :=
    ((Gate.assoc ..).symm.trans ((Gate.swap ..).prod (.refl P))).trans (.assoc ..)
  (shear C ⟨f,True.intro⟩).trans ((split Q e').trans (σ.prod (.refl R)))

lemma dawn_listen [Duets] (ht : 0 ≤ t) (e : Gate C.lab (R.prod (D.lab.prod P))) (f : Q → C)
    (k : push e v = anchor G R t ⊗ₑ x ⊗ₑ 0) (low : LowAll v 0)
    {z : A → D} {w : A.prod Q → C}
    (cover : ∀ c, Function.Bijective (fun q => (e (c + f q)).1))
    (res : ∀ a q c, (e (c + w (a,q))).1 = (e (c + f q)).1)
    (dig : ∀ a q c, (e (c + w (a,q))).2.1 = (e (c + f q)).2.1 + z a)
    {y : State G A} (h : Heard D z t x y) :
    Heard C w t v (y ⊗ₑ anchor G Q t) := by
  have u := ((dark_withZero (Q.prod P) (listen D z x)).heard ht y).mpr h
  refine Dawn.heard (e := turn e f) ⟨cover,?_⟩ ht y u
  rw [push_eq_iff]
  let idx := fun i : (A.prod Q).prod C.lab => e (i.2 + f i.1.2)
  let left := tile (fun i => (idx i).1) (anchor G R t)
  let right := tile (fun i => (idx i).2.1 + z i.1.1) x
  refine Fills.ext (c := left * right) ?_ ?_ (low_listen w low)
  · rw [tile_listen, tile_gen _ e, k, tile_tens, tile_tens]
    simp only [id_eq]
    have l : (fun i : (A.prod Q).prod C.lab => (e (i.2 + w i.1)).1) =
        fun i => (idx i).1 := funext fun _ => res ..
    have r : (fun i : (A.prod Q).prod C.lab => (e (i.2 + w i.1)).2.1) =
        fun i => (idx i).2.1 + z i.1.1 := funext fun _ => dig ..
    erw [l, r]
    exact (((fills_refl right).plus_right (fills_zero ..)).mul_left left).plus_left (fills_zero ..)
  · rw [tile_gate, tile_tens, mul_comm, withZero, tile_push, tile_tens, tile_listen]
    exact (((fills_refl right).plus_left (fills_zero ..)).plus_right (fills_zero ..)).mul_left left

end Zoom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Changing marked catalyst
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

open LatticeModifications.Compression

variable {A Q : Lab finiteKit} {H : Geo finiteKit} {D : ALab finiteKit} {t : ℝ}
    {ι B : Type} [AddCommGroup B]

/-- Property of a hot chart extension with section `f`: exact release
still holds. -/
def Amplifies (J : Mark ι B D) (c : Catalyst ι B) (f : Q → G ι B) (t : ℝ)
    (x : State H D.lab) (v : State H c.C.lab) : Prop :=
  ∀ {A : Lab finiteKit} {g : A → G ι B}, (∀ a, g a ∈ J.J) → ∀ {y : State H A},
    Heard D (J.catalyst.q ∘ g) t x y →
    Heard c.C (fun a : A.prod Q => c.q (g a.1 + f a.2)) t v (y ⊗ₑ anchor H Q t)

variable {J : Mark ι B D} {c : Catalyst ι B} {x : State H D.lab}
    {v : State H c.C.lab} {K : ML ι B}

set_option backward.isDefEq.respectTransparency.types false in
private lemma amplify [Control H] [Duets] (ht : 0 ≤ t) (k : c.Covers K J)
    (h : c.Presents v J t x) (low : LowAll v 0)
    {f : Q → G ι B} (rep : Transversal J.J K f) : Amplifies J c f t x v := by
  obtain ⟨R,P,e,he,h⟩ := h
  intro A g hg y hy
  apply Zoom.dawn_listen ht e (c.q ∘ f) h low _ _ _ hy
  · intro d
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, rep.card.trans (he.card k).symm⟩
    intro a b eq
    obtain ⟨j,hj,p⟩ := (he.residue _ _).mp eq
    apply rep.inj
    apply (he.residue_q k (rep.mem a) (rep.mem b)).mp
    exact (he.residue _ _).mpr ⟨j,hj,add_left_cancel (p.trans (add_assoc ..))⟩
  · intro a q d
    apply (he.residue _ _).mpr
    refine ⟨g a, hg a, ?_⟩
    dsimp only [Function.comp_apply]
    rw [k.add _ (k.le (hg a)) _ (rep.mem q), add_assoc, add_comm (c.q (f q))]
  · intro a q d
    simp only [Function.comp_apply]
    rw [k.add _ (k.le (hg a)) _ (rep.mem q), add_comm (c.q (g a)), ← add_assoc,
      J.catalyst_q _ (hg a)]
    exact he.digit (d + c.q (f q)) ⟨g a,hg a⟩

lemma signal_amplifies [Control H] [Duets] (k : c.Covers K J)
    (hv : J.Valid) (cap : Caps D x 0 t) {f : Q → G ι B} (rep : Transversal J.J K f) :
    Amplifies J c f t x (c.signal J t x) := by
  obtain ⟨_,_,_,e⟩ := k.exists_chart hv
  exact amplify cap.le k ⟨_,_,_,e,e.push_signal cap⟩ (k.caps_signal hv cap).lowAll rep

variable [Control H] {C : ALab finiteKit} {J' : Mark ι B C} {x' : State H C.lab}

lemma amplifies [Duets] (hv : J'.Valid) (cap : Caps C x' 0 t)
    (r : Refines J' J t x' x) {f : Q → G ι B} (rep : Transversal J.J J'.J f) :
    Amplifies J J'.catalyst f t x x' :=
  amplify cap.le (hv.models.covers r.period r.le) r.read cap.lowAll rep

lemma dark (hv : J'.Valid) (low : LowAll x' 0) (r : Refines J' J t x' x) (eq : J.J = J'.J)
    {g : A → G ι B} (hg : ∀ a, g a ∈ J.J) :
    Zoom.Dark (listen D (J.catalyst.q ∘ g) x) (listen C (J'.catalyst.q ∘ g) x') := by
  obtain ⟨R,P,e,he,h⟩ := r.read
  have card := he.card (hv.models.covers r.period r.le)
  rw [eq, AddSubgroup.relIndex_self] at card
  have : Subsingleton R := Finite.card_le_one_iff_subsingleton.mp card.le
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  let u : Gate R finiteKit.unit :=
    ⟨⟨fun _ => (), fun _ => r, fun _ => Subsingleton.elim .., fun _ => rfl⟩,True.intro⟩
  let v := (u.prod (.refl (D.lab.prod P))).trans (.unitProd _)
  apply Zoom.dark_listen (e.trans v) _ low
  · intro a d
    erw [Function.comp_apply, Function.comp_apply, J.catalyst_q _ (hg a)]
    exact he.digit d ⟨g a,hg a⟩
  · unfold v
    rw [push_trans, h, push_trans, push_prod, push_refl,
      show push u (anchor H R t) = 0 from Subsingleton.elim .., push_unitProd]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
