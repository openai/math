module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Feed

/-!
# Approximate caps

Compared with EN.Caps at 0 and u, we want to allow tiny displacement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab

abbrev temp (G : Geo finiteKit) (A : Type) [Finite A] [Nonempty A] (s : ℝ) : Node G A :=
  anchor G _ s

variable {G : Geo finiteKit} {A B : Type} [Finite A] [Finite B]
  [AddCommGroup A] [AddCommGroup B] {u a b : ℝ} {x : Node G A} {y : Node G B}

lemma Fog.feed_temp (d : Fog G) {s t : ℝ} (h : t ≤ s) (f : A → B) :
    d.feed (temp G A s) (temp G B t) f = 0 := by
  have e : sendBy (lowerWire f) (tandem (temp G A s) (temp G B t)) =
      tandem (temp G A s) (temp G B t) :=
    G.anchor_control (A := ofFinite A) (B := ofFinite B)
      (regate (lowerWire f)) (fun _ _ => rfl) s t h
  rw [feed, shakes, trip,e,d.self]

structure Bracket (x : Node G A) (u a : ℝ) : Prop where
  sends {B : Type} [Finite B] [AddCommGroup B] (f : A →+ B) :
    (clearFog G).feed x (temp G B 0) f ≤ a
  gets {B : Type} [Finite B] [AddCommGroup B] (f : B →+ A) :
    (clearFog G).feed (temp G B u) x f ≤ a

namespace Bracket

lemma of_self (hs : (clearFog G).feed x (temp G A 0) id ≤ a)
    (hg : (clearFog G).feed (temp G A u) x id ≤ a) : Bracket x u (2*a) where
  sends f := by
    refine ((clearFog G).through _ (temp G A 0) _ id f (map_add f)).trans ?_
    rw [Fog.feed_temp _ le_rfl, add_zero]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  gets f := by
    refine ((clearFog G).through _ (temp G A u) _ f id (fun _ _ => rfl)).trans ?_
    rw [Fog.feed_temp _ le_rfl, zero_add]
    exact mul_le_mul_of_nonneg_left hg (by norm_num)

lemma mono (h : Bracket x u a) (hab : a ≤ b) : Bracket x u b where
  sends f := (h.sends f).trans hab
  gets f := (h.gets f).trans hab

lemma pair (hx : Bracket x u a) (hy : Bracket y u b) :
    Bracket (tandem x y) u (a+b) where
  sends f :=
    ((clearFog G).feed_row ..).trans (add_le_add
      (hx.sends (f.comp (.inl ..))) (hy.sends (f.comp (.inr ..))))
  gets f :=
    ((clearFog G).feed_col ..).trans (add_le_add
      (hx.gets ((AddMonoidHom.fst ..).comp f))
      (hy.gets ((AddMonoidHom.snd ..).comp f)))

lemma send (hx : Bracket x u a) (e : A ≃ B) (he : ∀ s t, e (s+t) = e s + e t) :
    Bracket (sendBy e x) u a := by
  let e' : A ≃+ B := ⟨e,he⟩
  constructor
  · intro C _ _ f
    rw [← send_refl (temp ..),
      (clearFog G).feed_transport x _ (f.comp e'.toAddMonoidHom) f e (.refl _) (fun _ _ => rfl)]
    exact hx.sends _
  · intro C _ _ f
    rw [← send_refl (temp ..),
      (clearFog G).feed_transport _ x (e'.symm.toAddMonoidHom.comp f) _ (.refl _) e (fun _ _ => ?_)]
    · exact hx.gets _
    · rw [he]
      exact congrArg (_ + ·) (e.apply_symm_apply _).symm
end Bracket

end OAI.NumberTheory.Langlands.BlochKato.Cal
