module
public import OAI.NumberTheory.EllipticRank.Engine.Live

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

/-- A wire expression. -/
abbrev Motor.Signal (H : Motor b K) (A : K.Wire) := Expr (H.port A)

variable {x : H.Signal A}

namespace Motor
variable (H)

/-- Postcompose with wire map. -/
def send (f : K.Arr A B) (x : H.Signal A) : H.Signal B := (H.route f).map x

@[legal] theorem legal_send : Legal (@send _ _ _ _ H) := by unfold send; legal

@[simp] theorem send_zero (f : K.Arr A B) : H.send f 0 = 0 := WireMap.map_zero _

@[simp] theorem send_add (f : K.Arr A B) (x y) :
    H.send f (x+y) = H.send f x + H.send f y := WireMap.map_add _ _ _

@[simp] theorem send_neg (f : K.Arr A B) (x) : H.send f (-x) = -H.send f x :=
  WireMap.map_neg _ _

@[simp] theorem send_sub (f : K.Arr A B) (x y) :
    H.send f (x-y) = H.send f x - H.send f y := WireMap.map_sub _ _ _

@[simp] theorem send_id (x) : H.send (Knobs.id A) x = x := by
  ext; simp [send,H.route_id]

@[simp] theorem send_comp (f : K.Arr B C) (k : K.Arr A B) (x) :
    H.send (f.comp k) x = H.send f (H.send k x) := by
  ext; simp [send,H.route_comp]

@[simp] theorem send_plus (f k : K.Arr A B) (x) :
    H.send (f+k) x = H.send f x + H.send k x := by
  ext; simp [send,H.route_add]

@[simp] theorem zero_send (x) : H.send (0 : K.Arr A B) x = 0 := by
  simpa using (H.send_plus (0 : K.Arr A B) 0 x).symm

@[simp] theorem post_send (f : K.Arr A B) (i d x) :
    post i d ⋆ₑ H.send f x = H.send f (post i d ⋆ₑ x) := Op.post_map ..

@[simp] theorem plug_send (f : K.Arr A B) (i x) :
    plug i ⋆ₑ H.send f x = H.send f (plug i ⋆ₑ x) := H.post_send ..

@[simp] theorem hop_send (f : K.Arr A B) (d x) :
    hop d ⋆ₑ H.send f x = H.send f (hop d ⋆ₑ x) := H.post_send ..

theorem ok_eye (hx : b.Good x) : b.Ok {see (H.eye A) 0 x} :=
  Budget.see_ok (H.sense_eye A) (by trop) hx

end Motor

theorem Budget.Good.send (hx : b.Good x) (f : K.Arr A B) : b.Good (H.send f x) :=
  hx.map _ (fun _ => H.safe_route f)

namespace Market

theorem Live.send (p : H.Live o x) (f : K.Arr A B) : H.Live o (H.send f x) :=
  let ⟨_,d,h⟩ := p.cover
  ⟨p.good.send f,_,d,h.map _⟩

theorem Knows.send {g} (p : H.Knows o g {see (H.eye A) 0 x}) (f : K.Arr A B) :
    H.Knows o g {see (H.eye B) 0 (H.send f x)} :=
  p.trans (.free p.right (H.ok_eye (p.good.send f)) (H.wire f p.right (by simp)))

theorem Silent.send (p : H.Silent o {see (H.eye A) 0 x}) (f : K.Arr A B) :
    H.Silent o {see (H.eye B) 0 (H.send f x)} :=
  p.trans ((Knows.refl p.ok).send f)
