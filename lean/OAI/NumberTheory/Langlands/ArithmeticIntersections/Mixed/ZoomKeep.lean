module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowScale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AtlasScale
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Zoom-derived motions pass along a Relay and rescale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

variable {I : Type} {U : UFrame I}

theorem win_ampWin [GoodModelAPI] {R : I → Arith} {S : Arith} {p : Passage U R S}
    {v : ∀ i, (R i).Place} {w : S.Place} (b : PlaceBridge p v w)
    {X Z : ∀ i, (R i).Bundle} {X' Z' : S.Bundle}
    (j : Bridge p Z Z') (k : Bridge p X X')
    {a t : ℝ} (s : ∀ i, Win (v i) a t (X i)) :
    b.win (j.tensor k) a t (fun i => ampWin (v i) a t (Z i) _ (s i)) =
      ampWin w a t Z' _ (b.win k a t s) := by
  let m := p.model
  let z := j.good m
  let x := k.good m
  let h := b.windowFrame m a t
  have ha : (x.tensor h).Tor := b.reduce_tor m k a t
  have ht : ((z.tensor x).tensor h).Tor := by
    have e := b.reduce_tor m (j.tensor k) a t
    unfold PlaceBridge.reduceFrame at e
    rw [Bridge.good_tensor] at e
    exact e
  have hi : (z.tensor (x.tensor h)).mor ((z.tensor x).tensor h)
      (fun _ => (tAssoc _ _ _).inv) = (tAssoc _ _ _).inv := by
    have hi : ((z.tensor x).tensor h).morIso (z.tensor (x.tensor h))
        (fun _ => tAssoc _ _ _) = tAssoc _ _ _ := by
      apply IsoA.ext
      exact z.mor_tAssoc x h
    exact congrArg IsoA.inv hi
  rw [b.win_eq m, b.win_eq m]
  unfold PlaceBridge.reduceFrame ampWin
  rw [Bridge.good_tensor]
  have hs := (ha.tensor_left z).sub_push ht (fun _ => (tAssoc _ _ _).inv)
    (fun i => (tLeft (Z i).obj).sub (s i))
  rw [hi, ha.sub_left z s] at hs
  exact hs

theorem zoom_along [GoodModelAPI] {A : I → Base} {B : Base}
    {s : ∀ i, Spindle (A i).R} {u : Spindle B.R} (r : Base.Relay U A B)
    (k : Spindle.Thread r.p s u Set.univ)
    (d : ∀ i, Flow (A i) (s i))
    (c : ℝ) {Z : ∀ i, (A i).R.Bundle} {Z' : B.R.Bundle} (j : Bridge r.p Z Z')
    (w : ℝ) (h : 0 ≤ zoomFactor c * w) (p : Nat.Primes)
    {F : GField} (ι : F →+* Cp p) (f : Request F) (y t) :
    (r.prime p).win (j.tensor (k.bridge (zoomFactor c * w) h)) 0 t
        (fun i => (((d i).zoom c (Z i)).stream w p ι f).win y t) =
      (((Flow.along r k d).zoom c Z').stream w p ι f).win y t := by
  simp only [Flow.zoom, Stream.amp, Flow.along, dite_eq_left h]
  exact win_ampWin (r.prime p) j (k.bridge _ h) _

private theorem push_swap {R : Arith} (Z : R.Bundle) (X : R.C)
    {A B : R.C} (f : Mor A B) (s : Sb (X ⊗ₒ A)) :
    (aid _ ⊗ₐ f).push ((tAssoc Z.obj X A).inv.push ((tLeft Z.obj).sub s)) =
      (tAssoc _ _ _).inv.push ((tLeft Z.obj).sub ((aid X ⊗ₐ f).push s)) := by
  rw [(R.exact_left Z.obj).sub_push, ← Mor.seq_push, ← Mor.seq_push]
  congr 1
  simpa using! (tAssoc_inv_nat (aid Z.obj) (aid X) f).symm

theorem scale_ampWin {R : Arith} (v : R.Place)
    (d : {r : ℝ // 0 < r}) {a b a' b' : ℝ}
    (ha : d * a = a') (hb : d * b = b')
    (Z X : R.Bundle) (s : Win v a b X) :
    ((v.scales_scale d).reduceIso ha hb (Z.tensor X).obj).hom.push (ampWin v a b Z X s) =
      ampWin (v.scale d) a' b' (Z.scale d) (X.scale d)
        (((v.scales_scale d).reduceIso ha hb X.obj).hom.push s) := by
  have h (A : R.C) :
      ((v.scales_scale d).reduceIso ha hb A).hom =
        aid A ⊗ₐ ((v.scales_scale d).windowIso ha hb).hom :=
    Mor.aid_seq _
  rw [h, h]
  exact push_swap Z X.obj _ s

theorem Glass.request_comm (g h : Glass) {F} (f : Request F) :
    g.request (h.request f) = h.request (g.request f) := by
  simp only [Glass.request, add_right_comm f.x h.shift g.shift, mul_left_comm g.a h.a, g.read_comm h]

theorem zoom_scale {B : Base} {s : Spindle B.R} (f : Flow B s)
    (c : ℝ) (Z : B.R.Bundle) (d : {r : ℝ // 0 < r})
    (w : ℝ) (p : Nat.Primes) {F : GField} (ι : F →+* Cp p) (r : Request F)
    (y t) :
    (((f.zoom c Z).scale d).stream w p ι r).win y t =
      (((f.scale d).zoom c (Z.scale d)).stream w p ι r).win y t := by
  simp only [Flow.scale, Flow.zoom, Stream.scale, Stream.amp]
  rw [Glass.request_comm]
  exact scale_ampWin _ _ _ _ _ _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
