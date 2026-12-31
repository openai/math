module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Drum

/-!
# Contact payment

Receipt on a belt along the home widths. The contacts have sky
coordinates in a live set. `Coupon` costs a particular shear between two
bags, in any seating arrangement. Coupons are sufficiently robust to
compare triple costs later; we only need them for the terminal moves in
covering a shear.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump EN Lab _root_.Filter Grant

variable {d : Drum} {b a : Bands d} {L A T : Line}

/-- Contact fields. -/
abbrev Rayset (d : Drum) (k : ℕ) := Sky (d.G k)

abbrev Beam (d : Drum) (A T : Line) := ∀ k, Rayset d k → A k →+ T k
abbrev Belts (b a : Bands d) := ∀ k, Belt (b k) (a k)

abbrev Seats (d : Drum) (L : Line) := ∀ k, Node (d.Y k) (L k)
abbrev Pilots (d : Drum) (L : Line) := ∀ k, Rayset d k → Equiv.Perm (L k)

abbrev Valid (w : Belts b a) (s : ℕ → Scale) :=
  ∀ᶠ k in home.f, (w k).Valid (s k)

abbrev Active (w : Belts b a) (r : ∀ k, Rayset d k) :=
  ∀ᶠ k in home.f, (w k).Live (r k)

variable (v : Grant home) (w : Belts b a) (s : ℕ → Scale) (r : Seats d L)

def Paid (g : Pilots d L) :=
  v.Pays (fun k => (d.P k).ticket (s k) (w k) (r k) (fun i => regate (g k i)))

structure Studio : Prop where
  floor : v.Pays (fun k => s k (-100))
  rates : ∀ᶠ k in home.f, (d.P k).Rates (s k) (w k) (r k)

variable {v w s r}

namespace Studio
variable (t : Studio v w s r) {g h f : Pilots d L}
include t

lemma trans (c : Paid v w s r g) (d : Paid v w s r h) :
    Paid v w s r (fun k i => (g k i).trans (h k i)) :=
  (Pays.add c d).pay (t.rates.mono fun k a =>
    a.trans (fun i => regate (g k i)) (fun i => regate (h k i)))

lemma symm (c : Paid v w s r g) :
    Paid v w s r (fun k i => (g k i).symm) :=
  Pays.congr c (t.rates.mono fun _ a => (a.symm _).symm)

lemma live (c : Paid v w s r g)
    (e : ∀ᶠ k in home.f, ∀ i, (w k).Live i → g k i = h k i) :
    Paid v w s r h :=
  Pays.congr c ((t.rates.and e).mono fun _ ⟨a,b⟩ => a.live (fun i hi => congrArg _ (b i hi)))

lemma conjugate (hg : Paid v w s r g) (hf : Paid v w s r f)
    (e : ∀ᶠ k in home.f, ∀ i, (w k).Live i →
      ∀ j, g k i (f k i j) = f k i (h k i j)) :
    Paid v w s r h :=
  t.live (t.trans (t.trans hf hg) (t.symm hf)) (e.mono fun k a i hi =>
    Equiv.ext fun _ => by simp [a i hi])

lemma comm (hg : Paid v w s r g) (hf : Paid v w s r f)
    (e : ∀ k i j, f k i (g k i (h k i j)) = g k i (f k i j)) :
    Paid v w s r h :=
  t.live (t.trans (t.trans hf hg) (t.symm (t.trans hg hf))) (.of_forall fun k i _ =>
    Equiv.ext fun j => by rw [Equiv.trans_apply,Equiv.trans_apply,←e]
                          simp)

omit t in
lemma skies (d : Drum) (k) : Nonempty (Rayset d k) :=
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let x : Phase (d.G k) p := ⟨1,le_rfl,logPrime_pos _⟩
  ⟨⟨p,x,x⟩⟩

lemma cheap
    (c : ∀ i, Active w i →
      v.Pays (fun k => cost (clearFog _) (r k) (g k (i k)))) :
    Paid v w s r g := by
  have : ∀ k, Nonempty (Rayset d k) := skies d
  have z : Funded v (fun k i => cost (clearFog _) (r k) (g k i)) (fun k i => (w k).Live i) :=
    Funded.of_range (fun k => (Set.finite_range (cost (clearFog _) (r k))).subset
      (fun _ ⟨_,e⟩ => ⟨_,e⟩)) c
  rcases z.nonneg with ⟨_,hv,hn,b⟩
  exact (hv.add t.floor).pay ((t.rates.and b).mono fun k ⟨u,a⟩ => u.generic (hn k) a)

lemma reverse (e : ∀ᶠ k in home.f, (w k).Reverse (s k)) (g : ∀ k, (b k).Cell → Equiv.Perm (L k))
    (c : Paid v w s r (fun k i => g k ((w k).l i))) :
    v.Pays (fun k => buzz (d.P k) (b k) (r k) (g k)) :=
  (Pays.add c t.floor).pay ((t.rates.and e).mono fun _ ⟨u,e⟩ => u.reverse e _)

end Studio

/-- How to evaluate a shear on a larger arrangement of seats. -/
structure Chair (x : Carton d A) (y : Carton d T) (r : Seats d L) where
  sit (k) : (A k →+ T k) → Equiv.Perm (L k)
  equal k f fog : cost fog (r k) (sit k f) = (x k).give (y k) fog f

lemma Chair.buzz {x : Carton d A} {y : Carton d T} (j : Chair x y r)
    (b : Bands d) (f : Cells b A T) (k) :
    buzz (d.P k) (b k) (r k) (fun i => j.sit k (f k i)) =
      hiss _ (b k) (x k) (y k) (f k) :=
  loud_congr _ fun _ _ => j.equal ..

def Coupon (v : Grant home) (w : Belts b a) (x : Carton d A)
    (y : Carton d T) (f : Beam d A T) :=
  ∀ ⦃s L⦄ ⦃r : Seats d L⦄, Studio v w s r → ∀ j : Chair x y r,
    Paid v w s r (fun k i => j.sit k (f k i))

namespace Coupon

variable {x : Carton d A} {y : Carton d T} {f g : Beam d A T}

lemma congr (h : Coupon v w x y f)
    (e : ∀ᶠ k in home.f, ∀ i, (w k).Live i → f k i = g k i) :
    Coupon v w x y g :=
  fun _ _ _ t j => t.live (h t j) (e.mono fun _ a i hi => congrArg _ (a i hi))

lemma localizes (h : ∀ i, Active w i → Sings v x y (fun k => f k (i k))) :
    Coupon v w x y f :=
  fun _ _ _ t j => t.cheap fun i hi =>
    Pays.congr (h i hi) (.of_forall fun _ => (j.equal ..).symm)

lemma left {u} (h : Sounds v x y b u) :
    Coupon v w x y (fun k i => u k ((w k).l i)) :=
  fun _ _ _ t j => (Pays.add h t.floor).pay (t.rates.mono fun k m => by
    rw [←j.buzz b u]
    exact m.left (fun i => regate (j.sit k (u k i))))

lemma right {u} (h : Sounds v x y a u) :
    Coupon v w x y (fun k i => u k ((w k).r i)) :=
  fun _ _ _ t j => (Pays.add h t.floor).pay (t.rates.mono fun k m => by
    rw [←j.buzz a u]
    exact m.right (fun i => regate (j.sit k (u k i))))

lemma third {o : Bands d} {c : ∀ k, Rayset d k → (o k).Cell} {C} {u}
    (z : ∀ᶠ k in home.f, (w k).Third (o k) (c k) C) (h : Sounds v x y o u) :
    Coupon v w x y (fun k i => u k (c k i)) :=
  have nn : 0 ≤ C := z.exists.choose_spec.nonneg
  fun _ _ _ t j => ((Pays.times h C nn).add t.floor).pay ((t.rates.and z).mono fun k ⟨m,a⟩ => by
    rw [←j.buzz o u]
    exact m.third a (fun i => regate (j.sit k (u k i))))
end Coupon

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
