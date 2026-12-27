module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Harmony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Samples

/-!
# From harmonizing sensor operations to a local arrow

At a given band, use only notes (not unpinned pitches).
Thus operations need be defined only with some pin;
transition compatibility on narrowing suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 Pin SharedCat Wide

variable {C : Context} (b : Cabin C) (p : Nat.Primes)

def toll (a : Spokes) : Ceiling →+o b.bare p :=
  (SBase.ofOrd p).comp (b.rise a)

lemma chord_add (D a c s) :
    b.chord p D a (c+s) = b.chord p D a c + b.toll p a s := by
  unfold chord top
  rw [map_add (b.rise a), ← add_assoc, map_add]
  rfl

lemma chord_pay (D a) {δ : b.bare p} {s c d}
    (l : δ ≤ b.toll p a s) (e : c + s ≤ d) :
    b.chord p D a c + δ ≤ b.chord p D a d :=
  (add_le_add le_rfl l).trans (by
    rw [← chord_add]
    exact (SBase.ofOrd p).monotone' ((b.top_le ..).mpr e))

abbrev Solo (n : ℕ) (a : Spokes) (w z : Wrd Unit) (ps : _) :=
  (b.radio p n).Aria (b.timbre a.root w) (b.timbre a.root z) ps

abbrev Run (n : ℕ) (a : Spokes) (w z : Wrd Unit) (v : Place ℚ) (δ : b.bare p) :=
  ∀ t, b.Solo p n a w z (b.notes p a v t) δ

structure Stage (n : ℕ) (a : Spokes) (w z : Wrd Unit) (v : Place ℚ)
    (δ : b.bare p) (s : Ceiling) where
  solo : b.Run p n a w z v δ
  narrows {t u : ℝ} (l : u ≤ t) : Sense.Harmonize (solo t) (solo u)
  fee : δ ≤ b.toll p a s

variable {b p} {n : ℕ} {D : Sheet C} {a : Spokes} {w z : Wrd Unit}
variable {v : Place ℚ} {δ : b.bare p} {s : Ceiling}
variable {t u k l i j i' j' k' l' : ℝ} {c d c' d' : Ceiling}

namespace Stage
variable (S : b.Stage p n a w z v δ s) (h : b.Covers D a)

def reel (x : Dial v t c k l) (y : Dial v t d i j) (e : c + s ≤ d) :
    ((D.music a w p n).band v).B k l ⟶ ((D.music a z p n).band v).B i j :=
  (h.tapeD w p n x).run (h.tapeD z p n y) ((S.solo t).app _ _ (b.chord_pay p D a S.fee e))

lemma says_reel (x : Dial v t c k l) (y : Dial v t d i j) (e : c + s ≤ d) :
    (h.tapeD w p n x).Says (h.tapeD z p n y)
      ((S.solo t).app _ _ (b.chord_pay p D a S.fee e)) (S.reel h x y e) := rfl

lemma reel_square
    (x : Dial v t c k l) (y : Dial v t d i j) (e : c + s ≤ d)
    (x' : Dial v u c' k' l') (y' : Dial v u d' i' j') (e' : c' + s ≤ d')
    (f : c ≤ c') (g : d ≤ d') (p₀ : u ≤ t) :
    ((D.music a w p n).band v).tr (x.start x' f) (x.stop x' f p₀) ≫ S.reel h x' y' e' =
      S.reel h x y e ≫
        ((D.music a z p n).band v).tr (y.start y' g) (y.stop y' g p₀) :=
  Sense.Harmonize.sing (S.narrows p₀) (h.restrict_note p n v p₀)
    (h.sings_tr w p n x x' f _) (h.sings_tr z p n y y' g _)
    (S.says_reel h x y e) (S.says_reel h x' y' e')

def samples :
    Samples ((D.music a w p n).band v) ((D.music a z p n).band v) (s v) where
  read k l := S.reel h (dialB v k l) ((dialB v k l).pay s) le_rfl
  narrow {k l i j} f _ len :=
    S.reel_square h (dialB v k l) ((dialB v k l).pay s) le_rfl
      (dialB v i j) ((dialB v i j).pay s) le_rfl
      (dBase_mono v f) (add_le_add (dBase_mono v f) le_rfl) len

def map := (S.samples h).hom

lemma fits : (S.map h).Fits (Toll.shift (s v)) := (S.samples h).fits

lemma allows (l : i ≤ k-s v) : (S.map h).Allows k i := (S.samples h).allows l

lemma reel_pay_mono (x : Dial v t c k l) (x' : Dial v t c' k l) (f : c ≤ c') :
    S.reel h x (x.pay s) le_rfl = S.reel h x' (x'.pay s) le_rfl := by
  simpa using (S.reel_square h x (x.pay s) le_rfl x' (x'.pay s) le_rfl f
    (add_le_add f le_rfl) le_rfl).symm

lemma reel_pay_eq (x : Dial v t c k l) (x' : Dial v t c' k l) :
    S.reel h x (x.pay s) le_rfl = S.reel h x' (x'.pay s) le_rfl :=
  have y : Dial v t (c ⊔ c') k l := x.retop (by simp [x.cap,x'.cap])
  (S.reel_pay_mono h x y le_sup_left).trans (S.reel_pay_mono h x' y le_sup_right).symm

lemma reel_pay (x : Dial v t c k l) :
    S.reel h x (x.pay s) le_rfl =
      (S.map h).app (S.allows h le_rfl) (S.allows h le_rfl) := by
  obtain rfl := x.len
  exact (S.reel_pay_eq h x (dialB ..)).trans ((S.samples h).hom_read k l).symm

lemma reel_app (x : Dial v t c k l) (y : Dial v t d i j) (e : c + s ≤ d) :
    S.reel h x y e = (S.map h).app
      (S.allows h ((x.pay s).start y e)) (S.allows h ((x.pay s).stop y e le_rfl)) := by
  have g := S.reel_square h x (x.pay s) le_rfl x y e le_rfl e le_rfl
  rw [reel_pay, Band.Hom.app_tr] at g
  simpa using g

end Stage

namespace Covers

structure Broadcasts (h : b.Covers D a) (s : Ceiling) (solo : b.Run p n a w z v δ)
    (m : (D.music a w p n).band v ⟶ (D.music a z p n).band v) : Prop where
  fee : δ ≤ b.toll p a s
  allows {k i : ℝ} : i ≤ k-s v → m.Allows k i
  «says» {t : ℝ} {c d : Ceiling} {k l i j : ℝ} (x : Dial v t c k l) (y : Dial v t d i j) (e : c + s ≤ d) :
    (h.tapeD w p n x).Says (h.tapeD z p n y) ((solo t).app _ _ (b.chord_pay p D a fee e))
      (m.app (allows ((x.pay s).start y e)) (allows ((x.pay s).stop y e le_rfl)))

end Covers

lemma Stage.broadcasts (S : b.Stage p n a w z v δ s) (h : b.Covers D a) :
    h.Broadcasts s S.solo (S.map h) where
  fee := S.fee
  allows := S.allows h
  «says» x y e := S.reel_app h x y e ▸ S.says_reel h x y e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
