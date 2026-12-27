module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinSweep

/-!
# Dial addresses of fixed width

We keep endpoints flexible so that widths coincide on both sides
of an operation, even when it is homogeneous of nonzero degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 Pin

structure Dial (v : Place ℚ) (t : ℝ) (c : Ceiling) (k l : ℝ) : Prop where
  cap : c v = -k
  len : t = l-k

variable {v : Place ℚ} {t u : ℝ} {c d : Ceiling} {k l i j : ℝ}

namespace Dial

lemma right (x : Dial v t c k l) : l = t - c v := by rw [x.len,x.cap]; abel
lemma left (x : Dial v t c k l) : k = -c v := by rw [x.cap,neg_neg]

lemma start (x : Dial v t c k l) (y : Dial v u d i j) (e : c ≤ d) : i ≤ k := by
  rw [x.left,y.left]
  exact neg_le_neg (e v)

lemma stop (x : Dial v t c k l) (y : Dial v u d i j) (e : c ≤ d) (w : u ≤ t) : j ≤ l := by
  rw [x.right,y.right]
  exact sub_le_sub w (e v)

lemma pay (x : Dial v t c k l) (s : Ceiling) :
    Dial v t (c+s) (k-s v) (l-s v) where
  cap := by rw [Finsupp.add_apply,x.cap]; abel
  len := by rw [x.len]; abel

lemma retop (x : Dial v t c k l) (e : d v = c v) : Dial v t d k l :=
  ⟨e.trans x.cap,x.len⟩

end Dial

abbrev dBase (v : Place ℚ) (k : ℝ) : Ceiling := Finsupp.single v (-k)

lemma dBase_mono (v) (e : i ≤ k) : dBase v k ≤ dBase v i :=
  Finsupp.single_le_single.mpr (neg_le_neg e)

lemma dialB (v) (k l : ℝ) : Dial v (l-k) (dBase v k) k l :=
  ⟨Finsupp.single_eq_same,rfl⟩

lemma dialTop (v) (c : Ceiling) (t : ℝ) : Dial v t c (-c v) (t-c v) :=
  ⟨(neg_neg _).symm,by abel⟩

namespace Covers

variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes}
variable (h : b.Covers D a) (w : Wrd Unit) (p : Nat.Primes)

@[instance_reducible] def album (x : Dial v t c k l) :
    Album b.W () p (b.beatR p D a w v c t) (((D.song a w).band v).B k l) :=
  x.len ▸ h.albumR w p l x.cap

variable (n : ℕ)

abbrev tapeD (x : Dial v t c k l) :
    Tape (b.micProbe p n) ((b.beatR p D a w v c t).on (W := b.W) () n)
      (((D.music a w p n).band v).B k l) :=
  (h.album w p x).tape n

lemma sings_tr (x : Dial v t c k l) (y : Dial v u d i j) (e : c ≤ d) (f : j ≤ l) :
    (h.tapeD w p n x).Recites (h.tapeD w p n y)
      (((D.music a w p n).band v).tr (x.start y e) f) := by
  obtain ⟨xc,rfl⟩ := x; obtain ⟨yd,rfl⟩ := y
  exact h.recites_tr w p n xc yd e _ f

lemma sings_read (y : Dial v t d i j) (hc : D.ClearTop a w c)
    (e : c ≤ d) (f : i ≤ -c v) :
    (h.tapeE w p n hc).Recites (h.tapeD w p n y)
      ((D.music a w p n).read v j hc f) := by
  obtain ⟨yd,rfl⟩ := y
  exact h.recites_read w p n j hc e yd f

include h

lemma restrict_note (v) (e : u ≤ t) :
    (b.radio p n).Restr (b.notes p a v t) (b.notes p a v u) :=
  let x := dialTop v 0 t
  let y := dialTop v 0 u
  (h.sings_tr 1 p n x y le_rfl (x.stop y le_rfl e)).restr

lemma restrict_pin (hc : D.ClearTop a w c) (v t) :
    (b.radio p n).Restr (b.pitches p a) (b.notes p a v t) :=
  (h.sings_read w p n (dialTop v c t) hc le_rfl le_rfl).restr

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
