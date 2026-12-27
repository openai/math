module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Anchor

/-!
# Playing the band at all addresses

Maps on the anchored slots representing strict maps between bands,
i.e. band morphisms allowing no loss at all depths.
Like recording, here spelling the formula at general dials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 Pin SharedCat Wide LegTwist Band.Hom

variable {C : Context}

/-- Slots at successive widths of note. -/
abbrev string (b : Cabin C) (p : Nat.Primes) (n : ℕ) (a : Spokes) (w : Wrd Unit) (t : ℝ) :=
  (b.radio p n).slot (b.timbre a.root w) (b.notes p a (.finite p) t)

abbrev Tune (b : Cabin C) (p n a w z) :=
  ∀ t, b.string p n a w t ⟶ b.string p n a z t

abbrev cord (D : Sheet C) (a w p n) :=
  (D.music a w p n).band (.finite p)

namespace Covers

variable {b : Cabin C} {p : Nat.Primes} {n : ℕ} {D : Sheet C} {a : Spokes}
variable {w z y : Wrd Unit}

structure Tunes (h : b.Covers D a) (f : b.Tune p n a w z)
    (m : cord D a w p n ⟶ cord D a z p n) : Prop where
  fits : m.Fits 1
  played {t c k l} (x : Dial (.finite p) t c k l) :
    (h.tapeD w p n x).Says (h.tapeD z p n x)
      ((f t).app (plain (b.chord p D a c))) (m.app (fits.refl k) (fits.refl l))

namespace Tunes

variable {h : b.Covers D a} {f g : b.Tune p n a w z}
variable {m m' : cord D a w p n ⟶ cord D a z p n}

lemma id : h.Tunes (fun _ => 𝟙 _) (𝟙 (cord D a w p n)) where
  fits := .id _
  played x := by rw [app_id_self]; exact Tape.says_id _

lemma comp {i : b.Tune p n a z y} {j}
    (r : h.Tunes f m) (s : h.Tunes i j) :
    h.Tunes (fun t => f t ≫ i t) (m ≫ j) where
  fits := r.fits.trans s.fits
  played x := by
    have u := (r.played x).comp (s.played x)
    rw [app_app] at u
    exact u

lemma zero : h.Tunes (fun _ => 0) (0 : cord D a w p n ⟶ cord D a z p n) where
  fits := .zero _ _ _
  played x := by rw [app_zero]; exact Tape.says_zero ..

lemma add (r : h.Tunes f m) (s : h.Tunes g m') : h.Tunes (fun t => f t + g t) (m+m') where
  fits := r.fits.add s.fits
  played x := by
    rw [app_add (r.fits.refl _) (r.fits.refl _) (s.fits.refl _) (s.fits.refl _)]
    exact (r.played x).add (s.played x)

lemma sub (r : h.Tunes f m) (s : h.Tunes g m') : h.Tunes (fun t => f t - g t) (m-m') where
  fits := r.fits.sub s.fits
  played x := by
    rw [app_sub (r.fits.refl _) (r.fits.refl _) (s.fits.refl _) (s.fits.refl _)]
    exact (r.played x).sub (s.played x)

lemma nsmul (r : h.Tunes f m) (k : ℕ) : h.Tunes (fun t => k • f t) (k • m) := by
  induction k with
  | zero => simp only [zero_smul]; exact zero
  | succ k ih => simp only [succ_nsmul]; exact ih.add r

lemma congr (r : h.Tunes f m) (e : ∀ t, f t = g t) : h.Tunes g m :=
  funext e ▸ r

lemma unique (r : h.Tunes f m) (s : h.Tunes g m') (e : ∀ t, f t = g t) : m = m' :=
  ext_strict r.fits s.fits fun k l =>
    let x := dialB (.finite p) k l
    (r.played x).unique (s.played x) (by rw [e])

end Tunes
end Covers

variable {b : Cabin C} {p : Nat.Primes} {n : ℕ} {D : Sheet C} {a : Spokes}
variable {w z : Wrd Unit}

/-- Compatibility on restricting to narrower notes. -/
def Pluck (f : b.Tune p n a w z) :=
  ∀ {t u}, u ≤ t → ∀ r : (b.radio p n).Restr (b.notes p a (.finite p) t) (b.notes p a (.finite p) u),
    (b.radio p n).res _ r ≫ f u = f t ≫ (b.radio p n).res _ r

namespace Pluck

variable {f : b.Tune p n a w z} (s : Pluck f)

def stage : b.Stage p n a w z (.finite p) 0 0 where
  solo t := Sat.ofNat (Functor.whiskerLeft _ (f t))
  narrows e r x y h := by
    have z := NatTrans.congr_app (s e r) (plain x)
    rw [NatTrans.comp_app, NatTrans.comp_app] at z
    erw [Sat.ofNat_app, Sat.ofNat_app, Functor.whiskerLeft_app,
      Functor.whiskerLeft_app, ← Category.assoc, z, Category.assoc,
      Category.assoc]
    congr 1
    exact (NatTrans.naturality ((b.radio p n).res _ r) (homOfLE (plain.monotone' (show x ≤ y by simpa using h)))).symm
  fee := by simp

def cordMap (h : b.Covers D a) : cord D a w p n ⟶ cord D a z p n :=
  s.stage.map h

lemma tunes (h : b.Covers D a) : h.Tunes f (s.cordMap h) where
  fits := by simpa [cordMap] using s.stage.fits h
  played {t c k l} x := by
    have z := (s.stage.broadcasts h).says x x (add_zero _).le
    have e (x) (h : x + 0 ≤ x) :
        (s.stage.solo t).app x x h = (f t).app (plain x) := by
      exact NatTrans.congr_app (Sat.nat_ofNat (Functor.whiskerLeft (LegTwist.slice 0).functor (f t))) x
    rw [e] at z
    exact z

end Pluck

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
