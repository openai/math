module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.Spent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spectrum

/-!
# Recording strict maps

Via families indexed by the width. To prove two maps agree after
precomposition at Laurentian level with an act-spot, show their
records agree on that zone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 Pin Wide Band.Hom

variable {C : Context} {b : Cabin C} {a : Spokes} {D : Sheet C}
variable {p : Nat.Primes} {n : ℕ} {v : Place ℚ} {x y z : Wrd Unit}

abbrev Staves (b : Cabin C) (p n a v x y) :=
  ∀ t, b.stave p n a v t x ⟶ b.stave p n a v t y

namespace Covers

structure Recorded (h : b.Covers D a) (f : b.Staves p n a v x y)
    (m : (D.music a x p n).band v ⟶ (D.music a y p n).band v) : Prop where
  fits : m.Fits 1
  played (k l : ℝ) : h.Played (f (l-k)) (m.app (fits.refl k) (fits.refl l))

variable {h : b.Covers D a}

namespace Recorded
variable {f : b.Staves p n a v x y}
variable {m : (D.music a x p n).band v ⟶ (D.music a y p n).band v}

lemma comp {g : b.Staves p n a v y z} {i}
    (r : h.Recorded f m) (s : h.Recorded g i) :
    h.Recorded (fun t => f t ≫ g t) (m ≫ i) where
  fits := r.fits.trans s.fits
  played k l := by
    have w := (Tape.Says.comp (r.played k l) (s.played k l))
    rw [app_app] at w
    exact w

lemma id :
    h.Recorded (fun _ => 𝟙 _) (𝟙 ((D.music a x p n).band v)) where
  fits := .id _
  played k l := by rw [app_id_self]; exact Tape.says_id _

lemma sum {ι : Type*} [Fintype ι] {f : ι → b.Staves p n a v x y} {m : ι → _}
    (r : ∀ i, h.Recorded (f i) (m i)) :
    h.Recorded (fun t => ∑ i, f i t) (∑ i, m i) where
  fits := .sum _ _ (fun i => (r i).fits)
  played k l := by
    rw [app_sum _ _ (fun i => (r i).fits.refl k) (fun i => (r i).fits.refl l),Played]
    simp
    exact Tape.Says.sum (fun i => (r i).played k l)

lemma nsmul (r : h.Recorded f m) (d : ℕ) :
    h.Recorded (fun t => d • f t) (d • m) := by
  simpa using sum (fun _ : Fin d => r)

end Recorded

variable {u : Wheel C (.laur v)} {h : b.Covers D u.val}

abbrev clip (D : Sheet C) (u : Wheel C (.laur v)) (p n) :
    ((D.wide u.val (flake p n)).band v) ⟶ ((D.music u.val 1 p n).band v) :=
  (D.connect u.val (flake p n)).hom.localMap v

lemma Recorded.spot (U : Zones v)
    {f g : b.Staves p n u.val v 1 y} {m m'}
    (r : h.Recorded f m) (s : h.Recorded g m')
    (e : ∀ t, Unison U (f t) (g t)) :
    D.act u (spot (flake p n) v U u.val.root) ≫ (clip D u p n).mapL ≫ m.mapL =
    D.act u (spot (flake p n) v U u.val.root) ≫ (clip D u p n).mapL ≫ m'.mapL := by
  rw [Sheet.act_spot,← mapL_comp (clip ..),← mapL_comp,← mapL_comp (clip ..),← mapL_comp]
  congr 1
  have a := D.eye_fits u.val (flake p n) v U
  have d : (clip D u p n).Fits 1 := D.fits_connect_hom u.val _ v
  have t := d.trans r.fits
  have t' := d.trans s.fits
  refine ext_strict (a.trans t) (a.trans t') fun k l => ?_
  rw [← app_app (a.refl k) (a.refl l) (t.refl k) (t.refl l),
    ← app_app (a.refl k) (a.refl l) (t'.refl k) (t'.refl l),
    ← app_app (d.refl k) (d.refl l) (r.fits.refl k) (r.fits.refl l),
    ← app_app (d.refl k) (d.refl l) (s.fits.refl k) (s.fits.refl l)]
  erw [Sheet.connect_app]
  exact h.dark U (r.played k l) (s.played k l) (e _)

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
