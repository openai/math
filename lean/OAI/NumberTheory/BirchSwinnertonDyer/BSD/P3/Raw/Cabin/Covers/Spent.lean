module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Chroma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spectrum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Coat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord

/-!
# Dark test

Increasing the sheet on the root spends the color. In the sensor it is
literally a twist increase.

Consequently, if two sensor formulas on music agree on a zone (Unison),
the actual maps they represent agree after precomposition with the
shade for that zone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers
open _root_.CategoryTheory CategoryTheory P4 Pin Sheet

variable {C : Context} {b : Cabin C} {D E : Sheet C} {a : Spokes}
variable (h : b.Covers D a)
variable (p : Nat.Primes) (n : ℕ) (v : Place ℚ) (k l : ℝ)

abbrev click (D : Sheet C) (a : Spokes) (p n v k l) :
    ((D.wide a (flake p n)).band v).B k l ⟶ ((D.music a 1 p n).band v).B k l :=
  (D.evalB a (flake p n) v k l).hom

lemma rise_click (j : b.Covers E a) (d : D ≤ E) :
    ∃ m, (h.tapeB 1 p n v k l).Recites (j.tapeB 1 p n v k l) m ∧
      click D a p n v k l ≫ m =
        shine d h.valid (flake p n) v k l ≫ click E a p n v k l := by
  have tr : (D.ribbon a).Restrict (E.ribbon a) := ⟨le_rfl,rfl,rfl,d⟩
  have x := D.valid h.valid
  have y := E.valid j.valid
  have g := tr.fits x y v
  refine ⟨_,?_, (shift_evalB (flake p n) (g.refl k) (g.refl l)).symm⟩
  erw [tr.res_app x y]
  exact (h.cladB 1 p v k l).recites_res (j.cladB ..) (inferInstanceAs (Subsingleton Unit))
    ((tr.refines x y).cellB ..) n

variable {p n v k l}

abbrev Played {x y}
    (f : b.stave p n a v (l-k) x ⟶ b.stave p n a v (l-k) y)
    (m : ((D.music a x p n).band v).B k l ⟶ ((D.music a y p n).band v).B k l) :=
  (h.tapeB x p n v k l).Says (h.tapeB y p n v k l) (f.app (b.chord p D a (dBase v k))) m

lemma dark {y} (U : Zones v)
    {f g : b.stave p n a v (l-k) 1 ⟶ b.stave p n a v (l-k) y}
    {m m'} (s : h.Played f m) (s' : h.Played g m')
    (e : Unison U f g) :
    D.shade a (flake p n) v U k l ≫ click D a p n v k l ≫ m =
      D.shade a (flake p n) v U k l ≫ click D a p n v k l ≫ m' := by
  obtain ⟨E,t⟩ := exists_beam D (b.block.subset h.root) U (le_max_right (l-k) 0)
  let j := h.afterBeam t
  obtain ⟨z,r,u⟩ := h.rise_click p n v k l j t.le
  obtain ⟨i,eq⟩ := e.factor (homOfLE r.le.1) (h.chord_patch t p (dBase v k))
  have q := (s.sub s').unique (r.says_map.comp
    ((j.tapeB 1 p n v k l).says_run (h.tapeB y p n v k l) i)) eq
  rw [← sub_eq_zero,← Preadditive.comp_sub,← Preadditive.comp_sub,q,reassoc_of% u]
  rw [← Category.assoc,(D.detects_shade ..).dark _ t (le_max_left ..), Limits.zero_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers
