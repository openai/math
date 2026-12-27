module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Baseline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Iris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Symbols
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Pure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Reciprocity

/-!
# Single-tile pure classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate Sing CategoryTheory Garden Polar Edge PathMark Waterline
open scoped Common.Analytic

namespace Octave

attribute [local instance] tall_double

variable {D L t : ℕ} [Tall D] [Tall L] {P : Tile D}

structure Droplet (x : (vine D t).B here ℚ) (P : Tile D) : Prop where
  twice : Twice x
  fits : ∃ α, Shape _ (t+1) x α ∧ Fits (book D t here) α (dot P)

lemma fits_deck {α} (hf : Fits (book D t here) α (dot P)) (g : Label D) :
    Fits (book D t here) (aPull (deck g t) α) (dot (display g P)) := by
  exact hf.pull g ((deck g t).hol_pt here).smooth fun M x hx ↦ by
    rw [book_ch,book_ch]
    exact deck_ch _ _ _ hx _

private lemma deck_thick {k : ℕ} (e : L = D*k) (d : D ∣ L)
    {x α} (hx : Shape _ (t+1) x α)
    (hf : Fits (book L t here) α (dot (thick e P)))
    (g : (redLabel d).ker) :
    (deck g.val t).B here ℚ x = x := by
  have e' : display g.val (thick e P) = thick e P := by
    apply mark_injective
    simpa [show redLabel d g.val = 1 from g.prop, spot, display_def] using spot_thick e g.val P
  have h := fits_deck hf g.val
  rw [e'] at h
  exact (hx.pull _).left ((h.unique hf).symm ▸ hx)

private lemma exists_droplet (t) (hp : P ≠ 0) :
    ∃ x : (vine D t).B here ℚ, Droplet x P := by
  have d : D ∣ D*2 := dvd_mul_right _ _
  have e : D*2 = D*2 := rfl
  obtain ⟨α,⟨⟨x,hx⟩,hm⟩,hf⟩ :=
    (symbols Shape.store Tall.tall (family (D*2) t)).pure e (by decide) hp
  have h := hx.minted _ hm
  obtain ⟨β,hb⟩ := lifts h
  let q : ℚ := ((2:ℕ):ℚ)^t
  have hq : q ≠ 0 := by dsimp [q]; positivity
  let y := q⁻¹ • valueB (lower d β)
  have e' : (down d t).B here ℚ y = q⁻¹ • x := by
    dsimp only [y]
    rw [map_rat_smul, value_lower d, hb]
    rw [hb]
    exact deck_thick e d hx hf
  have hy : Twice y := by
    rw [Twice, e']
    exact (family (D*2) t).mintedB.smul_mem _ h
  obtain ⟨γ,hg⟩ := Shape.exists_shape hy.precious
  refine ⟨y,hy,_,hg,?_⟩
  apply (fits_down e d ((down d t).hol_pt here).smooth
    (fun M _ hz ↦ down_book d here M hz) hp γ).mp
  have hh := (hg.pull (down d t)).smul q
  rw [e', smul_inv_smul₀ hq] at hh
  rwa [← hx.right hh]

lemma Droplet.ray {x : (vine D t).B here ℚ} (hx : Droplet x P) :
    (family D t).Ray (dot P) x := by
  obtain ⟨_,h,hf⟩ := hx.fits
  exact ⟨h.precious.deg,hx.twice.signed,⟨_,h.high.cycle,h.high.deg,hf,h.per⟩,h.precious.gal⟩

theorem droplet (t) (hp : P ≠ 0) : Droplet (raw t P) P := by
  obtain ⟨_,hx⟩ := exists_droplet t hp
  rwa [raw_eq hx.ray]

lemma raw_twice (hp : P ≠ 0) : Twice (raw t P) := (droplet t hp).twice

lemma raw_shape {α} (hf : Fits (book D t here) α (dot P)) :
    Shape _ (t+1) (raw t P) α := by
  have hp : P ≠ 0 := by
    rintro rfl
    simpa using hf.zero
  obtain ⟨β,h,hg⟩ := (droplet t hp).fits
  rwa [hf.unique hg]

lemma raw_deck (t) (hp : P ≠ 0) (g : Label D) :
    (deck g t).B here ℚ (raw t P) = raw t (display g P) := by
  obtain ⟨_,h,hf⟩ := (droplet t hp).fits
  exact (h.pull _).left (raw_shape (fits_deck hf g))

end Octave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
