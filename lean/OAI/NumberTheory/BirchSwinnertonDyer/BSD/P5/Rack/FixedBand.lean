module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.PrismBandSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BettiConnection

/-!
# Fixed-center pond on a good finite-place band

Unlike the meromorphic pond we can take the whole band as a Pond:
fixed centers, all tests short at this prime, removal fees elsewhere.
No control required for the algebraic results.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P5.Rack

open P4 Ribbon

variable {r : Rack} {a b : Test r}

lemma pier_clip (C : Context) (x : Wrd Unit) {s} (h : a.Clip b s) :
    (pier C x a).Clip (pier C x b) s :=
  ⟨pier_shrink C x h.toShrink,h.sector,
    fun t ht i hi _ => h.plateau t ht.2 i ((pier_leaf ..).mp hi)⟩

lemma pier_times (C : Context) (x : Wrd Unit) (a : Test r) :
    (pier C x a).times = a.times := by
  ext t
  exact ⟨fun h i hi => (h i hi).choose_spec,fun h i hi => ⟨1,h i hi⟩⟩

namespace Dock

variable {C : Context} {p : Nat.Primes} {M : Type} {d : M → Paddle C.R.b}
variable (g : Dock C r p d) (x : Wrd Unit) (k l : ℝ)

abbrev prism (a : Test r) :=
  (g.valid x a).bandPrism (g.shortAt x a) k l

/-- The fixed-center pond evaluated on this band. -/
@[instance_reducible] def fixed : Pond r.domain (fun m => (d m).w) (Log.Raw C.R.A) where
  obj a := (pier C x a).bandObj C (port p k l)
  arr h := (g.clear x h).run (port p k l)
  cut a := (g.prism x k l a).cut
  inv h := (g.valid x _).bandUnclip (g.valid x _) (g.shortAt x _) k l (pier_clip C x h)
  remove m _ _ _ _ h := (g.clear_remove x m h).run (port p k l)

lemma fixed_arr (h : a ≤ b) :
    (g.fixed x k l).arr h = bandRes C (pier C x a) (pier C x b) (port p k l) :=
  (g.strict x h).run _

lemma fixed_laws : (g.fixed x k l).Laws where
  arr_refl a := (g.fixed_arr ..).trans (bandRes_self (g.valid x a) _)
  arr_trans h j := by
    rw [fixed_arr,fixed_arr,fixed_arr]
    exact ((g.strict x h).comp _ (g.strict x j)).symm
  cut_empty a := (g.prism x k l a).empty
  cut_univ a := (g.prism x k l a).univ
  cut_inter {a} _ _ := (g.prism x k l a).inter
  cut_compl {a} _ h := by
    have e := (g.prism x k l a).compl h
    rw [(g.prism x k l a).univ] at e
    exact e
  support {a} _ h e := (g.valid x a).bandPrism_supported (g.shortAt x _) k l h
    ((pier_times C x a).symm ▸ e)
  arr_cut h _ hs := (((g.valid x _).chromatic_restrict (g.valid x _)
    (pier_restrict C x h) hs p).app (g.shortAt x _) (g.shortAt x _) ..).symm
  arr_inv h := (g.valid x _).trim_bandUnclip (g.valid x _) (g.shortAt x _) k l (pier_clip C x h)
  inv_arr h := (g.valid x _).bandUnclip_trim (g.valid x _) (g.shortAt x _) k l (pier_clip C x h)
  section_remove m _ _ _ _ h :=
    (Clear.run_comp (port p k l) (g.clear x h.le) (g.clear_remove x m h)).trans <|
      (Clear.run_congr _ _ (.id _ _ _)
        ((h.applies x).retract (g.valid x _) (g.valid x _))).trans (Clear.run_id ..)
  remove_arr m _ _ _ _ _ _ h h' a b :=
    Clear.square (port p k l)
      (g.clear_remove x m h) (g.clear x a)
      (g.clear x b) (g.clear_remove x m h')
      ((g.ride x m h h').restrict (pier_restrict C x b) (pier_restrict C x a))
  remove_cut m _ _ _ _ h _ hs := (((g.valid x _).chromatic_remove (g.valid x _)
    (g.run x m h).toFits hs (g.shortAt x _)).app (g.shortAt x _) (g.shortAt x _) ..).symm
  remove_comm m n _ _ _ _ _ _ _ _ h h' f f' :=
    Clear.square (port p k l)
      (g.clear_remove x m h') (g.clear_remove x n f)
      (g.clear_remove x n f') (g.clear_remove x m h)
      (Branch.Square.comm ⟨(g.run x m h').toFits,(g.run x n f').toFits,
        (g.run x n f).toFits,(g.run x m h).toFits⟩
        (g.valid ..) (g.valid ..) (g.valid ..) (g.valid ..))

lemma fixed_split : (g.fixed x k l).Split :=
  fun _ _ h => (g.valid x _).bandTrim_split (g.valid x _) p k l (pier_shrink C x h)

lemma cube : CubeRack C.R.b (g.fixed x k l) where
  pos := C.R.b_pos
  laws := g.fixed_laws x k l
  split := g.fixed_split x k l
  critical h := by
    rw [fixed_arr]
    exact (g.coincide x h).iso _
  leafMass {a b j} h _ hs := by
    rw [← pier_mass (C:=C) x b j]
    exact (g.valid x a).bandPrism_leaf (g.valid x b)
      (g.shortAt x a) k l (g.shortAt x b) h.face h.fresh h.center.symm
      (fun i hi => funext fun _ => (h.wind ((pier_leaf ..).mp hi)).symm)
      rfl (fun _ _ => rfl) (fun _ _ => rfl) hs

variable {x} {y : Wrd Unit} {k l} {k' l' : ℝ}

/-- Make a natural transformation. -/
@[instance_reducible]
def fixedHom
    (f : ∀ a, (g.fixed x k l).obj a ⟶ (g.fixed y k' l').obj a)
    (arr : ∀ {a b} (h : a ≤ b), (g.fixed x k l).arr h ≫ f b = f a ≫ (g.fixed y k' l').arr h)
    (cut : ∀ a s, IsSector a.face s →
      (g.fixed x k l).cut a s ≫ f a = f a ≫ (g.fixed y k' l').cut a s)
    (rem : ∀ m {a b : Test r} {i j} (h : a.Cover b i j (d m).w),
      (g.fixed x k l).remove m h ≫ f a = f b ≫ (g.fixed y k' l').remove m h) :
    g.fixed x k l ⟶ g.fixed y k' l' where
  app := f
  naturality e := by
    cases e with
    | arr h => exact arr h
    | cut s hs => exact cut _ s hs
    | inv s h =>
      rw [Pond.step,Pond.step]
      have := g.fixed_split x k l h.toShrink
      rw [← cancel_epi ((g.fixed x k l).arr h.le),← Category.assoc,
        (g.fixed_laws ..).arr_inv,cut _ _ h.sector,← Category.assoc _ (f _),
        arr,Category.assoc,(g.fixed_laws ..).arr_inv]
    | remove m _ _ h => exact rem m h

section
variable {f : Matrix y.ι x.ι ℤ}

include g in
lemma clear_paint (u : Wrd.Unary x y f) (a : Test r) :
    Clear (paint C (pier C x a) (pier C y a) f) (.finite p) :=
  (paints_unary (g.nominal a) u).fits _

@[instance_reducible] def colored (u : Wrd.Unary x y f) (k l) :
    g.fixed x k l ⟶ g.fixed y k l :=
  g.fixedHom
    (fun a => (g.clear_paint u a).run (port p k l))
    (fun {a b} h => Clear.square (port p k l)
      (g.clear x h) (g.clear_paint u b) (g.clear_paint u a) (g.clear y h)
      (paint_res_same_root (g.strict x h).toLink (g.strict y h).toLink
        (paints_unary (g.nominal a) u) (paints_unary (g.nominal b) u)
        (Test.root a |>.trans (Test.root b).symm)).symm)
    (fun a _ hs => ((g.nominal a).chromatic_paint u hs (g.shortAt x a)).app
      (g.shortAt x a) (g.shortAt y a) ..)
    (fun m _ _ _ _ h => Clear.square (port p k l)
      (g.clear_remove x m h) (g.clear_paint u _) (g.clear_paint u _) (g.clear_remove y m h)
      ((g.run 1 m h).paint u))

end

/-- Word used in `X.betti A`. -/
abbrev glass (A : Coeff) : Wrd Unit :=
  Wrd.ins (Letter.plus (.template A)) () 0

/-- Vertical scalar-to-template copy via `Ribbon.bettiCol`. -/
@[instance_reducible] def bettiCol (A : Coeff) (i : A.ι) (k l) :
    g.fixed 1 k l ⟶ g.fixed (glass A) k l :=
  g.colored (.kIn (B := .template A) A.kTrivial_template 0 .one
    (Matrix.single i () 1)) k l

/-- Vertical template-to-scalar copy via `Ribbon.bettiRow`. -/
@[instance_reducible] def bettiRow (A : Coeff) (i : A.ι) (k l) :
    g.fixed (glass A) k l ⟶ g.fixed 1 k l :=
  g.colored (.kOut (A := .template A) A.kTrivial_template 0 .one
    (Matrix.single () i 1)) k l

lemma col_app (A : Coeff) (i : A.ι) (k l) (a : Test r) :
    (g.bettiCol A i k l).app a =
      ((Ribbon.bettiCol C (C.nominal a.val) A i).localMap (.finite p)).app
        ((Ribbon.bettiCol_fits (g.nominal a) A i _).refl k)
        ((Ribbon.bettiCol_fits (g.nominal a) A i _).refl l) := rfl

lemma row_app (A : Coeff) (i : A.ι) (k l) (a : Test r) :
    (g.bettiRow A i k l).app a =
      ((Ribbon.bettiRow C (C.nominal a.val) A i).localMap (.finite p)).app
        ((Ribbon.bettiRow_fits (g.nominal a) A i _).refl k)
        ((Ribbon.bettiRow_fits (g.nominal a) A i _).refl l) := rfl

end Dock
end BSD.P5.Rack

namespace BSD.P5.Rack
open P4 Ribbon

abbrev springPaddle (p : Nat.Primes) {β : ℝ} (v : Spring β) : Paddle β :=
  ⟨v.w,(Place.finite p).spare,v.gap⟩

namespace Dock

variable {C : Context} {r : Rack} {p : Nat.Primes}
  {M : Type} {d : M → Paddle C.R.b}
  (g : Dock C r p d) (x : Wrd Unit) (k l : ℝ)

include g in
lemma springs : Dock C r p (springPaddle p) :=
  ⟨g.axes,g.short,fun _ => Place.spare_ne _⟩

/-- Extra removals on the fixed band; all payments at the spare place. -/
@[instance_reducible] def aquifer (spare : ∀ m, (d m).place = (Place.finite p).spare) :
    Aquifer C.R.b (g.fixed x k l) where
  cube := g.cube x k l
  gap m := (d m).gap
  remove v := (g.springs.fixed x k l).remove v
  extends_old m _ _ j i h :=
    Clear.run_congr (port p k l)
      (g.springs.clear_remove x ⟨(d m).w,(d m).gap⟩ h)
      (g.clear_remove x m h) (by
        have eq : springPaddle p ⟨(d m).w,(d m).gap⟩ = d m :=
          Paddle.ext rfl (spare m).symm
        rw [eq])
  law := g.springs.fixed_laws x k l

end Dock
end BSD.P5.Rack

end OAI.NumberTheory.BirchSwinnertonDyer
