module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Oracle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Booth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Collage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Till
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths

/-!
# Admissible readings in insertion

This is to carry the seed data into the shared factorization argument
despite the change of coefficients and sensor horizon.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {R : Realization} [R.World]
variable {α β I J K : Type} {b : Budget α} {B : α → AxBlock ℝ I}

abbrev seeLoose (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I) :
    Seen R b B ⥤ Seen R b.loose B :=
  Seen.pull b.loose id

variable {X Y : Seen R b B} (u : Rig (saw R b B) X) (v : Rig (saw R b B) Y)

abbrev hear := u.pull id b.linLe_loose.le

/-- Weight on visible sensors for a family of denominators. -/
def portion (n : α → ℕ) (f : X ⟶ Y) : X ⟶ Y :=
  fun s => n s.i • f s

/-- Enough for admissibility in insertion. We do not claim closure
under composition. -/
def Scores (f : X ⟶ Y) : Prop :=
  u.Represented ∧ v.Represented ∧
  ∃ (n : α → ℕ) (g : (hear u).rep ⟶ (hear v).rep),
    (∀ i, 0 < n i) ∧
    (fund R true).Tame b (fun i => algebraMap ℚ (Metal R) ((n i : ℚ)⁻¹)) ∧
    (premium R b B u.rep).Paid (premium R b B v.rep) g ∧
    (horizon R).Close ((hear u).ap (hear v) g)
      ((seeLoose R b B).map (portion n f))

end BSD.P5.Windfall
end

/-!
# Premium vectors at represented rigs

Shuttle seed data between the abelian-envelope and VP worlds,
specializing to represented coefficients. We can stick to strictly
compatible comparisons on the VP side.
-/

noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {R : Realization} [R.World]
variable {α β I J K : Type} {b : Budget α} {B : α → AxBlock ℝ I}

namespace Drape

abbrev dim (X : Seen R b B) := (seeLoose R b B).obj X

variable {X Y Z : Seen R b B}

section
variable (u : Rig (saw R b B) X) (v : Rig (saw R b B) Y)

def Played (f : dim X ⟶ dim Y) : Prop :=
  ∃ g : (hear u).rep ⟶ (hear v).rep,
    (hear u).ap (hear v) g = f ∧
    (premium R b B u.rep).Paid (premium R b B v.rep) g

lemma played_id : Played u u (𝟙 _) :=
  ⟨𝟙 _, Rig.ap_id _, Ward.paid_id _⟩

variable {u v}

lemma played_of_lift {f : X ⟶ Y} (h : u.Lift v f) :
    Played u v ((seeLoose R b B).map f) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨_, Rig.ap_pull id b.linLe_loose.le g, premium_paid ..⟩

lemma Played.comp {w : Rig (saw R b B) Z} {f g} (h : Played u v f) (k : Played v w g) :
    Played u w (f ≫ g) := by
  obtain ⟨_, rfl, h⟩ := h
  obtain ⟨_, rfl, k⟩ := k
  exact ⟨_, Rig.ap_comp .., h.comp k⟩

lemma Played.replace {u' : Rig (saw R b B) X} {v' : Rig (saw R b B) Y}
    {f} (h : Played u v f) (l : u.LIso u' (.refl _)) (r : v.LIso v' (.refl _)) :
    Played u' v' f := by
  simpa using (played_of_lift l.inv).comp (h.comp (played_of_lift r.hom))

lemma scores_iff {f : X ⟶ Y} :
    Scores u v f ↔ u.Represented ∧ v.Represented ∧
    ∃ (n : α → ℕ) (g : dim X ⟶ dim Y),
      (∀ i, 0 < n i) ∧
      (fund R true).Tame b (fun i => algebraMap ℚ (Metal R) ((n i : ℚ)⁻¹)) ∧
      Played u v g ∧
      (horizon R).Close g ((seeLoose R b B).map (portion n f)) :=
  ⟨by
    rintro ⟨a, c, n, k, h, t, p, e⟩
    exact ⟨a, c, n, _, h, t, ⟨k, rfl, p⟩, e⟩, by
    rintro ⟨a, c, n, _, h, t, ⟨k, rfl, p⟩, e⟩
    exact ⟨a, c, n, k, h, t, p, e⟩⟩

end

abbrev Coin (X : Seen R b B) := Rig (House.discern R b B) X

abbrev back (P : House R b B) := (step R b B).obj P
abbrev face (P : House R b B) := (ease R b B).obj P

def Tender {P Q : House R b B} (a : face P ⟶ face Q) : Prop :=
  ∃ m : back P ⟶ back Q, (VP.relax b.linLe_loose.le).map m = (step R b.loose B).map a

def Coin.dim (x : Coin X) : Coin (dim X) :=
  ⟨face x.rep, (seeLoose R b B).mapIso x.iso⟩

lemma played_iff {x : Coin X} {y : Coin Y} {f} :
    Played x.post y.post f ↔ ∃ a, Tender a ∧ x.dim.ap y.dim a = f := by
  constructor
  · rintro ⟨a, rfl, p⟩
    obtain ⟨g, rfl⟩ := (reps _).map_surjective
      (show (reps _).obj (face x.rep) ⟶ (reps _).obj (face y.rep) from a)
    exact ⟨g, (premium_paid_vp ..).mp p, rfl⟩
  · rintro ⟨a, p, rfl⟩
    exact ⟨(reps _).map a, rfl, (premium_paid_vp ..).mpr p⟩

lemma Played.tint {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y} {f}
    (h : Played u v f) (hu : u.Represented) (hv : v.Represented) :
    ((dawn R).tint u hu).Lift ((dawn R).tint v hv)
      (((horizon R).scrub b.loose B).map f) := by
  let x : Coin X := u.extract hu
  let y : Coin Y := v.extract hv
  have h : Played x.post y.post f :=
    h.replace (Rig.lIso_extract hu).symm (Rig.lIso_extract hv).symm
  obtain ⟨a, ⟨m, e⟩, rfl⟩ := played_iff.mp h
  let S := (dawn R).square b.loose B
  have eqn := Rig.ap_push (u := x.dim) (v := y.dim) S a
  erw [← e] at eqn
  exact ⟨m, eqn⟩

def Coin.move (x : Coin X) (q : β → α) : Coin ((Seen.pull (b.comp q) q).obj X) :=
  ⟨(VP.reindex q).obj x.rep, (Seen.pull _ q).mapIso x.iso⟩

lemma Played.move {x : Coin X} {y : Coin Y} {f} (h : Played x.post y.post f)
    (q : β → α) :
    Played (x.move q).post (y.move q).post ((Seen.pull (b.comp q).loose q).map f) := by
  obtain ⟨a, ⟨m, e⟩, rfl⟩ := played_iff.mp h
  exact played_iff.mpr ⟨(VP.reindex q).map a, ⟨(VP.reindex q).map m,
    congrArg (VP.reindex q).map e⟩, rfl⟩

lemma Played.pull {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y} {f} (h : Played u v f)
    (hu : u.Represented) (hv : v.Represented)
    (q : β → α) :
    Played (u.pull q .rfl) (v.pull q .rfl) ((Seen.pull (b.comp q).loose q).map f) := by
  have l := Rig.lIso_extract hu
  have r := Rig.lIso_extract hv
  have h := (h.replace l.symm r.symm).move q
  have l := l.pull q .rfl
  have r := r.pull q .rfl
  rw [Functor.mapIso_refl] at l r
  exact h.replace l r

end Drape

open Drape in
public theorem Scores.pull {X Y : Seen R b B} {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}
    {f} (h : Scores u v f) (q : β → α) :
    Scores (u.pull q .rfl) (v.pull q .rfl) ((Seen.pull (b.comp q) q).map f) := by
  obtain ⟨a, c, n, k, h, t, p, e⟩ := scores_iff.mp h
  exact scores_iff.mpr ⟨a.pull q .rfl, c.pull q .rfl, n ∘ q, _,
    fun _ => h _, t.comp q, p.pull a c q, fun j => e (q j)⟩

namespace Drape

universe w

private lemma day_reps_map {P Q T : Type*}
    [Category.{w} P] [Category.{w} Q] [Category.{w} T]
    [Preadditive P] [Preadditive Q] [Preadditive T]
    (μ : BiAdd P Q T) {x x' : P} {y y' : Q} (f : x ⟶ x') (g : y ⟶ y') :
    (reps _).map (μ.map f g) = μ.day.map ((reps _).map f) ((reps _).map g) :=
  ((Category.id_comp _).symm.trans (μ.dayReps.naturality f g).symm).trans
    (Category.comp_id _)

def repSquare {P Q T D E F : Type*}
    [Category.{w} P] [Category.{w} Q] [Category.{w} T]
    [Category* D] [Category* E] [Category* F]
    [Preadditive P] [Preadditive Q] [Preadditive T]
    [Preadditive D] [Preadditive E] [Preadditive F]
    {μ : BiAdd P Q T} {ν : BiAdd D E F}
    {U : Obj P ⥤ D} {V : Obj Q ⥤ E} {W : Obj T ⥤ F}
    (cmp : μ.day.Compare ν U V W) :
    μ.Compare ν (reps P ⋙ U) (reps Q ⋙ V) (reps T ⋙ W) where
  app x y := cmp.app ((reps _).obj x) ((reps _).obj y)
  naturality f g := by
    simp only [Functor.comp_map, day_reps_map]
    exact cmp.naturality ..

variable {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable (h : ∀ i, Forked (B i).s (C i).s (D i).s)
variable {X X' : Seen R b B} {Y Y' : Seen R b C}

abbrev Coin.mix (x : Coin X) (y : Coin Y) : Coin ((Seen.tensor h).obj X Y) :=
  x.tensor (repSquare (tensorSquare h)) y

lemma Coin.mix_post (x : Coin X) (y : Coin Y) :
    (x.mix h y).post = x.post.tensor (tensorSquare h) y.post := rfl

lemma Coin.mix_ap {x : Coin X} {x' : Coin X'} {y : Coin Y} {y' : Coin Y'}
    (f : x.dim.rep ⟶ x'.dim.rep) (g : y.dim.rep ⟶ y'.dim.rep) :
    (x.mix h y).dim.ap (x'.mix h y').dim ((House.tensor h).map f g) =
      (Seen.tensor h).map (x.dim.ap x'.dim f) (y.dim.ap y'.dim g) :=
  Rig.ap_tensor (repSquare (tensorSquare h)) f g

private abbrev mixShed (b : Budget α) :
    BiAdd (Shed R b B) (Shed R b C) (Shed R b D) := VP.tensor fun i => (patch R).cross (h i)

private def mixCmp (b : Budget α) :
    (House.tensor h).Compare (mixShed h b) (step R b B) (step R b C) (step R b D) :=
  (drain R true).compareTensor ..

lemma Tender.mix {x x' : House R b B} {y y' : House R b C}
    {f : face x ⟶ face x'} {g : face y ⟶ face y'}
    (hf : Tender f) (hg : Tender g) :
    Tender (P := (House.tensor h).obj x y) (Q := (House.tensor h).obj x' y')
      ((House.tensor h).map f g) := by
  obtain ⟨m, e⟩ := hf
  obtain ⟨n, k⟩ := hg
  let c := mixCmp (R := R) h b
  refine ⟨(c.app x y).inv ≫ (mixShed h b).map m n ≫ (c.app x' y').hom, ?_⟩
  let d := mixCmp (R := R) h b.loose
  have h :
      (d.app (face x) (face y)).inv ≫
        (mixShed h b.loose).map ((VP.relax b.linLe_loose.le).map m)
            ((VP.relax b.linLe_loose.le).map n) ≫
          (d.app (face x') (face y')).hom =
      (step R b.loose D).map ((House.tensor h).map f g) := by
    rw [e, k, d.naturality, Iso.inv_hom_id_assoc]
  exact h

lemma Played.mix {x : Coin X} {x' : Coin X'} {y : Coin Y} {y' : Coin Y'} {f g}
    (hf : Played x.post x'.post f) (hg : Played y.post y'.post g) :
    Played (x.post.tensor (tensorSquare h) y.post)
      (x'.post.tensor (tensorSquare h) y'.post)
      ((Seen.tensor h).map f g) := by
  obtain ⟨_, a, rfl⟩ := played_iff.mp hf
  obtain ⟨_, c, rfl⟩ := played_iff.mp hg
  rw [← Coin.mix_post, ← Coin.mix_post]
  exact played_iff.mpr ⟨_, a.mix h c, Coin.mix_ap h _ _⟩

lemma Played.tensor {x : Rig (saw R b B) X} {x' : Rig (saw R b B) X'}
    {y : Rig (saw R b C) Y} {y' : Rig (saw R b C) Y'} {f g}
    (hf : Played x x' f) (hg : Played y y' g)
    (hx : x.Represented) (hx' : x'.Represented) (hy : y.Represented) (hy' : y'.Represented) :
    Played (x.tensor (tensorSquare h) y) (x'.tensor (tensorSquare h) y')
      ((Seen.tensor h).map f g) := by
  have a := Rig.lIso_extract hx
  have a' := Rig.lIso_extract hx'
  have c := Rig.lIso_extract hy
  have c' := Rig.lIso_extract hy'
  have e (X : Seen R b B) (Y : Seen R b C) :
      (Seen.tensor h).iso (.refl X) (.refl Y) = .refl _ :=
    Iso.ext ((Seen.tensor h).map_id ..)
  apply ((hf.replace a.symm a'.symm).mix h (hg.replace c.symm c'.symm)).replace
  · simpa only [e] using a.tensor (tensorSquare h) c
  · simpa only [e] using a'.tensor (tensorSquare h) c'

end Drape

open Drape
variable {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable (h : ∀ i, Forked (B i).s (C i).s (D i).s)
variable {X X' : Seen R b B} {Y Y' : Seen R b C}
variable {x : Rig (saw R b B) X} {x' : Rig (saw R b B) X'}
variable {y : Rig (saw R b C) Y} {y' : Rig (saw R b C) Y'}

public lemma Scores.left (hx : x.Represented) {f} (k : Scores y y' f) :
    Scores (x.tensor (tensorSquare h) y) (x.tensor (tensorSquare h) y')
      ((Seen.tensor h).map (𝟙 _) f) := by
  obtain ⟨hy, hy', n, g, pos, t, k, e⟩ := scores_iff.mp k
  refine scores_iff.mpr ⟨hx.tensor _ hy, hx.tensor _ hy', n, _, pos, t,
    (played_id x).tensor h k hx hx hy hy', fun i => (e i).mono fun p hp => ?_⟩
  let s : Sonde R b D := ⟨i, p.1, p.2⟩
  let F := (s.tensor h).day.left (X (s.withBlock B))
  exact (congrArg F.map hp).trans (F.map_nsmul (f := f (s.withBlock C)) (n := n i))

public lemma Scores.right {f} (k : Scores x x' f) (hy : y.Represented) :
    Scores (x.tensor (tensorSquare h) y) (x'.tensor (tensorSquare h) y)
      ((Seen.tensor h).map f (𝟙 _)) := by
  obtain ⟨hx, hx', n, g, pos, t, k, e⟩ := scores_iff.mp k
  refine scores_iff.mpr ⟨hx.tensor _ hy, hx'.tensor _ hy, n, _, pos, t,
    k.tensor h (played_id y) hx hx' hy hy, fun i => (e i).mono fun p hp => ?_⟩
  let s : Sonde R b D := ⟨i, p.1, p.2⟩
  let F := (s.tensor h).day.right (Y (s.withBlock C))
  exact (congrArg F.map hp).trans (F.map_nsmul (f := f (s.withBlock B)) (n := n i))

end BSD.P5.Windfall
end

/-!
# Admissible seed gives lift

Via the premium arrow at represented coefficients,
we can strip off the denominator after restricting to the
horizon sensors.
-/

noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {R : Realization} [R.World]
variable {α β I J K : Type} {b : Budget α} {B : α → AxBlock ℝ I}

namespace Drape

private lemma scrub_portion (H : Horizon R) {X Y : Seen R b B} (f : X ⟶ Y) (n : α → ℕ)
    (i : α) (d : H.D) :
    (H.scrub b B).map (portion n f) (i, d) = n i • (H.scrub b B).map f (i, d) := by
  let F := H.scrub b B ⋙ Pi.eval _ (i, d)
  refine Eq.trans ?_ (F.map_nsmul (f := f) (n := n i))
  apply H.congr d
  refine Filter.Eventually.of_forall fun p => ?_
  let s : Sonde R b B := ⟨i, p.1, p.2⟩
  exact congrArg s.sense.apply.map ((Pi.eval _ s).map_nsmul (f := f) (n := n i)).symm

private lemma undo {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {A B : D}
    (e : F.obj X ≅ A) (m : X ⟶ X) (f : A ⟶ B) (n : ℕ) (hm : n • m = 𝟙 _) :
    (e.inv ≫ F.map m ≫ e.hom) ≫ (n • f) = f := by
  have h : n • F.map m = 𝟙 _ := by rw [← F.map_nsmul, hm, F.map_id]
  rw [Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, ← Preadditive.comp_nsmul,
    ← Preadditive.nsmul_comp, h, Category.id_comp, Iso.inv_hom_id, Category.id_comp]

omit [R.World] in
private lemma reciprocal (X : Shed R b B)
    (n : α → ℕ) (pos : ∀ i, 0 < n i)
    (tame : (fund R true).Tame b (fun i => algebraMap ℚ (Metal R) ((n i : ℚ)⁻¹))) :
    ∃ m : X ⟶ X, ∀ i, n i • m.raw i = 𝟙 _ := by
  refine ⟨(ration _ tame).app X, fun i => ?_⟩
  have hn : (n i : ℚ) ≠ 0 := by exact_mod_cast (pos i).ne'
  rw [raw_ration, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn, one_smul]

end Drape
open Drape

public theorem Scores.tint {X Y : Seen R b B} {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}
    {f} (h : Scores u v f) :
    ((dawn R).tint u h.1).Lift ((dawn R).tint v h.2.1)
      (((horizon R).scrub b B).map f) := by
  obtain ⟨hu, hv, n, g, p, t, k, e⟩ := scores_iff.mp h
  let H := horizon R
  let S := H.scrub b B
  let U := (dawn R).tint u hu
  let V := (dawn R).tint v hv
  have l : U.Lift V (S.map (portion n f)) :=
    (k.tint hu hv).congr (H.close e)
  obtain ⟨m, hm⟩ := reciprocal U.rep n p t
  refine ((U.lift_ap U m).comp l).congr ?_
  funext ⟨i, d⟩
  change U.ap U m (i, d) ≫ ((H.scrub b B).map (portion n f)) (i, d) = _
  rw [scrub_portion]
  exact undo ((dawn R).eval d) (Pi.isoApp U.iso (i, d)) (m.raw i)
    (S.map f (i, d)) (n i) (hm i)

end BSD.P5.Windfall
end

/-!
# Package of data for insertion
-/

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable (R : Realization) [R.World]

/-- Horizons after charging the insertion losses. -/
@[instance_reducible]
def drape : Drapery R where
  toHorizon := horizon R
  V := Dawn.Collage (dawn R)
  via := (dawn R).via
  hazy := (dawn R).hazy
  lift := (dawn R).lift
  Can := Scores
  can h := (dawn R).can h.1 h.2.1 (Scores.tint h)
  can_pull _ h := Scores.pull h _
  can_left h a c := Scores.left h a c
  can_right h a c := Scores.right h a c
  strict := false

theorem drape_fits : Dawn.Fits (S := drape R) (dawn R) :=
  Dawn.fits_of_collage (S := drape R) (dawn R) (fun _h => _h)

end BSD.P5.Windfall

end
end OAI.NumberTheory.BirchSwinnertonDyer
