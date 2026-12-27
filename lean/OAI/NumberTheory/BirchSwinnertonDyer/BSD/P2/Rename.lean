module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs

/-!
# Renaming

Pulling back a scalar system to other axes or other twist components.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}

variable {A' P' S' : Type*} [AddCommGroup P'] [PartialOrder P']
variable [AddCommGroup S'] [PartialOrder S'] [SeamFlip S']
variable {r' : P'} {G' : Layout A' P' S' r'} {M' : Support A' R}

namespace Layout

variable (G G') in
/-- Include axes, with compatible replacement of twists. -/
structure Rename where
  axes : A ↪ A'
  twistMap : Twist A P S → Twist A' P' S'
  live_image_sub (D) : (twistMap D).live r' ⊆ axes '' D.live r
  good : ∀ {D}, G.Good D → G'.Good (twistMap D)
  fam : ∀ {ι : Type} {b : Budget ι} {D}, G.Fam b D → G'.Fam b (fun i => twistMap (D i))
  mono : ∀ {D E}, G.Good D → G.Good E → D ≤ E → twistMap D ≤ twistMap E
  base : twistMap (.base r) = .base r'
  boxplus : ∀ {D E}, G.Good D → G.Good E → Disjoint (D.live r) (E.live r) →
    twistMap (D.boxplus r E) = (twistMap D).boxplus r' (twistMap E)

namespace Rename

variable (ρ : Rename G G')

instance : CoeFun (Rename G G') (fun _ => Twist A P S → Twist A' P' S') :=
  ⟨twistMap⟩

lemma on {s D} (d : G.On s D) : G'.On (ρ.axes '' s) (ρ D) :=
  ⟨ρ.good d.good, (ρ.live_image_sub D).trans (Set.image_mono d.span)⟩

lemma fits {D} (d : G.Fits b Ω D) :
    G'.Fits b (fun i => ρ.axes '' Ω i) (fun i => ρ (D i)) :=
  ⟨ρ.fam d.fam, fun i => (ρ.on (d.on i)).span⟩

lemma image_disjoint {s t} (h : Disjoint s t) : Disjoint (ρ.axes '' s) (ρ.axes '' t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  exact (Set.disjoint_right.mp h hb) ((ρ.axes.injective e).symm ▸ ha)

lemma fork {s t z} (x : Forked s t z) :
    Forked (ρ.axes '' s) (ρ.axes '' t) (ρ.axes '' z) :=
  ⟨Set.image_mono x.left, Set.image_mono x.right, ρ.image_disjoint x.disjoint⟩

lemma disjoint {D E : Twist A P S} (h : Disjoint (D.live r) (E.live r)) :
    Disjoint ((ρ D).live r') ((ρ E).live r') :=
  (ρ.image_disjoint h).mono (ρ.live_image_sub D) (ρ.live_image_sub E)

lemma box_le {D E F : Twist A P S} (d : G.Good D) (e : G.Good E)
    (hd : Disjoint (D.live r) (E.live r)) (f : G.Good F)
    (h : D.boxplus r E ≤ F) : (ρ D).boxplus r' (ρ E) ≤ ρ F := by
  rw [← ρ.boxplus d e hd]
  exact ρ.mono (G.good_boxplus d e hd) f h

lemma box {s t z} (x : Forked s t z) {D E F}
    (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (h : D.boxplus r E ≤ F) : (ρ D).boxplus r' (ρ E) ≤ ρ F :=
  ρ.box_le d.good e.good (d.disjoint e x) f.good h

lemma base_le {D : Twist A P S} (d : G.Good D) (h : Twist.base r ≤ D) :
    Twist.base r' ≤ ρ D := by
  rw [← ρ.base]
  exact ρ.mono G.base d h

/-- Newly available support ring contains the old one on renamed axes. -/
def Admits (M : Support A R) (M' : Support A' R) : Prop :=
  ∀ s, M' (ρ.axes '' s) ≤ M s

end Rename
end Layout

namespace ScalarCore

variable (W : ScalarCore G' L M')

@[instance_reducible]
def rename (ρ : Layout.Rename G G') (m : ρ.Admits M M') : ScalarCore G L M where
  toVPBundle := W.toVPBundle.pull ρ ⟨fun _ => ρ.good, ρ.fam⟩
    (fun D _ => (M'.mono (ρ.live_image_sub D)).trans (m _))
  rawMap d e h := W.rawMap (ρ.good d) (ρ.good e) (ρ.mono d e h)
  rawMap_id _ := W.rawMap_id _
  rawMap_comp _ _ _ _ _ := W.rawMap_comp ..
  lift_map {_ _ Ω _ _} d e h :=
    VP.Hom.liftWith
      ((VP.enlarge (fun i => m (Ω i))).map
        (W.map (ρ.fits d) (ρ.fits e) (fun i => ρ.mono (d.good i) (e.good i) (h i)))) inferInstance

@[instance_reducible]
def Eqv.rename {W V : ScalarCore G' L M'} (g : W.Eqv V)
    (ρ : Layout.Rename G G') (m : ρ.Admits M M') :
    (W.rename ρ m).Eqv (V.rename ρ m) where
  rawApp d := g.rawApp (ρ.good d)
  naturality _ _ _ := g.naturality ..
  lift_app {_ _ Ω _} d :=
    VP.Hom.liftWith ((VP.enlarge (fun i => m (Ω i))).map (g.app (ρ.fits d))) inferInstance

end ScalarCore

namespace ScalarOps

variable (W : ScalarOps G' L M')

@[instance_reducible]
def rename (ρ : Layout.Rename G G') (m : ρ.Admits M M') : ScalarOps G L M where
  toScalarCore := W.toScalarCore.rename ρ m
  rawMul d e hd _ f h :=
    W.rawMul (ρ.good d) (ρ.good e) (ρ.disjoint hd) (ρ.good f) (ρ.box_le d e hd f h)
  rawUnit d h := W.rawUnit (ρ.good d) (ρ.base_le d h)
  rawMul_over x _ _ _ d e f h :=
    Proj.Hom.overMono (m _)
      (W.rawMul_over (ρ.fork x) (ρ.on d) (ρ.on e) (ρ.on f) (ρ.box x d e f h))
  rawUnit_over d h :=
    Proj.Hom.overMono (m _) (W.rawUnit_over (ρ.on d) (ρ.base_le d.good h))

variable {W}

lemma Laws.rename (l : W.Laws) (ρ : Layout.Rename G G') (m : ρ.Admits M M') :
    (W.rename ρ m).Laws where
  mul_nat x _ _ _ _ _ _ d e f d' e' f' h k i j n := by
    apply Proj.Hom.raw_ext
    have eq := l.mul_nat (ρ.fork x) (ρ.on d) (ρ.on e) (ρ.on f) (ρ.on d') (ρ.on e') (ρ.on f')
      (ρ.box x d e f h) (ρ.box x d' e' f' k)
      (ρ.mono d.good d'.good i) (ρ.mono e.good e'.good j) (ρ.mono f.good f'.good n)
    have r := congrArg Proj.Hom.raw eq
    exact r
  unit_nat d d' h i := by
    apply Proj.Hom.raw_ext
    have r := congrArg Proj.Hom.raw (l.unit_nat (ρ.on d) (ρ.on d') (ρ.base_le d.good h)
      (ρ.mono d.good d'.good i))
    exact r
  comm x _ _ _ d e f h k := by
    apply Proj.Hom.raw_ext
    have r := congrArg Proj.Hom.raw
      (l.comm (ρ.fork x) (ρ.on d) (ρ.on e) (ρ.on f) (ρ.box x d e f h) (ρ.box x.symm e d f k))
    exact r
  left x _ _ _ d e f h i j := by
    apply Proj.Hom.raw_ext
    have r := congrArg Proj.Hom.raw
      (l.left (ρ.fork x) (ρ.on d) (ρ.on e) (ρ.on f) (ρ.box x d e f h) (ρ.base_le d.good i)
        (ρ.mono e.good f.good j))
    exact r
  right x _ _ _ d e f h i j := by
    apply Proj.Hom.raw_ext
    have r := congrArg Proj.Hom.raw
      (l.right (ρ.fork x) (ρ.on d) (ρ.on e) (ρ.on f) (ρ.box x d e f h) (ρ.base_le e.good i)
        (ρ.mono d.good f.good j))
    exact r
  assoc x y x' y' _ _ _ _ _ _ d e f b c g h k h' k' := by
    apply Proj.Hom.raw_ext
    have r := congrArg Proj.Hom.raw
      (l.assoc (ρ.fork x) (ρ.fork y) (ρ.fork x') (ρ.fork y') (ρ.on d) (ρ.on e) (ρ.on f)
        (ρ.on b) (ρ.on c) (ρ.on g)
        (ρ.box x d e b h) (ρ.box y b f g k) (ρ.box x' e f c h') (ρ.box y' d c g k'))
    exact r

end ScalarOps

namespace Scalar

@[instance_reducible]
def rename (W : Scalar G' L M') (ρ : Layout.Rename G G') (m : ρ.Admits M M') :
    Scalar G L M where
  toScalarOps := W.toScalarOps.rename ρ m
  laws := W.laws.rename ρ m
  lift_mul {_ _ _ _ z} x D E F d e f h := by
    let a := W.mul (fun i => ρ.fork (x i)) (ρ.fits d) (ρ.fits e) (ρ.fits f)
      (fun i => ρ.box (x i) (d.on i) (e.on i) (f.on i) (h i))
    let b := (VP.enlarge (fun i => m (z i))).map a
    refine ⟨b, fun _ => rfl, fun t => ?_⟩
    have : IsIso a := W.isIso_mul _ _ _ _ _ (fun i =>
      (ρ.boxplus (d.good i) (e.good i) ((d.on i).disjoint (e.on i) (x i))).symm.trans
        (congrArg _ (t i)))
    change IsIso b
    unfold b
    infer_instance
  lift_unit {_ _ s _} d h := by
    let a := W.unit (ρ.fits d) (fun i => ρ.base_le (d.good i) (h i))
    let b := (VP.enlarge (fun i => m (s i))).map a
    refine ⟨b, fun _ => rfl, fun t => ?_⟩
    have : IsIso a := W.isIso_unit _ _ (fun i => ρ.base.symm.trans (congrArg _ (t i)))
    change IsIso b
    unfold b
    infer_instance

@[instance_reducible]
def Eqv.rename {W V : Scalar G' L M'} (g : W.Eqv V)
    (ρ : Layout.Rename G G') (m : ρ.Admits M M') :
    (W.rename ρ m).Eqv (V.rename ρ m) where
  toEqv := g.toEqv.rename ρ m
  app_mul x _ _ _ d e f h := by
    apply Proj.Hom.raw_ext
    have r := congrArg Proj.Hom.raw
      (g.app_mul (ρ.fork x) (ρ.on d) (ρ.on e) (ρ.on f) (ρ.box x d e f h))
    exact r
  app_unit d h := by
    apply Proj.Hom.raw_ext
    have r := congrArg Proj.Hom.raw (g.app_unit (ρ.on d) (ρ.base_le d.good h))
    exact r

end Scalar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
