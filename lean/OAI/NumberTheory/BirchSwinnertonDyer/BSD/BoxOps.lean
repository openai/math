module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxLayout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Scalar operations and VP products
-/

namespace BSD.Log.VP

variable {ι : Type} {R : Type*} [Ring R] {L : Plot R} {b : Budget ι} {S : ι → Subring R}
variable {X Y : VP L b S}

def viaLabelsHom (hx : X.IsConcrete) (hy : Y.IsConcrete)
    (g : ∀ i, Proj.Relabel (X.raw i) (Y.raw i)) : X ⟶ Y where
  raw i := (g i).hom
  over i _ _ := Y.over i _ _
  good := (good_iff_concrete hx hy _).mpr (by
    refine Plot.Good.test hy.good.row hx.good.col ?_
    intro _ r j k
    exact hy.good.entry_reindex r .rfl j (fun i => (g (r i)).e () (k i)))

def viaLabels (hx : X.IsConcrete) (hy : Y.IsConcrete)
    (g : ∀ i, Proj.Relabel (X.raw i) (Y.raw i)) : X ≅ Y where
  hom := viaLabelsHom hx hy g
  inv := viaLabelsHom hy hx (fun i => (g i).symm)
  hom_inv_id := Hom.ext (fun i => (g i).iso.hom_inv_id)
  inv_hom_id := Hom.ext (fun i => (g i).iso.inv_hom_id)

end BSD.Log.VP


namespace BSD.P2.Box

open Log

variable {I ι κ : Type} {b : Budget ι} {Ω : ι → Set I}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

variable {s t z : ι → Set I} {D E F : ι → Box I r}

lemma Fits.on (d : Fits b s D) (i) : On (s i) (D i) := d.span i

lemma Fits.plus (d : Fits b s D) (e : Fits b t E) (x : ∀ i, Forked (s i) (t i) (z i)) :
    Fits b z (fun i => (D i).plus (E i)) := by
  have g (i) := (d.on i).glue (e.on i) (x i)
  refine ⟨d.fast.shrink e.fast (fun i => (g i).live.le) ?_,
    fun i => (d.on i).plus (e.on i) (x i)⟩
  exact fun i a => (g i a).imp (fun h => h.1.le) (fun h => h.1.le)

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

lemma vpCross (M : Support I A) (x : ∀ i, Forked (s i) (t i) (z i)) (i) :
    Cross (M (s i)) (M (t i)) (M (z i)) :=
  ⟨M.mono (x i).left, M.mono (x i).right, M.commute (x i).disjoint⟩

namespace Rep.Cert
variable (c : ρ.Cert L M)

def pairIso (x : ∀ i, Forked (s i) (t i) (z i))
    (d : Fits b s D) (e : Fits b t E) (f : Fits b z F) (g : ∀ i, Glue (D i) (E i) (F i)) :
    (VP.tensor (vpCross M x)).obj (c.obj d) (c.obj e) ≅ c.obj f :=
  VP.viaLabels ((c.concrete d).tensor _ (c.concrete e)) (c.concrete f)
    (fun i => ⟨_, (c.supported.pair (x i) (d.on i) (e.on i) (f.on i) (g i)).natural⟩)

def oneIso (b : Budget ι) (z : ι → Set I) :
    VP.free L (fun i => M (z i)) 1 (.one b) ≅ c.obj (.base b z) :=
  VP.viaLabels (VP.free_isConcrete ..) (c.concrete _) (fun _ => ρ.unitLabel)

def mul (x : ∀ i, Forked (s i) (t i) (z i))
    (d : Fits b s D) (e : Fits b t E) (f : Fits b z F) (h : ∀ i, (D i).plus (E i) ≤ F i) :
    (VP.tensor (vpCross M x)).obj (c.obj d) (c.obj e) ⟶ c.obj f :=
  (c.pairIso x d e (d.plus e x) (fun i => (d.on i).glue (e.on i) (x i))).hom ≫
    c.map _ f h

def unit (f : Fits b z F) (h : ∀ i, base ≤ F i) :
    VP.free L (fun i => M (z i)) 1 (.one b) ⟶ c.obj f :=
  (c.oneIso b z).hom ≫ c.map _ f h

lemma iso_mul (x : ∀ i, Forked (s i) (t i) (z i))
    (d : Fits b s D) (e : Fits b t E) (f : Fits b z F) (h : ∀ i, (D i).plus (E i) = F i) :
    IsIso (c.mul x d e f (fun i => (h i).le)) := by
  obtain rfl : F = _ := (funext h).symm
  rw [mul,map_id,Category.comp_id]
  infer_instance

lemma iso_unit (f : Fits b z F) (h : ∀ i, base = F i) :
    IsIso (c.unit f (fun i => (h i).le)) := by
  obtain rfl : F = _ := (funext h).symm
  rw [unit,map_id,Category.comp_id]
  infer_instance

lemma raw_mul (x : ∀ i, Forked (s i) (t i) (z i))
    (d : Fits b s D) (e : Fits b t E) (f : Fits b z F) (h : ∀ i, (D i).plus (E i) ≤ F i) (i) :
    (c.mul x d e f h).raw i =
      (c.supported.mul (x i) (d.on i) (e.on i) (f.on i) (h i)).raw := rfl

lemma raw_unit (f : Fits b z F) (h : ∀ i, base ≤ F i) (i) :
    (c.unit f h).raw i = (c.supported.unit (f.on i) (h i)).raw := rfl

end Rep.Cert
end BSD.P2.Box


namespace BSD.P2.Box

open Log

variable {I ι κ : Type} {b : Budget ι} {Ω : ι → Set I}
variable {P : Type*} [AddCommGroup P] {r : P}

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {G : Layout I P S r}

variable {s t z : Set I} {D E F : Twist I P S}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layout.On.boxOn (d : G.On s D) :
    On s (G.box d.good) := (G.box_live _).trans d.span

variable [Lattice P] [Mass P ℝ]

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

namespace Rep.Cert

variable (c : ρ.Cert L M) (g : G.FastBoxes)

@[instance_reducible]
def ops : ScalarOps G L M where
  toScalarCore := c.core g
  rawMul d e hd _ f h :=
    (c.supported.mul (z := Set.univ) ⟨Set.subset_univ _,Set.subset_univ _,hd⟩
      (G.on_self d).boxOn (G.on_self e).boxOn (Set.subset_univ (G.box f).live) h.1).raw
  rawUnit d h := (c.supported.unit (G.on_self d).boxOn h.1).raw
  rawMul_over x _ _ _ d e f h :=
    (c.supported.mul x d.boxOn e.boxOn f.boxOn h.1).raw_over
  rawUnit_over d h := (c.supported.unit d.boxOn h.1).raw_over

lemma hereMul (x : Forked s t z)
    (d : G.On s D) (e : G.On t E) (f : G.On z F) (h : D.boxplus r E ≤ F) :
    (c.ops g).hereMul x d e f h = c.supported.mul x d.boxOn e.boxOn f.boxOn h.1 := rfl

lemma laws : (c.ops g).Laws where
  mul_nat x _ _ _ _ _ _ d e f d' e' f' h h' i j k :=
    (c.supported.move_mul x d.boxOn e.boxOn d'.boxOn e'.boxOn f'.boxOn i.1 j.1 h'.1).trans
      (c.supported.mul_move x d.boxOn e.boxOn f.boxOn h.1 f'.boxOn k.1).symm
  unit_nat d d' h i := c.supported.unit_move d.boxOn d'.boxOn h.1 i.1
  comm x _ _ _ d e f h k := c.supported.comm x d.boxOn e.boxOn f.boxOn h.1 k.1
  left x _ _ _ d e f h i j := c.supported.left x d.boxOn e.boxOn f.boxOn h.1 i.1 j.1
  right x _ _ _ d e f h i j := c.supported.right x d.boxOn e.boxOn f.boxOn h.1 i.1 j.1
  assoc x y x' y' _ _ _ _ _ _ d e f a b z h k h' k' :=
    c.supported.assoc x y x' y' d.boxOn e.boxOn f.boxOn a.boxOn b.boxOn z.boxOn
      h.1 k.1 h'.1 k'.1

end Rep.Cert
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
