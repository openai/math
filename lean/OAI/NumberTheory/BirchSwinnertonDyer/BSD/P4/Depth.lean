module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Beta

/-! # Archimedean Laurent realization of calm arrows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open P2 Wide Log Depth


namespace Wide.Band.Hom

variable {C : Type*} [Category* C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : Band C} {f : X ⟶ Y}

lemma Fits.shift_drop {a : ℝ} (h : f.Fits (Toll.shift a))
    (x : X.Coords) (y : Y.Coords) :
    (f.laurent x y).Drop (a + 1) := by
  intro (j : ℤ) (i : ℤ) e
  change (i : ℝ) - j ≤ a + 1
  have b := f.laurent_bound x y (h _) e
  rw [Toll.shift_edge] at b
  linarith only [b]

end Wide.Band.Hom

namespace Shore

abbrev L (R : Realization) := RCat R.W.tameA .L

variable {R : Realization} (X : Shore R)

/-- Laurent realization of the Betti band. -/
abbrev B : L R :=
  RCat.of X.port.B.LA X.tame_basis.coords.LA

lemma single : XTide.Single R.W.tameA Place.sizeR X.toXTide := X.tame

end Shore

namespace Calm

variable {R : Realization} {X Y Z : Calm R}

abbrev Hom.bettiLA (f : X ⟶ Y) : X.port.B.LA ⟶ Y.port.B.LA :=
  f.betti.laurent X.basis.coords Y.basis.coords

theorem Fits.bettiLA {f : X ⟶ Y} {a} (h : Fits f a) :
    f.bettiLA.Drop (a (.infinite ()) + 1) :=
  h.betti.shift_drop _ _

theorem Good.bettiLA {I : Type} {u : I → ℝ} {X Y : I → Calm R}
    {f : ∀ i, X i ⟶ Y i} {a} (h : Good u f a) :
    DSeq.Tame R.W.tameA u (fun i => (f i).bettiLA) :=
  h.betti.laurent h.source.basis.coords h.target.basis.coords
    (.shift (h.small.eval (fun _ => .infinite ()))) (fun i => (h.flat i).betti)

theorem Hom.exists_good (f : X ⟶ Y) :
    ∃ a, Good (0 : Unit → ℝ) (fun _ => f) (fun _ => a) :=
  f.exists_still

def Hom.bettiL (f : X ⟶ Y) : X.B ⟶ Y.B :=
  ⟨f.bettiLA.mat, by
    obtain ⟨_,h⟩ := f.exists_good
    exact h.bettiLA.isRMap () ((h.flat ()).bettiLA)⟩

theorem ext_bettiL {f g : X ⟶ Y} (e : f.bettiL = g.bettiL) : f = g := by
  apply ext_betti
  apply Band.Hom.laurent_injective X.basis.coords Y.basis.coords
  ext : 1
  exact congrArg MatSystem.Hom.mat e

lemma id_bettiLA (X : Calm R) :
    Hom.bettiLA (𝟙 X) = 𝟙 _ := by simp [Hom.bettiLA]

@[simp] lemma id_bettiL (X : Calm R) :
    Hom.bettiL (𝟙 X) = 𝟙 _ :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat (id_bettiLA _))

lemma comp_bettiLA (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).bettiLA = f.bettiLA ≫ g.bettiLA := by
  simp [Hom.bettiLA]


@[simp] lemma comp_bettiL (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).bettiL = f.bettiL ≫ g.bettiL :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat (comp_bettiLA _ _))

lemma add_bettiLA (f g : X ⟶ Y) :
    (f + g).bettiLA = f.bettiLA + g.bettiLA := by
  simp [Hom.bettiLA, Band.Hom.laurent_add]

@[simp] lemma add_bettiL (f g : X ⟶ Y) :
    (f + g).bettiL = f.bettiL + g.bettiL :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat (add_bettiLA _ _))

end Calm

namespace Shore

variable {R : Realization} {X Y : Shore R} {q r : ℝ}

/-- Laurent reading of a smooth (Wide) representative. -/
abbrev wet (m : X.X q ⟶ Y.X r) (v : Place ℚ) :
    ((X.X q).band v).LA ⟶ ((Y.X r).band v).LA :=
  (m.localMap v).laurent ((X.frame q).band v).coords ((Y.frame r).band v).coords

theorem tame_wet {I : Type} {u : I → ℝ} {X Y : I → Shore R}
    {q r : I → ℝ} {m : ∀ i, (X i).X (q i) ⟶ (Y i).X (r i)}
    {v : I → Place ℚ} {a : I → Toll}
    (hx : Frame.Tame R.W.tameA Place.sizeR u (fun i => (X i).frame (q i)))
    (hy : Frame.Tame R.W.tameA Place.sizeR u (fun i => (Y i).frame (r i)))
    (hm : MapTame R.W.tameA Place.sizeR u m)
    (hv : Moderate u (fun i => Place.sizeR (v i)))

    (ha : Toll.Tame u a)
    (hf : ∀ i, ((m i).localMap (v i)).Fits (a i)) :
    DSeq.Tame R.W.tameA u (fun i => wet (m i) (v i)) :=
  (hm.localMap hv).laurent (hx.band hv).coords (hy.band hv).coords ha hf

/-- Lift condition for smooth representatives. -/
abbrev Wet (m : X.X q ⟶ Y.X r) : Prop :=
  ∀ v, IsRMap R.W.tameA .L (wet m v).mat

theorem Wet.shift {m : X.X q ⟶ Y.X r} {a}
    (hm : MapTame R.W.tameA Place.sizeR (0 : Unit → ℝ) (fun _ => m))
    (hf : m.Fits (Fee.shift a)) : Wet m := by
  intro v
  exact (tame_wet (X.tame_frame q) (Y.tame_frame r) hm (.const _ (Place.sizeR v))
      (.shift (.const _ (a v))) (fun _ => hf v)).isRMap ()
    (Band.Hom.Fits.shift_drop (a := a v) (hf v) ..)

theorem wet_inc (X : Shore R) (h : q ≤ r) : Wet (X.inc h) :=
  Wet.shift (X.tame_inc h) (a := 0) (by rw [Fee.shift_zero]; exact X.fits h)

lemma wet_inc_beta (X : Shore R) (h : q ≤ r) :
    wet (X.inc h) (.infinite ()) ≫ X.betaLA r = X.betaLA q := by
  rw [wet, XTide.betaLA, Band.Hom.laurent_comp, Tide.Port.comm]

end Shore

namespace Calm

open Shore

variable {R : Realization} {X Y : Calm R}

lemma Hom.wet (f : X ⟶ Y) (q) : Wet (f.app q) := by
  obtain ⟨_,h⟩ := f.flat
  exact Wet.shift (f.steady.app (.const ..)) (h q)

lemma betaLA_bettiLA (f : X ⟶ Y) (q) :
    X.betaLA q ≫ f.bettiLA =
      wet (f.app q) (.infinite ()) ≫ Y.betaLA q := by
  simp [XTide.betaLA,Hom.bettiLA,wet,beta_betti]

lemma Good.wet {I : Type} {u : I → ℝ} {X Y : I → Calm R}
    {f : ∀ i, X i ⟶ Y i} {a} (h : Good u f a)
    {q} (mq : Poly u q) {v : I → Place ℚ}
    (mv : Moderate u (fun i => Place.sizeR (v i))) :
    DSeq.Tame R.W.tameA u (fun i => Shore.wet ((f i).app (q i)) (v i)) :=
  tame_wet (h.source.frame mq) (h.target.frame mq) (h.steady.app mq) mv
    (.shift (h.small.eval v)) (fun i => h.flat i _ _)

end Calm

namespace Shore

variable {R : Realization} {I : Type} {u : I → ℝ} {X : I → Shore R}

lemma Tame.wet_inc (t : Tame u X) {q r} (mq : Poly u q) (mr : Poly u r)
    (h : q ≤ r) {v : I → Place ℚ} (mv : Moderate u (fun i => Place.sizeR (v i))) :
    DSeq.Tame R.W.tameA u (fun i => wet ((X i).inc (h i)) (v i)) :=
  tame_wet (t.frame mq) (t.frame mr) (t.inc mq mr h) mv (.one _) (fun i => (X i).fits _ _)

end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
