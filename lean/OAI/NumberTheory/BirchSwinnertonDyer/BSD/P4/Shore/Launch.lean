module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Buoy

/-!
# Integral prefix lift and cost
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open MixedCat
variable {q r t : ℝ} {a b : Caps}

open XTide DSeq

variable {m : ℤ}
abbrev Slip (m : ℤ) := Jetty arch 0 m

section
variable (X : Shore R)

abbrev sprout (ha : (X.X q).High a) :=
  (X.sea q).coords.expand arch ha ≫ X.betaLA q

lemma sprout_allows (ha : (X.X q).High a) (s : (m:ℝ) ≤ -a arch) :
    (X.sprout ha).Allows 0 m :=
  ((X.sea q).coords.expand_allows _ ha s).comp ((X.betaLA_drop q).allows (by simp))

lemma sprout_proj (ha : (X.X q).High a) (s : (m:ℝ) ≤ -a arch) (l : ℤ) :
    X.sprout ha ≫ X.basis.coords.proj m l =
      coreMap ((X.X _).read arch l ha s ≫ X.port.betaBand q m l) := by
  rw [sprout,betaLA,Category.assoc,
    Band.Hom.col_laurent_proj _ _ _ ((X.port.fits q).refl m) ((X.port.fits q).refl l)
      ((X.sea q).coords.expand_allows arch ha s),
    Coords.expand_proj_assoc _ _ _ s, coreMap_comp]
  rfl

def rowboat (J : Slip m) (h : (X.X q).High J.base) : X.B.seq ⟶ core ((X.X q).E J.pole) :=
  J.launch (X.frame q) X.basis.coords (X.port.betaBand q (0:ℤ) m) h


lemma rowboat_drop (J : Slip m) (h : (X.X q).High J.base) :
    (X.rowboat J h).Drop m :=
  ((X.basis.coords.proj_drop 0 m).comp (coreMap_drop _)).mono (by simp)

lemma rowboat_head (J : Slip m) (h : (X.X q).High J.base) :
    X.rowboat J h ≫ X.sprout (J.high h) ≫ X.B.seq.mask (X.B.seq.lt m) =
    X.B.seq.mask (X.B.seq.ge 0) ≫ X.B.seq.mask (X.B.seq.lt m) := by
  rw [mask_comp]
  exact J.launch_head (X.frame q) h X.basis.coords _ _
    (X.sprout_allows (J.high h) J.start.le) (X.sprout_proj (J.high h) J.start.le m)

end

variable {I : Type} {u s : I → ℝ} {X : I → Shore R}
variable {d : I → ℤ} {J : ∀ i, Slip (d i)}
abbrev CheapSlip (u : I → ℝ) (J : ∀ i, Slip (d i)) :=
  Jetty.Price Place.sizeR u J

lemma Tame.rowboat (g : Tame u X) (ms : Poly u s)
    (mj : CheapSlip u J)
    (len : Poly u fun i => max (d i : ℝ) 0 / Real.exp (s i))
    (h : Room X s (fun i => (J i).base)) :
    DSeq.Tame R.W.tameA u fun i => (X i).rowboat (J i) (h i) :=
  mj.launch (g.frame ms) g.basis.coords
    (g.here.inv ms mj.left mj.right (by simpa)) h


section
variable (X : Shore R) (J : Slip m) (h : (X.X q).High J.base)

def launch : X.B ⟶ (heart R).obj ((X.X q).E J.pole) :=
  ⟨(X.rowboat J h).mat, by
    have mj : CheapSlip (fun _ : Unit => 0) (fun _ => J) :=
      ⟨.const ..,.const ..,.const ..,.const ..⟩
    exact ((Tame.rowboat X.tame (.const _ q) mj (.const ..)
      (fun _ => h)).rwt_drop (.const ..) (fun _ => X.rowboat_drop J h)).isRMap⟩

lemma launch_head :
    X.launch J h ≫ (X.sea q).expand arch (J.high h) ≫ X.beta q ≫ X.B.mask (X.B.lt m) =
    X.B.mask (X.B.ge 0) ≫ X.B.mask (X.B.lt m) := by
  rw [← Category.assoc _ (X.beta q)]
  exact byLiteral (X.rowboat_head J h)

def boat : X.skyB ⟶ X.skyE q J.pole := (cirrus R).map (X.launch J h)

lemma boat_through {Z : Cloud R} {f : Z ⟶ X.skyB} (s : Above 0 f) :
    Through m f (f ≫ X.boat J h ≫ X.opn (J.high h)) := by
  have k := congrArg ((cirrus R).map) (X.launch_head J h)
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,Functor.map_comp,
    cirrus_mask,cirrus_mask] at k
  rw [through_iff,boat,opn,flare,skyBeta,Category.assoc,Category.assoc,Category.assoc]
  exact ((congrArg (f ≫ ·) k).trans (s.post_late_assoc _)).symm

end


lemma Tame.boat (g : Tame u X) (ms : Poly u s)
    (mj : CheapSlip u J) (len : Short u s d)
    (h : Room X s (fun i => (J i).base)) {c : ℝ} (hc : 1 ≤ c) :
    Bill u (fun i => fee c (s i)) fun i => (X i).boat (J i) (h i) := by
  have mh : RWt R.W.tameA .L u (fun i => label c (s i))
      fun i => ((X i).rowboat (J i) (h i)).mat := by
    apply (g.rowboat ms mj ?_ h).rwt len.poly
    · intro i y x e
      simp only [label,Depth.Label.s_single,neg_zero, Real.exp_zero,one_mul]
      exact ((X i).rowboat_drop (J i) (h i) e).trans (len.drop hc i)
    · simpa only [max_eq_left (Int.cast_nonneg (len.nonneg _))] using len.poly
  exact (R.W.visibleA.pwt (XTide.regular ms c) mh).toMixed (fun _ _ => le_rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
