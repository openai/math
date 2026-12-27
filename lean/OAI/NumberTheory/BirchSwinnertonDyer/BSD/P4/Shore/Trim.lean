module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Sky

/-!
# Trimming through a prefix
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open MixedCat
variable {q r t : ℝ} {a b : Caps}

open Docks

variable {I : Type} {u : I → ℝ}

private lemma toH {A B : I → DSeq (Raw R.W.A)}
    {f : ∀ i, A i ⟶ B i} (h : ZeroLag R.W.tameA .G u f)
    (m : ℤ) (p : ∀ i y, (B i).d y < m) :
    ZeroLag R.W.tameA .H u f where
  source := h.source
  target := h.target
  charge := h.charge
  entries := h.entries.mono <| ((Poly.refl _).add (.const _ (max (m:ℝ) 0))).of_le' fun e => by
    rw [abs_of_nonneg (Entry.rparam_nonneg ..)]
    exact add_le_add le_rfl (max_le_max (Int.cast_le.mpr (p e.i e.y).le) le_rfl)

def reefTrimLit (X : Shore R) (q : ℝ) (m : ℤ) :=
  X.invBetaLA q ≫ (X.LA q arch).seq.mask ((X.LA q arch).seq.lt m)

lemma Tame.reefTrimLit {X : I → Shore R} (g : Tame u X) (q : ℝ) (m : ℤ) :
    ZeroLag R.W.tameA .H u (fun i => (X i).reefTrimLit q m) := by
  have h : ZeroLag _ .G u (fun i => (X i).invBetaLA q) :=
    g.invBetaLA_rwt (.const ..) (.const ..)
  let p := fun i => ((X i).LA q arch).seq.lt m
  have inc := ZeroLag.of_drop (.incl h.target p) (.const _ 0) (fun _ => DSeq.incl_drop ..)
  have pro := ZeroLag.of_drop (.proj h.target p) (.const _ 0) (fun _ => DSeq.proj_drop ..)
  exact ((toH (R:=R) (h.comp pro.up) m (fun _ y => y.property)).comp inc.up).congr
    fun _ => Category.assoc ..

section
variable (X : Shore R) (q : ℝ) (m : ℤ)

abbrev raiseH (R : Realization) := RCat.up R.W.tameA (Regime.L_le .H)

def reefTrimH : (raiseH R).obj X.B ⟶ (raiseH R).obj (X.LA q arch) :=
  ⟨(X.reefTrimLit q m).mat,(Tame.reefTrimLit X.tame q m).isRMap⟩

def reefTrim : X.skyB ⟶ X.skyL q := (haze R).map (X.reefTrimH q m)

lemma betaH : (haze R).map ((raiseH R).map (X.beta q)) = X.skyBeta q := rfl

@[reassoc] lemma beta_reefTrim :
    X.skyBeta q ≫ X.reefTrim q m = (X.skyL q).early m := by
  let A := (raiseH R).obj (X.LA q arch)
  have e := cirrus_mask le_rfl A (A.lt m)
  change _ = (X.skyL q).early m at e
  rw [← X.betaH,reefTrim,← Functor.map_comp,← e]
  exact congrArg ((haze R).map) (byLiteral (X.betaLA_inv_assoc q (A.seq.mask (A.seq.lt m))))

lemma reefTrim_forward (n) : Forward n n (X.reefTrim q m) :=
  cirrus_forward le_rfl (f := X.reefTrimH q m)
    (((X.invBetaLA_drop q).comp ((X.LA q arch).seq.mask_drop _)).allows (by simp))



lemma reefTrim_early :
    X.reefTrim q m ≫ (X.skyL q).early m = X.reefTrim q m := by
  let A := (raiseH R).obj (X.LA q arch)
  have e := cirrus_mask le_rfl A (A.lt m)
  change _ = (X.skyL q).early m at e
  rw [reefTrim,← e,← Functor.map_comp]
  exact congrArg ((haze R).map) (byLiteral (show
    X.reefTrimLit q m ≫ A.seq.mask (A.seq.lt m) = X.reefTrimLit q m by
    rw [reefTrimLit,Category.assoc,DSeq.mask_idem]))

lemma reefTrim_zero {Z : Cloud R} {f : Z ⟶ X.skyB} (a : Above m f) :
    f ≫ X.reefTrim q m = 0 := by
  have e := (a.post (X.reefTrim_forward q m m)).post_early
  rwa [Category.assoc,X.reefTrim_early] at e

lemma beta_through {Z : Cloud R} {f g : Z ⟶ X.skyL q}
    (a : Through m (f ≫ X.skyBeta q) (g ≫ X.skyBeta q)) :
    Through m f g := by
  have e := X.reefTrim_zero q m a.above
  rwa [Preadditive.sub_comp,Category.assoc,Category.assoc,beta_reefTrim,
    sub_eq_zero,← through_iff] at e

private lemma reefTrim_eq_Lit :
    ((𝟙 _ - X.reefTrimLit q m ≫ X.betaLA q) ≫ X.B.seq.mask (X.B.seq.lt m)) = 0 := by
  rw [reefTrimLit,← X.inv_betaLA q,Category.assoc,← Preadditive.comp_sub,Category.assoc]
  have a : (X.betaLA q).Allows m m := (X.betaLA_drop q).allows (by simp)
  rw [Preadditive.sub_comp,Category.assoc,a.mask_head,sub_self,Limits.comp_zero]

lemma reefTrim_above : Above m (𝟙 _ - X.reefTrim q m ≫ X.skyBeta q) := by
  let A := (raiseH R).obj X.B
  have e := cirrus_mask le_rfl A (A.lt m)
  change _ = X.skyB.early m at e
  rw [above_iff,← e,← X.betaH,reefTrim,← Functor.map_comp]
  change (𝟙 ((haze R).obj A) - _) ≫ _ = _
  rw [← (haze R).map_id,← Functor.map_sub,← Functor.map_comp]
  rw [show (𝟙 A - X.reefTrimH q m ≫ (raiseH R).map (X.beta q)) ≫ A.mask (A.lt m) = 0 from
    byLiteral (X.reefTrim_eq_Lit q m),Functor.map_zero]

/-- Trim at height zero. -/
def kill : X.skyB ⟶ X.skyB := 𝟙 _ - X.reefTrim q 0 ≫ X.skyBeta q

lemma kill_above : Above 0 (X.kill q) := X.reefTrim_above q _

@[reassoc]
lemma beta_kill : X.skyBeta q ≫ X.kill q = (X.skyL q).late 0 ≫ X.skyBeta q := by
  rw [kill,Preadditive.comp_sub,Category.comp_id,beta_reefTrim_assoc,sub_eq_iff_eq_add,
    ← Preadditive.add_comp, late_early, Category.id_comp]

@[reassoc] lemma above_kill {Z : Cloud R} {f : Z ⟶ X.skyB} (a : Above 0 f) :
    f ≫ X.kill q = f := by
  rw [kill,Preadditive.comp_sub,Category.comp_id,← Category.assoc,X.reefTrim_zero _ _ a,
    Limits.zero_comp,sub_zero]

end


instance (X : Shore R) (q) : Mono (X.skyBeta q) where
  right_cancellation {Z} f g e := by
    ext y x : 2
    have t (m) : Through m f g := X.beta_through q m (by rw [e]; exact Through.refl ..)
    exact (t _).entry x (lt_add_one _)

variable {X : I → Shore R}

lemma Tame.reefTrim (g : Tame u X) (q : ℝ) (m : ℤ) :
    Bill u 1 fun i => (X i).reefTrim q m :=
  cirrus_billAt le_rfl (f:=fun i => (X i).reefTrimH q m) (g.reefTrimLit q m)

lemma Tame.kill (g : Tame u X) (q : ℝ) :
    Bill u 1 fun i => (X i).kill q :=
  (Bill.id g.skyB).sub ((g.reefTrim q 0).comp (g.skyBeta (.const ..)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
