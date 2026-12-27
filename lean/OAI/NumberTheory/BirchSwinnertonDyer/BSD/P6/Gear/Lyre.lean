module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.EpochBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Drive

/-!
# The positive tempo mesh as a sample

Interface to Maneuver. Use arbitrary driven complexes in
positive roles. Build cut restriction from joint to a smaller
list. Characterized on each face by plain identity (same star)
after the extension iso. The cut functor is a parameter here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear

open CategoryTheory SharedCat P3.Stars P4.Snake P3.Vol Epoch

variable {T : Tempo} {s t K K' : Finset ℝ} (m : T.Tuned K) (st : K ⊆ s)

lemma tempo_short (T : Tempo) : T.τ ≤ horizon :=
  T.fast.trans (by unfold horizon; norm_num)

/-- Use when K is the entire zone or just its positive list. -/
@[instance_reducible]
def sample (m : T.Tuned K) (st : K ⊆ s) : Sample (short s) :=
  ⟨K,m.mesh, fun i => T.starShort
    (show ↑i.1 ⊆ (space s).axes from Finset.coe_subset.mpr (i.property.1.trans st))
    (tempo_short T)⟩

abbrev starOf (i : FaceIx K) := (sample m st).stars.obj i

lemma starOf_val (i) :
    (starOf m st i).val = T.star i.1 i.property.2 := rfl


lemma starOf_delay {i j : FaceIx K} (h : i ≤ j)
    (ne : (starOf m st i).val.root ≠ (starOf m st j).val.root) :
    (starOf m st i).val.Delay T.δ (starOf m st j).val := by
  intro x hx
  let y := (starOf m st i).val.root
  let z := (starOf m st j).val.root
  have ym : y ∈ (starOf m st j).val.face := h (starOf m st i).val.root_mem
  refine (T.support y z _ ?_).1
  exact lt_trans (add_pos (hx.1 y ym)
    (mul_pos (Real.exp_pos _) (hx.1 z (starOf m st j).val.root_mem))) (hx.2 y ⟨ym,ne⟩)

/-- Restrict to smaller positive list. -/
def view (sub : K' ⊆ K) :
    sample m st ⟶ sample (m.sub sub) (sub.trans st) :=
  homOfLE (Sample.ofArrow ⟨sub,fun _ => le_rfl⟩)

variable {C : Type*} [Category C] [Preadditive C]
  [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
  {W : C}
  {I : Type} {b c : PBase W I}

lemma sample_drive (X : Short s ⥤ PCat b)
    (h : ∀ ⦃A B⦄ (f : A ⟶ B),
      A.val.root = B.val.root ∨ A.val.Delay T.δ B.val → Forward (X.map f)) :
    Drive ((sample m st).stars ⋙ X) :=
  fun _ _ f => h _ (or_iff_not_imp_left.mpr (starOf_delay m st (leOfHom f)))

lemma rolls_view (X : Short s ⥤ PCat b) (sub : K' ⊆ K) :
    Rolls X (view m st sub) := by
  intro i
  change Forward (X.map (𝟙 _))
  rw [X.map_id]
  exact Forward.id _


/-- Chosen complex and framing. -/
structure Lyre (X : Short s ⥤ PCat b) (m : T.Tuned K) (st : K ⊆ s) where
  reel : CochainComplex (PCat b) ℤ
  frame : Gear X (sample m st) reel
  drv : Driven frame

namespace Lyre

variable {m st}
  {X : Short s ⥤ PCat b} {X' : Short K' ⥤ PCat c}
  (y : Lyre X m st)

lemma go : Going y.reel := y.drv.going

/-- Projections. -/
abbrev π (n) (i : FaceIx K) : y.reel.X n ⟶ X.obj (starOf m st i) := y.frame.π n i

lemma forward (n) (i) : Forward (y.π n i) := y.drv.π ..

variable {D : Type*} [Category* D] [Preadditive D]

abbrev cut (U : FCat b ⥤ D) [U.Additive] := y.go.cut U

variable (sub : K' ⊆ K) (x : Lyre X' (m.sub sub) (Finset.Subset.refl _))
  {F : PCat c ⥤ PCat b} [F.Additive] [PreservesForward F]
  {w : Move (short_mono (sub.trans st)) F X' X} (g : w.Flows)
  (U : FCat b ⥤ D) [U.Additive]

/-- After cutting, restriction from joint to smaller, extended by F. -/
def tap (g : w.Flows) (U : FCat b ⥤ D) [U.Additive] :
    y.cut U ⟶ (x.go.map F).cut U :=
  (rolls_view m st X sub).cut y.drv (g.push x.drv) U

abbrev render {A B : PCat b} {f : A ⟶ B} (hf : Forward f) :
    U.obj (.of A) ⟶ U.obj (.of B) := U.map ⟨f,hf⟩

@[reassoc] lemma tap_π (n) (i : FaceIx K') :
    (y.tap sub x g U).f n ≫
        render U ((x.forward n i).map F) ≫
        render U (g.hom (starOf _ _ i)) =
      render U (y.forward n (liftFace sub i)) := by
  let r := rolls_view m st X sub
  have h := r.cut_π y.drv (g.push x.drv) U n i
  have e : r.leg y.drv (g.push x.drv) i = 𝟙 _ :=
    FCat.Hom.ext (X.map_id _)
  erw [e,U.map_id,Category.comp_id] at h
  erw [render,render,← U.map_comp]
  exact h



/-- Characterization via the face formula with the port. -/
lemma eq_tap (f : y.cut U ⟶ (x.go.map F).cut U)
    (h : ∀ (n : ℤ) (i : FaceIx K'),
        f.f n ≫ render U ((x.forward n i).map F) ≫ render U (g.hom (starOf _ _ i)) =
          render U (y.forward n (liftFace sub i))) :
    f = y.tap sub x g U := by
  ext n
  refine ((g.push x.drv).cut U).π_ext (fun i _ => ?_)
  have e := (h n i).trans (y.tap_π sub x g U n i).symm
  erw [render,render, ← U.map_comp] at e
  exact e

end Lyre
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear
