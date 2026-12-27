module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticClose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Fits.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtlanticSplit

/-!
# Supported Laurent constructions

Support is tested separately on the slot projectives (`selvage`)
and the matrix entries (`hem`).
-/

@[expose] public noncomputable section

/-!
## Support of smooth moves

For support throughout the archive, work on the *total* footprint
(the spread of `model.axes`). No size or cardinality bound on it
is required.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore

/-- Block on all axes. -/
abbrev block (C : Context) := C.inBlock C.model.axes

/-- Tameness system testing support only. -/
abbrev seam (C : Context) := Raw.supportSys (block C)

variable (C : Context) (U : Primary) {a b : C.Coast}

lemma axis_le (a : C.Coast) : C.inBlock ((C.rock a).axes C) ≤ block C :=
  C.inBlock_mono (C.rock_valid a).subset

lemma axis_pair_le (a b : C.Coast) :
    C.inBlock ((C.rock a).axes C ∪ (C.rock b).axes C) ≤ block C :=
  C.inBlock_mono (Set.union_subset (C.rock_valid a).subset (C.rock_valid b).subset)

theorem frame_over (a : C.Coast) (q) : ((C.buoy U a).frame q).Over (block C) :=
  (Ribbon.Valid.frame_over (C := C) (r := (C.rock a).prim U q)
    ((C.rock_valid a).tag _)).mono (axis_le C a)

theorem switch_over (h : a ≤ b) {q r}
    (e : (C.rock a).star.CanSwitch (C.rock b).star q r) :
    (Ribbon.res C ((C.rock a).prim U q) ((C.rock b).prim U r)).Over (block C) :=
  (Ribbon.primary_over (C.rock_valid a) (C.rock_valid b)
    (C.rock_star h) C.rock_base e U).mono (axis_pair_le C a b)

theorem cArr_over (h : a ≤ b) (e : a.center = b.center) (q) :
    ((C.cArr U h e).app q).Over (block C) :=
  switch_over C U h ((C.rock_steer h e).can q)

theorem cRemove_over (m : Paddle C.R.b) {j r} (h : a.Cover b j r m.w) (q) :
    ((C.cRemove U m h).app q).Over (block C) :=
  (((C.rock_run m h).tag _).toFits.remove_over
      ((C.rock_valid b).tag _) ((C.rock_valid a).tag _)).mono (axis_le C b)

theorem swell (h : a.Shrink b) (q) :
    ∃ e : Epic ((C.cArr U h.le h.center).app q),
      Epic.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => e) ∧
      Epic.Tame (seam C) Place.sizeR (0 : Unit → ℝ) (fun _ => e) := by
  have sh : ((C.rock a).prim U q).Shrink ((C.rock b).prim U q) :=
    (C.rock_shrink h).withTag _
  refine ⟨_, sh.tame ((C.rock_valid a).tag _) ((C.rock_valid b).tag _), ?_⟩
  intro I u r _
  refine ⟨.const .., ?_⟩
  intro _ _ hi i k l
  exact axis_le C a
    (sh.epic_over ((C.rock_valid a).tag _) ((C.rock_valid b).tag _) _ (hi i) k l)

variable {U} {V W : Primary}

theorem cCoeff_over (f : U ⟶ V) (a : C.Coast) (q) :
    ((C.cCoeff f a).app q).Over (block C) :=
  (Ribbon.primary_arrow_over (A := U) (B := V) (C.rock_valid a) f.hom q).mono (axis_le C a)

theorem coeff_swell (a : C.Coast) (f : U ⟶ V) (g : V ⟶ W)
    (h : Coeff.Designated f.hom g.hom) (q) :
    ∃ e : ESES ((C.cCoeff f a).app q) ((C.cCoeff g a).app q),
      ESES.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => e) ∧
      ESES.Tame (seam C) Place.sizeR (0 : Unit → ℝ) (fun _ => e) := by
  refine ⟨_, Ribbon.primary_eses_tame (M := U) (N := V) (O := W)
              (C.rock_valid a) h q _, ?_⟩
  intro I u r _
  refine ⟨.const .., ?_⟩
  intro _ _ _
  refine .of_over fun _ => ?_
  exact (Ribbon.primary_split_over (M := U) (N := V) (O := W)
    (C.rock_valid a) h q _ _ _).mono (axis_le C a)

end BSD.P4.Invariant

/-!
## Supported Atlantic structures
-/

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore Laurent

variable (C : Context)

/-- Entrywise support. -/
abbrev hem {X Y : L C.R} (f : X ⟶ Y) :=
  ∀ i j, (f.mat i j).over (block C)

/-- Support of the chosen slot projectives. -/
abbrev selvage (X : L C.R) :=
  ∀ i, (X.seq.obj i).over (block C)

theorem hem_of_tame {X Y : DSeq (Raw C.R.A)} {f : X ⟶ Y}
    (h : DSeq.Tame (seam C) (0 : Unit → ℝ) (fun _ => f)) (i j) :
    (f.mat i j).over (block C) :=
  h.entries ⟨(), j, i⟩

section
variable (A : Sea C.R) (hA : A.frame.Over (block C))
include hA

theorem band_tame (v) :
    Band.Coords.Tame (seam C) (0 : Unit → ℝ) (fun _ => A.coords.band v) :=
  (hA.tame (h := Place.sizeR)).coords.band (.const ..)

theorem selvage_LA (v) : selvage C (A.LA v) :=
  fun i => (band_tame C A hA v).LA.obj ⟨(),i⟩

theorem bandIncl_over (v k l) : hem C (A.bandIncl v k l) :=
  hem_of_tame C ((band_tame C A hA v).incl (.const ..) (.const ..))

theorem bandProj_over (v k l) : hem C (A.bandProj v k l) :=
  hem_of_tame C ((band_tame C A hA v).proj (.const ..) (.const ..))

variable (s : Finset (Place ℚ)) (a : Pole (Place ℚ))

theorem model_tame (hs) :
    Model.Tame (seam C) Place.sizeR (0 : Unit → ℝ) (fun _ => A.model s a hs) :=
  hA.tame.model _ (.const ..) (.const ..) _

theorem selvage_Y (hs) : selvage C (A.Y s a hs) :=
  fun i => (model_tame C A hA s a hs).Y.obj ⟨(),i⟩

theorem proj_over (hs) (v : s) :
    hem C (RCat.σι (fun w : s => A.LA w) v ≫ A.proj s a hs) := by
  intro i j
  rw [RCat.σι_comp_apply]
  exact hem_of_tame C (model_tame C A hA s a hs).proj i ⟨v,j⟩

theorem sec_over (hs) (v : s) :
    hem C (A.sec s a hs ≫ RCat.σπ (fun w : s => A.LA w) v) := by
  intro i j
  rw [RCat.comp_σπ_apply]
  exact hem_of_tame C (model_tame C A hA s a hs).sec ⟨v,i⟩ j

theorem close_over {s t a b k} (hs) (e : Closing s t a b k) : hem C (A.closeY hs e) :=
  hem_of_tame C ((model_tame C A hA s a hs).closeY
    (model_tame C A hA t b (e.sub hs)) hA.tame (fun _ => e))

end

section

variable {X Y Z : Calm C.R} {q : ℝ}

theorem calm_Y_over (hx : (X.frame q).Over (block C)) (hy : (Y.frame q).Over (block C))
    {f : X ⟶ Y} (hf : (f.app q).Over (block C)) (s a hs) :
    hem C ((f.sea q).actY s a a hs) := by
  obtain ⟨t,h⟩ := f.flat
  intro i j
  rw [Atlantic.ofSmooth_actY _ _ _ (f.wet q).lifts]
  exact hem_of_tame C ((model_tame C (X.sea q) hx s a hs).actY
    (model_tame C (Y.sea q) hy s a hs) hf.tame (.shift (.const ..)) (fun _ => h q)) i j

private theorem swellY (hx : (X.frame q).Over (block C)) (hy : (Y.frame q).Over (block C))
    (f : X ⟶ Y) (hf : (f.app q).Over (block C))
    {e : Epic (f.app q)}
    (h₀ : Epic.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => e))
    (h₁ : Epic.Tame (seam C) Place.sizeR (0 : Unit → ℝ) (fun _ => e))
    (s a hs) :
    ∃ e : SplitEpi ((f.sea q).actY s a a hs), hem C e.section_ :=
  ⟨Atlantic.ofSmooth_actY_split (hf := (f.wet q).lifts) h₀
    (f.steady.app (.const ..)) s a hs,
   hem_of_tame C (h₁.Y hx.tame hy.tame (model_tame C (X.sea q) hx s a hs)
      (model_tame C (Y.sea q) hy s a hs) hf.tame)⟩

private theorem swellSES (hx : (X.frame q).Over (block C)) (hy : (Y.frame q).Over (block C))
    (hz : (Z.frame q).Over (block C))
    (f : X ⟶ Y) (hf : (f.app q).Over (block C)) (g : Y ⟶ Z) (hg : (g.app q).Over (block C))
    {e : ESES (f.app q) (g.app q)}
    (h₀ : ESES.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => e))
    (h₁ : ESES.Tame (seam C) Place.sizeR (0 : Unit → ℝ) (fun _ => e))
    (s a hs) :
    ∃ e : Splitting ((f.sea q).actY s a a hs) ((g.sea q).actY s a a hs),
      hem C e.r ∧ hem C e.s :=
  let p := h₁.Y hx.tame hy.tame hz.tame (model_tame C (X.sea q) hx s a hs)
    (model_tame C (Y.sea q) hy s a hs) (model_tame C (Z.sea q) hz s a hs)
    hf.tame hg.tame
  ⟨Atlantic.ofSmooth_actY_ses (hf := (f.wet q).lifts) (hg := (g.wet q).lifts) h₀
    (f.steady.app (.const ..)) (g.steady.app (.const ..)) s a hs, hem_of_tame C p.r, hem_of_tame C p.s⟩

end

theorem shrinkY (U : Primary) {a b : C.Coast} (h : a.Shrink b) (q s k hs) :
    ∃ e : SplitEpi (((C.cArr U h.le h.center).sea q).actY s k k hs), hem C e.section_ :=
  let ⟨_, h₀, h₁⟩ := swell C U h q
  swellY C (frame_over C U a q) (frame_over C U b q) _
    (cArr_over C U h.le h.center q) h₀ h₁ s k hs

theorem deliveryY (a : C.Coast) {U V W : Primary} (f : U ⟶ V) (g : V ⟶ W)
    (h : Coeff.Designated f.hom g.hom) (q s k hs) :
    ∃ e : Splitting (((C.cCoeff f a).sea q).actY s k k hs)
                      (((C.cCoeff g a).sea q).actY s k k hs),
      hem C e.r ∧ hem C e.s :=
  let ⟨_, h₀, h₁⟩ := coeff_swell C a f g h q
  swellSES C (frame_over C U a q) (frame_over C V a q) (frame_over C W a q)
    _ (cCoeff_over C f a q) _ (cCoeff_over C g a q) h₀ h₁ s k hs

end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
