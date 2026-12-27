module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Roll.Haze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filament.Thread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Mer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Whorl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fast12.RealVanish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.Presentation


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat P3.Stars

variable {C : Type*} [Category* C] [Abelian C]

namespace Spindle

variable {R : P2.Realization} (J : Air R ⥤ C)

abbrev gyre : Roll R.W.tameA ⥤ C := Roll.gust ⋙ Air.ocean R ⋙ J


end Spindle


namespace Spindle

variable (B : Basin) (J : Air B.R ⥤ C) (Y : Primary)

@[instance_reducible] def whorl : B.Rim ⥤ Roll B.R.W.tameA :=
  (restrict B.rim_domain.valid).obj (B.rotor Y)

@[instance_reducible] def signal : B.Rim ⥤ IP C :=
  whorl B Y ⋙ gyre J ⋙ IP.const

@[instance_reducible] def weft : B.Rim ⥤ IP C :=
  whorl B Y ⋙ Roll.S (gyre J)

@[instance_reducible] def silence : B.Rim ⥤ IP C :=
  whorl B Y ⋙ Roll.K (gyre J)

@[instance_reducible] def murmur : weft B J Y ⟶ signal B J Y :=
  Functor.whiskerLeft _ (Roll.see _)

@[instance_reducible] def hush : silence B J Y ⟶ weft B J Y :=
  Functor.whiskerLeft _ (Roll.fade _)

instance mono_murmur (s) : Mono ((murmur B J Y).app s) :=
  inferInstanceAs (Mono (Roll.silk (gyre J) _).see)

instance : Mono (murmur B J Y) :=
  NatTrans.mono_of_mono_app _

section

variable {Y} {Z : Primary} (f : Y ⟶ Z)

@[instance_reducible] def whorlCoeff : whorl B Y ⟶ whorl B Z :=
  (restrict B.rim_domain.valid).map (B.rotorCoeff f)

@[instance_reducible] def signalCoeff : signal B J Y ⟶ signal B J Z :=
  Functor.whiskerRight (whorlCoeff B f) _

@[instance_reducible] def weftCoeff : weft B J Y ⟶ weft B J Z :=
  Functor.whiskerRight (whorlCoeff B f) _

@[instance_reducible] def silenceCoeff : silence B J Y ⟶ silence B J Z :=
  Functor.whiskerRight (whorlCoeff B f) _

@[reassoc]
lemma murmur_coeff :
    weftCoeff B J f ≫ murmur B J Z = murmur B J Y ≫ signalCoeff B J f := by
  ext
  exact Roll.S_map ..

@[reassoc]
lemma hush_coeff :
    silenceCoeff B J f ≫ hush B J Z = hush B J Y ≫ weftCoeff B J f := by
  ext
  exact Roll.fade_nat ..

end

/-! ### Regularity -/

private lemma large : 0 < 200 * T₀ := by linarith [T₀_pos]

lemma whorl_fast : Fast12 (whorl B Y) (200 * T₀) (fun _ => B.R.b) :=
  (B.rotor_fast Y _).restrict _

attribute [local instance] Abelian.hasFiniteBiproducts HasFastSums.hasFiniteBiproducts

lemma regular (F : Roll B.R.W.tameA ⥤ C) [F.Additive] :
    P3.Stars.Regular (whorl B Y ⋙ F) B.stars := by
  have h := (B.rotor_fast Y (200*T₀)).fast13 (Stage.long B.stars large).span.large
  have r := ((h.abs13.map F).tests13.stable large).regular
  exact r.restrict B.rim_domain B.rim_domain.valid le_rfl

variable [J.Additive]

lemma regular_weft :
    P3.Stars.Regular (weft B J Y ⋙ Pro.const) B.stars := regular B Y (Roll.S (gyre J) ⋙ Pro.const)

lemma regular_silence :
    P3.Stars.Regular (silence B J Y ⋙ Pro.const) B.stars := regular B Y (Roll.K (gyre J) ⋙ Pro.const)

lemma regular_signal :
    P3.Stars.Regular (signal B J Y ⋙ Pro.const) B.stars := regular B Y (gyre J ⋙ IP.const ⋙ Pro.const)

/-! ### Vanishing of the invisible -/

open HomologicalComplex

lemma quiet (F : FaceLimit (silence B J Y ⋙ Pro.const))
    {I : Finset ℝ} (hi : ↑I ⊆ B.model.axes)
    (n : ℤ) (hn : n < I.card) :
    IsZero (((faceCochain 0 I).obj F.diagram).homology n) :=
  (whorl_fast B Y).formal_zero (.short _ large)
    (Roll.K (gyre J) ⋙ Pro.const) (fun _ => ⟨1, fun f h => by
      have : IsIso ((Roll.K (gyre J)).map (𝟙 _ - f)) :=
        Roll.K_delayed _ zero_lt_one _ h
      exact inferInstanceAs (IsIso (Pro.const.map ((Roll.K (gyre J)).map (𝟙 _ - f))))⟩)
    F hi 0 n (by omega)

end Spindle



namespace Spindle

open Shore Wide Category

variable {R : P2.Realization} (X : Shore R) (J : Air R ⥤ C)

/-! ### Completion in integer coordinates -/


def window (k l : ℤ) : X.B ⟶ (heart R).obj (X.port.B.B k l) :=
  (X.single.basis.coords.proj (Moderate.const _ k) (Moderate.const _ l)).isRMap_row.toHom

def windowLift (k l : ℤ) : (heart R).obj (X.port.B.B k l) ⟶ X.B :=
  (X.single.basis.coords.incl (Moderate.const _ k) (Moderate.const _ l)).isRMap_col.toHom

abbrev shade (k : ℤ) : X.B ⟶ X.B := X.B.mask (X.B.ge k)

lemma shade_window (k l : ℤ) :
    shade X k ≫ window X k l = window X k l :=
  byLiteral (X.basis.coords.mask_proj_of_le _ (fun _ h _ => h))

lemma window_tr {k l i j : ℤ} (ki : (i:ℝ) ≤ k) (jl : (j:ℝ) ≤ l) :
    window X k l ≫ (heart R).map (X.port.B.tr ki jl) = shade X k ≫ window X i j := by
  have e := Band.Hom.laurent_proj (𝟙 X.port.B) X.basis.coords X.basis.coords (.id _ ki) (.id _ jl)
  rw [Band.Hom.app_id,Band.Hom.laurent_id,id_comp] at e
  exact byLiteral e.symm


abbrev shaft : L R ⥤ C := fog R ⋙ Air.lee J

abbrev silk (J : Air R ⥤ C) (X : Shore R) : Filament C where
  V := (shaft J).obj X.B
  trim k := (shaft J).map (shade X k)
  high := (Roll.silk (gyre J) X.spindle).high

omit [Abelian C] in
lemma silk_eq : silk J X = Roll.silk (gyre J) X.spindle := rfl

omit [Abelian C] in
lemma shade_trim (k : ℤ) : (shaft J).map (shade X k) = (silk J X).trim k := rfl


/-- Comparison to a realized archimedean band. -/
structure Spool (A : Band C) where
  go (k l : ℤ) : (shaft J).obj ((heart R).obj (X.port.B.B k l)) ≅ A.B k l
  square {k l i j : ℤ} (hi : (i:ℝ) ≤ k) (hj : (j:ℝ) ≤ l) :
    (go k l).hom ≫ A.tr hi hj = (shaft J).map ((heart R).map (X.port.B.tr hi hj)) ≫ (go i j).hom

namespace Spool
variable [J.Additive] {X J} {A : Band C} (c : Spool X J A)

def thread : (silk J X).Thread A where
  read k l := (shaft J).map (window X k l) ≫ (c.go k l).hom
  lift k l := (c.go k l).inv ≫ (shaft J).map (windowLift X k l)
  lift_read k l := by
    have e : windowLift X k l ≫ window X k l = 𝟙 _ :=
      byLiteral (X.basis.coords.incl_proj k l)
    rw [assoc, ← Functor.map_comp_assoc,e,(shaft J).map_id,id_comp,Iso.inv_hom_id]
  trim_read k l := by
    rw [← shade_trim,← Functor.map_comp_assoc,shade_window]
  read_lift {k l} h := by
    have e : window X k l ≫ windowLift X k l = shade X k - shade X l :=
      (show window .. ≫ _ = X.B.mask (X.B.mid k l) from
        byLiteral (X.basis.coords.proj_incl k l)).trans
        (eq_sub_of_add_eq (X.B.middle_tail_add h))
    rw [assoc,Iso.hom_inv_id_assoc,← Functor.map_comp,e,Functor.map_sub,shade_trim,shade_trim]
  read_tr _ _ := by
    rw [assoc,c.square,← shade_trim,← Functor.map_comp_assoc,← Functor.map_comp_assoc,window_tr]


variable {U : Log.Raw R.A} (b : (heart R).obj U ⟶ X.B)

/-- Formula testing a piece supported on a single tail, against a
proposed column of the completed band. -/
lemma lands {k : ℤ} (hb : b ≫ shade X k = b)
    (t : (flash (Air.lee J)).obj ((heart R).obj U) ⟶ A.tail k)
    (tw : ∀ l : ℤ, t ≫ A.tailπ k l =
      (flash (Air.lee J)).map (b ≫ window X k l) ≫ IP.const.map (c.go k l).hom) :
    ∃ s, s ≫ (silk J X).see = (flash (Air.lee J)).map b ∧
      s ≫ c.thread.pool = t ≫ A.tailι k := by
  let s := (flash (Air.lee J)).map b ≫ (silk J X).tap k
  have trim : (flash (Air.lee J)).map b ≫ IP.const.map ((silk J X).trim k)
      = (flash (Air.lee J)).map b :=
    ((flash (Air.lee J)).map_comp b (shade X k)).symm.trans (congrArg _ hb)
  have e : s ≫ (silk J X).see = (flash (Air.lee J)).map b := by
    unfold s
    erw [assoc,Filament.tap_see]
    exact trim
  refine ⟨s,e, A.into_laur_ext ?_⟩
  suffices ∀ l : ℤ, (s ≫ c.thread.pool) ≫ A.headπ l = (t ≫ A.tailι k) ≫ A.headπ l by
    intro r
    rw [← A.headπ_tr (Int.le_ceil r), ← assoc (_ ≫ _), this, assoc]
  intro l
  rw [assoc,c.thread.pool_head s k, assoc t,A.tailι_headπ, ← assoc s,e, ← assoc t,tw]

  · rw [Functor.map_comp, assoc, assoc]
    rw [show c.thread.read k l = (shaft J).map _ ≫ _ from rfl, IP.const.map_comp_assoc]
    rfl
  · rw [← assoc,e]
    exact trim


variable (q : ℝ) (z : DSeq.core U ⟶ ((X.X q).band Shore.arch).LA) (k : ℤ)
  (hz : z.Allows 0 k) (bz : b.mat = (z ≫ X.betaLA q).mat)
include hz bz

omit c [J.Additive] in
lemma shade_of_allows : b ≫ shade X k = b := by
  have h := (DSeq.col_allows_iff (z ≫ X.betaLA q)).mp
    (hz.comp (Band.Hom.Allows.laurent _ X.basis.coords ((X.port.fits q).refl k)))
  exact byLiteral h (congrArg (fun m => m.comp (shade X k).mat) bz) bz

omit c [J.Additive] in
lemma window_of_allows (l : ℤ) (p : U ⟶ ((X.X q).band Shore.arch).B k l)
    (hp : z ≫ ((X.frame q).band Shore.arch).coords.proj k l = DSeq.coreMap p) :
    b ≫ window X k l = (heart R).map (p ≫ X.port.betaBand q k l) := by
  have e := Band.Hom.col_laurent_proj (X.port.beta q)
    ((X.frame q).band Shore.arch).coords X.basis.coords
    ((X.port.fits q).refl k) ((X.port.fits q).refl l) hz
  rw [← assoc z (Band.Coords.proj ..), hp,
      DSeq.coreMap_comp, ← assoc] at e
  exact byLiteral e (congrArg (fun m => m.comp (window X k l).mat) bz)

end Spool

/-! ### Support

An input supported above a literal lower bound maps to the union of tails.
Any compact test there is already supported above such a bound.
-/

abbrev shadeIP (k : ℤ) := (flash (Air.lee J)).map (shade X k)

lemma see_exists {U} (f : U ⟶ (flash (Air.lee J)).obj X.B) {k : ℤ}
    (h : f ≫ shadeIP X J k = f) :
    ∃ g, g ≫ (silk J X).see = f := by
  refine ⟨f ≫ (silk J X).tap k, ?_⟩
  erw [assoc, Filament.tap_see]
  exact h

lemma see_bound {U} (f : Ind.yoneda.obj U ⟶ (silk J X).S) :
    ∃ k : ℤ, ∀ i ≤ k,
      f ≫ (silk J X).see ≫ shadeIP X J i = f ≫ (silk J X).see := by
  obtain ⟨k,u,h⟩ := Ind.stage (colimit.isColimit (silk J X).strands) f
  change u ≫ (silk J X).feed k.unop = f at h
  refine ⟨k.unop, fun i hi => ?_⟩
  erw [← h, assoc, Filament.feed_see_assoc, assoc, Filament.feed_see]
  congr 1
  change IP.const.map _ ≫ IP.const.map ((silk J X).trim i) = _
  rw [← IP.const.map_comp, Filament.incl_trim _ hi]

end Spindle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
