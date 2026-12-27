module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Fast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EvalTwin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Main
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prominence.Furnace.Furnace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model.ModelSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Scope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Resolve


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory Limits P3.Vol P3.Stars SharedCat Depth
open Prominence P3.Telescope Scope

noncomputable section

variable {I : Type}

/-! ## Upper-triangular reflection of the telescope meter

To show the estimates in the Theater on FlagBan, it suffices
to forget flags and check them in the unflagged Theater.
The thin generator's Needle test depends on rank; for FlagBan
use the rank of the ambient map. The test on arbitrary coefficients
then just uses compatibility with tsum.
-/

open FlagBan Model
section
variable {P : Probe} [P.Saturated]

@[instance_reducible]
private def shrinks : ShrinkRank (FlagBan ℝ P) where
  rk f := ShrinkRank.rk f.hom
  zero := ShrinkRank.zero (C := Ban ℝ P)
  add_le f g := ShrinkRank.add_le f.hom g.hom
  comp_left f g := ShrinkRank.comp_left f.hom g.hom
  comp_right f g := ShrinkRank.comp_right f.hom g.hom
  shrink f := ShrinkRank.shrink f.hom

end
attribute [local instance] shrinks
section
variable {P : Probe} [P.Saturated]

private lemma hom_sum {X Y : FlagBan ℝ P} (f : I → (X ⟶ Y)) :
    (∑' i, f i).hom = ∑' i, (f i).hom :=
  hom_isometry.isClosedEmbedding.map_tsum f (g := (U ℝ P).mapAddHom)

private lemma hom_comp {X Y Z : FlagBan ℝ P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

private lemma lift_need {X Y : Twin (FlagBan ℝ P)} {f : X ⟶ Y} {L H}
    (h : Needle ((twinU P).map f) L H) : Needle f L H := by
  intro A B u v hv
  change ShrinkRank.rk (∑' y, (∑' x, u x ≫ f y x 0) ≫ v y).hom ≤ _
  simp only [hom_sum, hom_comp]
  exact h (fun x => (u x).hom) (fun y => (v y).hom) (fun y hy => by rw [hv y hy]; rfl)

variable {A : ℝ} {d : I → ℝ} {X Y : I → Twin (FlagBan ℝ P)}
  {f : ∀ i, X i ⟶ Y i}

private lemma lift_paid (h : Paid A d 0 (fun i => (twinU P).map (f i))) :
    Paid A d 0 f :=
  let ⟨l,k,g⟩ := h
  ⟨l,k,(twinU_reflects P).dWt g⟩

private lemma lift_pin (h : Pinhole A d (fun i => (twinU P).map (f i))) :
    Pinhole A d f where
  paid := lift_paid h.paid
  static i y x n := FlagBan.hom_ext (h.static i y x n)
  rank := by
    obtain ⟨ε,hε,r⟩ := h.rank
    refine ⟨ε,hε,fun c hc => ?_⟩
    obtain ⟨B,p,u⟩ := r c hc
    exact ⟨B,p,fun i t ht => lift_need (u i t ht)⟩

end

-- The preadditive instance is expensive to unfold during TC search.
attribute [local irreducible] FlagBan.instPreadditive
private abbrev indicator (e : Epoch) :=
  Model.meter (FlagBan ℝ e.R.sat) Furnace.nonneg

private abbrev engine (e : Epoch) : Meter.Drive (indicator e) :=
  Model.drive _ _

variable {e : Epoch} {s : Finset ℝ} (hs : e.Zone s)
    (W : FlagOn e.R.W.arch)
    (invFlag : (e.RS s : Set _) ⊆ {f : End e.R.W.arch | W.bundle.Pres W.bundle f})

private lemma lift_rapid {d : I → ℝ} {hd : ∀ i, 0 ≤ d i} {a : ℝ}
    {X Y : PCat (Scope.base e s hd)} (f : X ⟶ Y) (hf : Del a f) :
    Rapid Furnace.exponent d a (fun i => (PCat.evalTwinFlag W.bundle _ i invFlag).map f) :=
  let ⟨l,k,h⟩ := Scope.rapid f hf
  ⟨l,k,fun s hs => (twinU_reflects _).dWt (h s hs)⟩

private abbrev here :=
  e.spark hs none 0 ⋙ PCat.evalTwinFlag W.bundle _ () invFlag

private abbrev watch {d : I → ℝ} {hd : ∀ i, 0 ≤ d i} (i : I) :=
  Fast.forget (PCat (Scope.base e s hd)) ⋙ PCat.evalTwinFlag W.bundle _ i invFlag

private lemma lift_fast {d : I → ℝ} {hd : ∀ i, 0 ≤ d i}
    {X Y : Fast (PCat (Scope.base e s hd))} (f : X ⟶ Y) :
    (engine e).rapid.Good d (fun i => (watch W invFlag i).map f) :=
  lift_rapid W invFlag f.f f.fast

section

variable {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ}
  {A B : I → Short s} (hA : Oven.Ready c d A) (hB : Oven.Ready c d B)
  (f : ∀ i, A i ⟶ B i)
include hd hA hB

omit hA hB in
private lemma same
    (hA' : e.Good (oven hd) (fun _ => none) (fun _ => 0) A)
    (hB' : e.Good (oven hd) (fun _ => none) (fun _ => 0) B)
    (root : ∀ i, (A i).val.root = (B i).val.root) (i : I) :
    (here hs W invFlag).map (f i) =
      (watch W invFlag i).map (hA'.frost hB' hs (fun i => leOfHom (f i)) root le_rfl) :=
  congrArg (PCat.evalTwinFlag W.bundle _ () invFlag).map
    (e.pointMap_same hs _ (leOfHom (f i)) (root i) le_rfl)

private lemma stay (root : ∀ i, (A i).val.root = (B i).val.root) :
    (engine e).rapid.Good d (fun i => (here hs W invFlag).map (f i)) := by
  rw [funext (same hs W invFlag hd f (Oven.good e hd 0 hA) (Oven.good e hd 0 hB) root)]
  exact lift_fast W invFlag _

private lemma lift_split (root : ∀ i, (A i).val.root = (B i).val.root)
    (h : IsSplitEpi ((Oven.good e hd 0 hA).frost (Oven.good e hd 0 hB) hs
      (fun i => leOfHom (f i)) root le_rfl)) :
    (engine e).rapid.Split d (fun i => (here hs W invFlag).map (f i)) := by
  obtain ⟨⟨s⟩⟩ := h
  rw [funext (same hs W invFlag hd f (Oven.good e hd 0 hA) (Oven.good e hd 0 hB) root)]
  exact ⟨_, lift_fast W invFlag s.section_, fun i => (s.map (watch W invFlag i)).id⟩

private lemma split_at {J} (h : ∀ i, Oven.Sub J (A i) (B i)) :
    (engine e).rapid.Split d (fun i => (here hs W invFlag).map (f i)) :=
  lift_split hs W invFlag hd hA hB f (fun i => (h i).root) (Oven.split e hd 0 hs hA hB h _)

private lemma split_all (w : ∀ i, Subwindows (A i).val (B i).val) :
    (engine e).rapid.Split d (fun i => (here hs W invFlag).map (f i)) := by
  apply (engine e).split_fin s.powerset (fun i => (A i).val.face.erase (A i).val.root)
  · exact fun i => Finset.mem_powerset.mpr ((Finset.erase_subset ..).trans (A i).face_subset)
  · exact fun t _ p h => split_at hs W invFlag (fun i => hd (p i)) (fun i => hA (p i))
      (fun i => hB (p i)) (fun i => f (p i)) (J := t) (fun i => ⟨w _,h i⟩)

end

section

variable {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ}

include hd in
private lemma join (k : ∀ i, Cut (short s) c (d i)) :
    ∃ (l : ∀ i, (here hs W invFlag).obj (k i).lhs ⟶ (here hs W invFlag).obj (k i).top)
      (r : ∀ i, (here hs W invFlag).obj (k i).rhs ⟶ (here hs W invFlag).obj (k i).top),
      (engine e).rapid.Good d l ∧ (engine e).rapid.Good d r ∧
      ∀ i, (here hs W invFlag).map (k i).L ≫ l i + (here hs W invFlag).map (k i).R ≫ r i = 𝟙 _ := by
  have cal := Oven.calix e hd 0 k
  obtain ⟨w⟩ := cal.split hs
  refine ⟨_,_, lift_fast W invFlag w.a, lift_fast W invFlag w.b, fun i => ?_⟩
  rw [same hs W invFlag hd (fun i => (k i).L) cal.top cal.lhs (fun _ => rfl) i,
    same hs W invFlag hd (fun i => (k i).R) cal.top cal.rhs (fun _ => rfl) i]
  exact (w.map (watch W invFlag i)).total

private lemma diagram {J : Finset ℝ} {E : I → Insertion (short s) J}
    (h : e.Ripe (oven hd) (fun _ => none) (fun _ => 0) E) (i : I) :
    (E i).diagram (here hs W invFlag) = h.cube hs ⋙ PCat.evalTwinFlag W.bundle _ i invFlag := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro r t f
  exact heq_of_eq (same hs W invFlag hd (fun i => (E i).stars.map f)
    (h.good r) (h.good t) (fun _ => rfl) i)

end

private theorem still (p : ℕ) (hp : Furnace.exponent + 1 < p) :
    Still (engine e).rapid (here hs W invFlag) (fun _ => e.R.b) p where
  stay hd _ _ _ hA hB root f := stay hs W invFlag hd hA hB f root
  split hd _ _ _ hA hB w f := split_all hs W invFlag hd hA hB f w
  join hd _ k := join hs W invFlag hd k
  remove hd _ _ _ excess := by
    have h := Oven.ripe e hd 0 excess
    rw [funext (diagram hs W invFlag hd h)]
    refine ⟨(fun i => (h.removals hs).map _),
      (fun _ _ _ a => lift_rapid W invFlag _ (h.removals_del hs a)), ?_⟩
    intro gap l hl nd _ t
    simp only [Removals.residual_map]
    apply lift_pin
    exact h.thin hs 0 gap l nd (hl.symm ▸ hp) t
  activate hd _ _ E gap r t f := lift_split hs W invFlag hd
    (fun i => (gap i).ctrl r) (fun i => (gap i).ctrl t)
    (fun i => (E i).stars.map f) (fun _ => rfl) (Oven.activate e hd 0 hs gap f)

end

attribute [local irreducible] FlagBan.instPreadditive
attribute [local instance] shrinks
attribute [local instance] Abelian.hasFiniteBiproducts

/-- All telescope hypotheses for the unplaced reference systems evaluated
with invariant flag. For any reserve count above exponent+1. -/
public theorem telescopes (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) (size : 3 ≤ s.card)
    (W : FlagOn e.R.W.arch)
    (invFlag : (e.RS s : Set _) ⊆ {f : End e.R.W.arch | W.bundle.Pres W.bundle f})
    (p : ℕ) (hp : Furnace.exponent + 1 < p) :
    let Y := e.spark hs none 0 ⋙ PCat.evalTwinFlag W.bundle _ () invFlag
    Fast12 Y horizon (fun _ => e.R.b) ∧
      ∃ m, Meter.Lawful m ∧ Nonempty (Summation m) ∧ Estimates m Y (fun _ => e.R.b) p := by
  have h12 := (e.spark_fast12 hs none 0).map (PCat.evalTwinFlag W.bundle _ () invFlag)
  let K : Court ℝ := ⟨s,size,horizon,horizon_pos,fun _ => e.R.b,fun _ _ => e.R.b_pos⟩
  have ready : K.Ready (engine e) (here hs W invFlag) p :=
    ⟨h12.timed,h12.abs12.toSubdivision,still hs W invFlag p hp⟩
  exact ⟨h12,indicator e,inferInstance,Model.summation _ _,ready.estimates⟩

public theorem high_impl (e : Epoch) {s : Finset ℝ} (hs : e.Zone s)
    (W : FlagOn e.R.W.arch)
    (invFlag : (e.RS s : Set _) ⊆ {f : End e.R.W.arch | W.bundle.Pres W.bundle f})
    (boundary : ℕ) (enough : Furnace.exponent + 1 < boundary)
    (J : Finset ℝ) (hJ : J ⊆ s)
    (r k : ℤ) (hk : boundary + 1 < k - r) (hsize : k - r + 2 + boundary ≤ J.card)
    {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfSize.{0,0} A] [AB5StarOfSize.{0,0} A]
    (U : FKar (EntNCat (FlagBan ℝ e.R.sat)) ⥤ A) [U.Additive]
    (F : FaceLimit (e.spark hs none 0 ⋙ PCat.evalFlag W.bundle _ () invFlag ⋙ U)) :
    IsZero (((faceCochain r J).obj F.diagram).homology k) := by
  have size : 3 ≤ s.card :=
    le_trans (by omega) (Finset.card_le_card hJ)
  obtain ⟨h12,m,law,sum,est⟩ := e.telescopes hs size W invFlag boundary enough
  exact vanish horizon_pos (fun _ _ => e.R.b_pos) h12 boundary m sum est J hJ r k hk hsize
      (FKar.map (monoLensN _) ⋙ U) F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
