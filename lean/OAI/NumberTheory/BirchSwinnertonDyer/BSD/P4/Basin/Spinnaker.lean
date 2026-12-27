module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Idyll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Colonnade


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory Limits Category
open Landing Soundings Rec Local
open P2 P3.Paired Sound Shore Depth Log Keel BSD.Bound

variable {B : Basin} (g : B.Gravel) (Y : Primary) (p : Nat.Primes)
    (d : ℤ → ℝ)

set_option maxHeartbeats 60000

local notation "X" => B.pair Y
local notation "μ" => g.lane Y p
local notation "τ" => g.raft Y p d
local notation "M" => Song.motif (B.song Y)
variable (B) in
abbrev reservoir := (ridge (B.refrain Y)).image (keel B.R p).rev
variable (B) in
abbrev spillway := ((M).reactor.raiseStrong (M).potent).image (keel B.R p).rev

local notation "R" => B.reservoir Y p
local notation "N" => B.spillway Y p
local notation "T" => Pair.totals (basin (B.pair Y) p p) (trench (B.pair Y) p p)
open Subobject

variable (B) in
abbrev trenchComplex := (stable_trench X p p).isSub.complex

namespace Gravel

abbrev patch (r : ℝ) (i : ℤ) := ((τ).slot.term i).U r 0

lemma deep_patch (r : ℝ) (i : ℤ) : g.patch Y p d r i ≤ T i := by
  rw [(τ).trench_total]
  exact le_iSup₂_of_le 0 r le_rfl

abbrev setTrench (r : ℝ) (i : ℤ) :
    (g.patch Y p d r i : B.R.sat.RAb) ⟶ (B.trenchComplex Y p).X i :=
  ofLE _ _ (g.deep_patch Y p d r i)

private abbrev Idx := (ℤ → ℝ)ᵒᵈ × ℝ

private def family (i : ℤ) (j : Idx) := g.patch Y p (OrderDual.ofDual j.1) j.2 i

private lemma mono_family (i : ℤ) : Monotone (g.family Y p i) := by
  rintro ⟨d,r⟩ ⟨e,t⟩ ⟨a,b⟩
  exact (((g.raft Y p d).slot.term i).mono b 0).trans (Tremolo.u_anti (g.raft Y p d) (g.raft Y p e) rfl a ..)

private lemma sup_family (i : ℤ) : ⨆ j, g.family Y p i j = T i := by
  refine le_antisymm (iSup_le fun _ => g.deep_patch ..) ?_
  rw [(g.raft Y p 0).trench_total]
  refine iSup_le fun t => iSup_le fun r => ?_
  let d : ℤ → ℝ := fun _ => Splice.depth p 0 t
  have h i : (g.raft Y p 0).slot.U r t i ≤ (g.raft Y p d).slot.U r 0 i := by
    change ((μ i).slot 0).U r t ≤ ((μ i).slot (d i)).U r 0
    rw [(μ i).slot_base, (μ i).slot_U]
  exact le_iSup_of_le ((d,r) : Idx) ((std _ _).subobj_mono (h _) (h _))

-- For Idx (a product) we are using the order category.
attribute [local instance high] Preorder.smallCategory
private def col (i : ℤ) :
    IsColimit (directedCocone (g.mono_family Y p i) (T i) (fun _ => g.deep_patch ..)) := by
  let aux (U) (h : ⨆ j, g.family Y p i j = U) (le : ∀ j, g.family Y p i j ≤ U) :
      IsColimit (directedCocone (g.mono_family Y p i) U le) := by
    subst U
    exact directedIsColimit (g.mono_family Y p i)
  exact aux _ (g.sup_family Y p i) _

lemma trench_ext {i : ℤ} {A : B.R.sat.RAb} {f k : (B.trenchComplex Y p).X i ⟶ A}
    (h : ∀ d r, g.setTrench Y p d r i ≫ f = g.setTrench Y p d r i ≫ k) : f = k :=
  (g.col Y p i).hom_ext (fun _ => h _ _)

variable (B) in
lemma survey_ext {i : ℤ} {A : B.R.sat.RAb} {f k : A ⟶ (R).hall i}
    (h : ∀ s ≥ r₀.a, f ≫ (R).survey s i = k ≫ (R).survey s i) : f = k :=
  (R).survey_ext fun s => by
    rw [← (R).survey_slide (le_max_left s r₀.a), ← assoc, ← assoc, h _ (le_max_right ..)]

private def drip (r : ℝ) (i : ℤ) :
    (g.patch Y p d r i : B.R.sat.RAb) ⟶ (R).hall i :=
  ((g.chant Y p d (max r r₀.a) (le_max_right ..)).tune i).app r ≫ (R).enter _ _

private lemma drip_survey (r s : ℝ) (hs : r₀.a ≤ s) (i : ℤ) :
    g.drip Y p d r i ≫ (R).survey s i = ((g.chant Y p d s hs).tune i).app r := by
  rw [drip, assoc, Stack.enter_survey, ← Stack.map_slide]
  exact Tremolo.slide (g.chant Y p d (max r r₀.a) (le_max_right ..)) (g.chant Y p d s hs) (.inr ⟨le_max_left .., le_max_right ..⟩) i

set_option maxHeartbeats 200000 in
private lemma drip_compat (r : ℝ) (e) (t) (l : e ≤ d) (h : r ≤ t) (i : ℤ) :
    ofLE _ _ (g.mono_family Y p i (a := (d,r)) (b := (e,t)) ⟨l,h⟩) ≫
      g.drip Y p e t i = g.drip Y p d r i := by
  apply survey_ext B Y p
  intro s hs
  have a := Tremolo.anti (g.chant Y p d s hs) (g.chant Y p e s hs) rfl l r i
  rw [← ((g.chant Y p e s hs).tune i).natural h, ← assoc, ofLE_comp_ofLE] at a
  erw [assoc, drip_survey _ _ _ _ _ _ hs, drip_survey _ _ _ _ _ _ hs]
  exact a

private def cloud (i : ℤ) : Cocone (directedSystem (g.mono_family Y p i)) where
  pt := (R).hall i
  ι := {
    app := fun j => g.drip Y p j.1 j.2 i
    naturality := fun _ _ f => (g.drip_compat Y p _ _ _ _ f.le.1 f.le.2 _).trans (comp_id _).symm }

private def pour (i : ℤ) : (B.trenchComplex Y p).X i ⟶ (N).arcade.X i :=
  (g.col Y p i).desc (g.cloud Y p i)

private lemma pours (r s : ℝ) (hs : r₀.a ≤ s) (i : ℤ) :
    g.setTrench Y p d r i ≫ g.pour Y p i ≫ (R).survey s i =
      ((g.chant Y p d s hs).tune i).app r := by
  have f : g.setTrench Y p d r i ≫ g.pour Y p i = g.drip Y p d r i :=
    (g.col Y p i).fac (g.cloud Y p i) (d,r)
  rw [← assoc, f]
  exact g.drip_survey ..

private lemma chain (i : ℤ) :
    g.pour Y p i ≫ (N).arcade.d i (i+1) = (B.trenchComplex Y p).d i (i+1) ≫ g.pour Y p (i+1) := by
  refine trench_ext g Y p fun d r => ?_
  obtain ⟨t,h⟩ := shift_out («X» := X) M r
  obtain ⟨e,m⟩ := Tremolo.chain (g.raft Y p d) M h
  obtain ⟨post,c⟩ := m i
  have sq : g.setTrench Y p d r i ≫ (B.trenchComplex Y p).d i (i+1) =
      post.restrict ≫ g.setTrench Y p e t (i+1) := by
    rw [← cancel_mono (T (i+1)).arrow, assoc, assoc]
    erw [((stable_trench X p p).isSub i (i+1)).restrict_arrow, ofLE_arrow, MapsTo.restrict_arrow, ← assoc, ofLE_arrow]
  apply survey_ext B Y p
  intro s hs
  rw [← assoc _ _ (g.pour Y p (i+1)), sq]
  simp only [assoc]
  rw [Reactor.arcade_d, Reactor.dh_survey, ← assoc _ _ ((N).d s i),
    ← assoc _ _ ((N).d s i)]
  rw [pours _ _ _ _ _ _ hs, pours _ _ _ _ _ _ hs]
  exact c s _ _

/-- ∂, all depths and cutoffs to full residue. -/
@[no_expose] def deluge : B.trenchComplex Y p ⟶ (N).arcade where
  f := g.pour Y p
  comm' := by rintro i _ rfl; exact g.chain Y p i

@[reassoc]
lemma set_deluge_survey (r s : ℝ) (hs : r₀.a ≤ s) (i : ℤ) :
    g.setTrench Y p d r i ≫ (g.deluge Y p).f i ≫ (R).survey s i =
      ((g.chant Y p d s hs).tune i).app r :=
  g.pours ..

lemma chant_enter {r s : ℝ} (hs : r₀.a ≤ s) (hr : r ≤ s) (i : ℤ) :
    ((g.chant Y p d s hs).tune i).app r ≫ (R).enter s i =
      g.setTrench Y p d r i ≫ (g.deluge Y p).f i := by
  refine survey_ext B Y p (fun t ht => ?_)
  rw [assoc, Stack.enter_survey, ← Stack.map_slide, assoc,
    set_deluge_survey _ _ _ _ _ _ ht]
  exact Tremolo.slide _ _ (.inr ⟨hr,hs⟩) _

end Gravel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
