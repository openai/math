module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Spell

/-!
# Pin movement laws for rectangle recovery

A place pin increase on any active axis yields an isomorphism on
Laurent, preserving depths at other places; thus also on
meromorphic when that place is in the set. And increases restricted
to zones of the root place determine the root colour projectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject

namespace BSD.P3.Raw
open P2 Common P4 Wide

variable {C : Context} {D E F : Sheet C} {a : Spokes}
variable {v : Place ℚ} {U : Zones v} {i t : ℝ}

section
variable {X Y Z : Band (Curr C)}

private lemma pull_delta {f : X ⟶ Y} (h : f.Fits 1) (k l : ℝ) :
    ((Y.depth l).pull f.mapL).pull (X.jetι k) =
      kernelSubobject (X.jetπ k l ≫ f.app (h.refl k) (h.refl l)) := by
  rw [← pull_comp,f.jetι_mapL (h.refl k),pull_comp,Y.pull_depth,
    ← kernel_comp,f.mapJ_π (h.refl k) (h.refl l)]

private lemma delta {f : X ⟶ Y} {g : X ⟶ Z} (hf : f.Fits 1) (hg : g.Fits 1)
    (k l : ℝ)
    (detect : ∀ {T} (x : T ⟶ X.B k l),
      x ≫ f.app (hf.refl k) (hf.refl l) = 0 →
      x ≫ g.app (hg.refl k) (hg.refl l) = 0 →
      x = 0) :
    X.depth k ⊓ (Y.depth l).pull f.mapL ⊓ (Z.depth l).pull g.mapL ≤ X.depth l := by
  rw [inf_assoc,Band.depth,← push_pull,push_le_iff_le_pull,X.pull_depth,pull_inf,
    pull_delta hf,pull_delta hg]
  rw [le_kernel_iff]
  apply detect
  · rw [Category.assoc,← le_kernel_iff]
    exact inf_le_left
  · rw [Category.assoc,← le_kernel_iff]
    exact inf_le_right

end

namespace Beam
variable (p : Beam D E i U t) (hi : i ∈ a.face)
    (ha : Valid C a) (M : FAb)

include p in
lemma pass (ha : Valid C a) : Pass D E a a :=
  ⟨p.le,le_rfl,ha,ha⟩

include p hi

lemma inflate : Inflate D E a where
  le := p.le
  pin j := by
    obtain rfl|n := eq_or_ne j i
    · rw [p.center,add_sub_cancel_left]
      intro z
      rw [P2.Pole.smul_apply,P2.Pole.sector_off]
      · simp
      · simp
    · rw [p.off j n,sub_self]
      intro z; rfl
  off j hj := (p.off j fun e => hj (e.symm ▸ hi)).symm

include ha

lemma strictIso {w} (ne : w ≠ v) :
    ((D.shift E a a M).localMap w).StrictIso where
  fits := (p.pass ha).strict rfl M w
  app k l := by
    obtain ⟨b,h⟩ := (Cabin.eventually_covers D ha).exists
    have h' := p.covers h (h.fits hi)
    rw [← isIso_comp_left_iff (h.tape M w k l).hom,
      h.tape_shift h' M w p.le le_rfl (b.reads_same M p.le rfl w le_rfl le_rfl),
      isIso_comp_right_iff]
    have away : Cabin.Away (Cabin.part v U t).val w := by
      intro x hw
      simp only [Cabin.part,P2.Pole.smul_apply]
      rw [P2.Pole.sector_off]
      · simp
      · simp [hw,ne]
    exact h.fits.notch_iso M (h.fits.neutral_away M hi away (l-k))
      _ (p.top (h.fits hi) a _)

lemma depth_other {w} (ne : w ≠ v) (k) :
    (((E.wide a M).band w).depth k).pull ((D.shift E a a M).localMap w).mapL =
      ((D.wide a M).band w).depth k := by
  have s := p.strictIso hi ha M ne
  apply le_antisymm
  · obtain ⟨r,hr,e,_⟩ := s.exists_inv
    simpa only [← pull_comp, ← Band.Hom.mapL_comp,e,Band.Hom.mapL_id,pull_id]
      using (pull_mono ((D.shift E a a M).localMap w).mapL
        (r.mapL_depth (hr.refl k)))
  · exact Band.Hom.mapL_depth _ (s.fits.refl k)

lemma depth_upper (x : ℝ) :
    ∃ l k,
      (((E.wide a M).band v).depth x).pull ((D.shift E a a M).localMap v).mapL ≤
        ((D.wide a M).band v).depth l ∧
      (((E.wide a M).band v).depth k).pull ((D.shift E a a M).localMap v).mapL ≤
        ((D.wide a M).band v).depth x := by
  have := (p.inflate hi).isIso ha M
  obtain ⟨l,h⟩ := ((inv (D.shift E a a M)).localMap v).low x
  obtain ⟨k,h'⟩ := ((inv (D.shift E a a M)).localMap v).high x
  refine ⟨l,k,?_⟩
  simpa [← pull_comp,← Band.Hom.mapL_comp,← Wide.Hom.localMap_comp] using
    And.intro
      (pull_mono ((D.shift E a a M).localMap v).mapL (Band.Hom.mapL_depth _ h))
      (pull_mono ((D.shift E a a M).localMap v).mapL (Band.Hom.mapL_depth _ h'))

lemma iso_panel (c : Panel) (h : ∀ d, ¬c.Wants v d) :
    IsIso (c.map _ (c.ready ((p.pass ha).strict rfl M))) := by
  have := (p.inflate hi).isIso ha M
  have r : c.Ready (inv (D.shift E a a M)) := by
    intro w d g
    have s := p.strictIso hi ha M (fun e => h d (e ▸ g))
    have := s.isIso
    have e : (inv (D.shift E a a M)).localMap w = inv ((D.shift E a a M).localMap w) := by
      symm
      apply IsIso.inv_eq_of_hom_inv_id
      simp [← Wide.Hom.localMap_comp]
    rw [e]
    exact s.inv_fits.refl d
  refine ⟨c.map _ r, ?_, ?_⟩
  · rw [Panel.map_map,Panel.congr_map (IsIso.hom_inv_id _),Panel.map_id]
  · rw [Panel.map_map,Panel.congr_map (IsIso.inv_hom_id _),Panel.map_id]

end Beam

namespace Beam

lemma rootLift (p : Beam D E a.root (⊤ : Zones v) t) :
    RootLift D E a (Finsupp.single v t) where
  nonneg := by simpa using p.nn
  root := by rw [p.center,P2.Pole.sector_top,P2.Pole.uniform_single]
  off j n := (p.off j n).symm

lemma depth_here (p : Beam D E a.root (⊤ : Zones v) t)
    (ha : Valid C a) (M : FAb) (k) :
    (((E.wide a M).band v).depth (k+t)).pull ((D.shift E a a M).localMap v).mapL =
      ((D.wide a M).band v).depth k := by
  let b : Wheel C (.laur v) := ⟨a, ha.ok v⟩
  have e := RootLift.depth_move (a := b) p.rootLift M k
  rw [move_app,Finsupp.single_eq_same] at e
  exact e

lemma dark (p : Beam D E a.root U t)
    (ha : Valid C a) (M : FAb) (k) :
    ((D.wide a M).band v).depth k ≤
      (((E.wide a M).band v).depth (k+t)).pull
        ((D.eye a M v U).mapL ≫ ((D.shift E a a M).localMap v).mapL) := by
  have s := (p.pass ha).strict rfl M v
  have e := D.eye_fits a M v U
  rw [← Band.Hom.mapL_comp]
  apply Band.Hom.mapL_depth
  rw [← Band.Hom.app_eq_zero _ ((e.refl k).comp (s.refl k))
    ((e.refl (k+t)).comp (s.refl _)), ← Band.Hom.app_app]
  exact (D.detects_shade ..).dark ha p (by linarith)

private lemma look_zero (p : Beam D E a.root U t)
    {b : Cabin C} (h : b.Covers D a) {M : FAb} {k l : ℝ}
    {V : Zones v} (sep : Disjoint V U)
    {Z} {x : Z ⟶ ((D.wide a M).band v).B k l}
    (hx : x ≫ Sheet.shine p.le h.valid M v k l = 0) :
    x ≫ h.look M v V k l = 0 := by
  have := p.iso_zoom_root h M k l sep
  rw [← cancel_mono (b.res M (b.zoom_spread p.le a v V k l)),
    Category.assoc, ← h.shine_look (p.covers h h.fits.hub) M v V k l p.le,
    ← Category.assoc,hx,zero_comp,zero_comp]

lemma joint (p : Beam D E a.root U t) (q : Beam D F a.root Uᶜ t)
    (ha : Valid C a) (M : FAb) (k l) :
    ((D.wide a M).band v).depth k ⊓
      (((E.wide a M).band v).depth l).pull ((D.shift E a a M).localMap v).mapL ⊓
      (((F.wide a M).band v).depth l).pull ((D.shift F a a M).localMap v).mapL ≤
    ((D.wide a M).band v).depth l := by
  obtain ⟨b,h⟩ := (Cabin.eventually_covers D ha).exists
  apply delta ((p.pass ha).strict rfl M v) ((q.pass ha).strict rfl M v)
  intro T x hx hx'
  apply h.look_ext M v U
  · rw [zero_comp]; exact q.look_zero h disjoint_compl_right hx'
  · rw [zero_comp]; exact p.look_zero h disjoint_compl_left hx

end Beam


section
private lemma zip_good {F : Glass} {n : Node} {a : Wheel C n}
    (z : Zipper F a) (s : Set F.Color) (x : Paint) (hx : Good (z.piece s).val x) :
    F.quotient (x z.i * (x a.val.root)⁻¹) ∈ s := by
  have hh := hx z.i z.leaf
  rw [Zipper.piece_wind,Zipper.wind] at hh
  exact of_not_not (fun h => hh (ite_eq_right h))

/-- A leaf colour partition splits Laurent. -/
lemma cut_laur (a : Wheel C (.laur v)) {i : ℝ} (hi : a.val.Leaf i)
    {p : G → Prop} (hc : IsLocallyConstant p) (D : Sheet C) (M : FAb) :
    ∃ (b c : Wheel C (.laur v)) (l : a.val ≤ b.val) (r : a.val ≤ c.val),
      (b.val.face = a.val.face ∧ c.val.face = a.val.face) ∧
      (∀ x, Good b.val x → p (x i * (x a.val.root)⁻¹)) ∧
      (∀ x, Good c.val x → ¬ p (x i * (x a.val.root)⁻¹)) ∧
      IsIso (prod.lift ((move (le_refl D) le_rfl l).app M)
        ((move (le_refl D) le_rfl r).app M)) := by
  let : TopologicalSpace Prop := ⊥
  have : DiscreteTopology Prop := ⟨rfl⟩
  obtain ⟨F,q,hq⟩ := (OpenNormalSubgroup.eventually_factor hc.continuous).exists
  let z : Zipper F a := ⟨suitable_laur v F,i,hi,{x | q x}⟩
  refine ⟨z.left,z.right,z.le_left,z.le_right,⟨rfl,rfl⟩,?_,?_,z.split D M⟩
  · intro x hx; rw [hq]
    exact zip_good z z.swatch x hx
  · intro x hx; rw [hq]
    exact zip_good z z.swatchᶜ x hx

end

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
