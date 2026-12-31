module

public import OAI.NumberTheory.Langlands.AG.RangeAPI
public import OAI.NumberTheory.Langlands.AG.BranchAPI
public import OAI.NumberTheory.Langlands.AG.Extra
import OAI.NumberTheory.Langlands.AG.Swatch
import OAI.NumberTheory.Langlands.AG.Openness
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ChartFin

/-!
# Finite chart covers via split labels
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory
variable {k : Type} [CommRing k]
    {X Z : Space k} {f : Z ⟶ X} {α : Type}
    {A B C : CommAlgCat.{0} k}

namespace colors

open Langlands

lemma shade_congr {T : Space k} {b : T ⟶ X} {a a' : T ⟶ colors f α}
    (e : a = a') (h : a ≫ proj f α = b) (h') : shade h = shade (a := a') h' :=
  by subst a'; rfl

lemma fpqc [FpqcSheaf X] (cf : Colorable f) (α : Type) :
    FpqcSheaf (colors f α) := by
  constructor
  intro A S h a
  have hi : FpqcSurj S.ι := fun _ φ =>
    (h.base φ).mono (fun _ p => ⟨⟨_, p⟩, rfl⟩)
  obtain ⟨b, r⟩ := hi.joint.exists_desc (fun _ => a ≫ proj f α)
    (fun _ _ _ _ _ e => congrArg _ (Subtype.ext e))
  have w := r ()
  have sq := (sq_curtain f w).flip
  have := sq.mono_snd_of_mono
  have hc := hi.base sq
  let q := Equiv.ofBijective _ ⟨injective_ptMap _, hc.pt⟩
  let σ (z) := shade (a := a) rfl (q.symm z)
  have lc : IsLocallyConstant σ := by
    intro s
    refine hc.joint.isOpen _ (fun _ => ?_)
    have : ⇑q ⁻¹' (σ ⁻¹' s) = shade (a := a) rfl ⁻¹' s :=
      Set.ext (fun z => by simp [σ])
    exact this.symm ▸ lc_shade rfl _
  obtain ⟨z, hz, hσ⟩ := exists_shade cf σ lc

  have ez : S.ι ≫ z = a := by
    refine shade_ext (by rw [Category.assoc, hz]; exact w) rfl ?_
    funext x
    rw [shade_comp w hz, hσ]
    change σ (q x) = _
    simp [σ]
  refine ⟨z.app (𝟙 _), ?_, ?_⟩
  · intro B φ hφ
    erw [← ez, ← z.naturality]
    rfl
  intro y hy
  have ey : S.ι ≫ ofPoint y = a := by
    ext B t
    exact hy _ t.2
  have by' : ofPoint y ≫ proj f α = b :=
    hi.joint.hom_ext (fun _ => by rw [← Category.assoc, ey, w])
  have : ofPoint y = z := by
    apply shade_ext by' hz
    funext x
    obtain ⟨t, rfl⟩ := hc.pt x
    rw [← shade_comp w by' (by rw [ey]), ← shade_comp w hz (by rw [ez])]
    exact congrFun (shade_congr (ey.trans ez.symm) _ _) _
  rw [← this]
  exact ((colors f α).map_id y).symm

variable {Y W : Space k} {ι : Type}

/-- A label distinguishing sheets. -/
structure Pins (f : Z ⟶ X) (L : Z.Pt → ι) : Prop where
  lc : IsLocallyConstant L
  unique {A : CommAlgCat.{0} k} (z z' : Z A) (e : f.app z = f.app z') (i : ι) :
    (∀ p, L (point z p) = i) → (∀ p, L (point z' p) = i) → z = z'

def Pinned (f : Z ⟶ X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (L : Z.Pt → ι), Pins f L

lemma pinned_split (hs : BranchSplit f) : Pinned f := by
  obtain ⟨ι, hι, s, h, c, hc⟩ := hs
  choose L hL using fun z => (h z).exists
  have iff (z) (i) : L z = i ↔ z ∈ s i :=
    ⟨fun e => e ▸ hL z, fun hx => (h z).unique (hL z) hx⟩
  refine ⟨ι, hι, L, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_isOpen_fiber]
    intro i
    have : L ⁻¹' {i} = s i := Set.ext (fun z => iff z i)
    rw [this]
    exact (c i).isOpen
  · intro A z z' e i a b
    let u : (Z.onSet (s i)).space A := ⟨z, fun p => (iff _ _).mp (a p)⟩
    let v : (Z.onSet (s i)).space A := ⟨z', fun p => (iff _ _).mp (b p)⟩
    have : u = v := (Space.mono_iff_injective _).mp (hc i).mono _ e
    exact congrArg Subtype.val this

section

variable {L : Z.Pt → ι} {g : W ⟶ Y} {a : W ⟶ Z} {b : Y ⟶ X}

lemma Pins.base (h : Pins f L) (sq : IsPullback a g f b) :
    Pins g (L ∘ ptMap a) where
  lc := h.lc.comp_continuous (continuous_ptMap _)
  unique z z' e i hz hz' :=
    sq.app_ext (h.unique _ _ (by rw [sq.w_app, sq.w_app, e]) i hz hz') e

lemma Pinned.base (h : Pinned f) (sq : IsPullback a g f b) : Pinned g := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨_, ‹_›, _, h.base sq⟩

lemma Pins.pt (h : Pins f L) (x y) (e : ptMap f x = ptMap f y) (hl : L x = L y) :
    x = y := by
  obtain ⟨u, rfl, rfl⟩ := (pb.isPullback ..).exists_pt x y e
  clear e
  induction u with | point A w p =>
  obtain ⟨⟨x, y⟩, e⟩ := w
  change point x p = point y p
  rw [← point_toResidue x, ← point_toResidue y]
  have : Z.map (toResidue p) x = Z.map (toResidue p) y :=
    h.unique _ _ (by rw [f.naturality, f.naturality, e]) (L (point y p))
      (fun q => by rw [point_map, primeMap_toResidue]; exact hl)
      (fun q => by rw [point_map, primeMap_toResidue])
  rw [this]

end

/-- Finite sections over split charts cover all colors there.
Extend the coloring at a field point: color all sheets using the labels. -/
lemma exists_finite_sections (cf : Colorable f)
    (b : Y ⟶ X) (h : Pinned (pb.snd f b)) (α : Type) [Finite α] [Nonempty α] :
    ∃ (ι : Type) (_ : Finite ι) (a : ι → (Y ⟶ colors f α)), (∀ i, a i ≫ proj f α = b) ∧
      ∀ (x : (colors f α).Pt) (y : Y.Pt), ptMap (proj f α) x = ptMap b y →
        ∃ i, ptMap (a i) y = x := by
  classical
  obtain ⟨J, _, L, hL⟩ := h
  choose a ha hcolor using fun c : J → α => exists_shade cf (c ∘ L) (hL.lc.comp _)
  have extension {W : Space k} (u : W ⟶ colors f α) (v : W ⟶ Y) (e : u ≫ proj f α = v ≫ b)
      (hw : Subsingleton W.Pt) : ∃ c, v ≫ a c = u := by
    have pin := hL.base (sq_curtain f (show v ≫ b = _ from rfl))
    let M := L ∘ ptMap (curtain f (show v ≫ b = _ from rfl))
    have inj : Function.Injective M := fun {x y} => pin.pt x y (Subsingleton.elim _ _)
    let c := Function.extend M (shade e) (fun _ => Classical.ofNonempty)
    refine ⟨c, shade_ext (by rw [Category.assoc, ha]) e ?_⟩
    funext x
    rw [shade_comp rfl (ha c), hcolor]
    exact inj.extend_apply (shade e) (fun _ => Classical.ofNonempty) x
  refine ⟨_, inferInstance, a, ha, ?_⟩
  intro x y e
  obtain ⟨w, rfl, rfl⟩ := (pb.isPullback ..).exists_pt _ _ e
  clear e
  induction w with | point A z p =>
  let s := ofPoint ((pb (proj f α) b).map (toResidue p) z)
  let q := (ptSpec (residueAlg p)).symm ⊥
  have ez : ptMap s q = point z p := by
    rw [ptMap_ofPoint, point_map, primeMap_toResidue]
  obtain ⟨c, hc⟩ := extension (s ≫ pb.fst ..) (s ≫ pb.snd ..)
    (by rw [Category.assoc, Category.assoc, pb.condition]) (ptSpec _).injective.subsingleton
  exact ⟨c, by rw [← ez, ← ptMap_comp, ← ptMap_comp, ← Category.assoc, hc, ptMap_comp]⟩

end OAI.NumberTheory.Langlands.AG.colors

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory
variable {k : Type} [Field k]
    {X Z : Space k} {f : Z ⟶ X} {α : Type}
    {A B C : CommAlgCat.{0} k}

private lemma pinned_more
    {Y V : Space k} (b : Y ⟶ X) (g : V ⟶ Y)
    (h : BranchSplit (pb.snd (pb.snd f b) g)) :
    colors.Pinned (pb.snd f (g ≫ b)) := by
  have s := (pb.isPullback (pb.snd f b) g).paste_horiz (pb.isPullback f b)
  let e := (pb.isPullback f (g ≫ b)).isoIsPullback _ _ s
  apply (colors.pinned_split h).base (a := e.hom) (b := 𝟙 _)
  exact IsPullback.of_horiz_isIso ⟨by simp [e]⟩

private lemma compact_neighbor {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] (π : Y → X)
    (h : ∀ x, ∃ U, x ∈ U ∧ IsOpen U ∧ IsCompact (π ⁻¹' U)) : CompactSpace Y := by
  choose U mem ho hc using h
  obtain ⟨n, a, h⟩ := exists_fin_subcover isCompact_univ U ho (fun x _ => ⟨x, mem x⟩)
  have : Set.univ = ⋃ i, π ⁻¹' U (a i) :=
    Set.Subset.antisymm (fun y _ => Set.mem_iUnion.mpr (h (π y) trivial)) (Set.subset_univ _)
  exact ⟨this.symm ▸ isCompact_iUnion (fun i => hc (a i))⟩

variable [ChartedAPI k] [ChartedExtra k] [BranchAPI k]
open colors

private lemma nonempty_range (hf : Branch f) (hx : PerfectQP X)
    (α : Type) [Nonempty α] [Finite α] :
    CompactSpace (colors f α).Pt ∧
    ∀ z : (colors f α).Pt, ∃ (U : Space k) (a : U ⟶ colors f α),
      PQPChart (a ≫ proj f α) ∧ z ∈ Set.range (ptMap a) := by
  let π := proj f α
  have := hx.qcSepScheme
  have local_cover (x : X.Pt) :
      ∃ S, x ∈ S ∧ IsOpen S ∧ IsCompact (ptMap π ⁻¹' S) ∧
        ∀ z ∈ ptMap π ⁻¹' S, ∃ (U : Space k) (a : U ⟶ colors f α),
          PQPChart (a ≫ π) ∧ z ∈ Set.range (ptMap a) := by
    obtain ⟨A, y, oy, hy⟩ := IsScheme.exists_chart x
    change OpenImm (ofPoint y) at oy
    obtain ⟨B, g, hg, hgs, h⟩ := (hf.pb_snd (ofPoint y)).split
    let b := g ≫ ofPoint y
    have eb : Etale b := hg.comp oy.etale
    have qb := hx.etale_affine eb ⟨_, ⟨Iso.refl _⟩⟩
    obtain ⟨ι, hι, a, ha, covers⟩ := colors.exists_finite_sections
      hf.finiteMap.affine.isColorable b (pinned_more _ _ h) α

    have e : ptMap π ⁻¹' Set.range (ptMap (ofPoint y)) =
        ⋃ i, Set.range (ptMap (a i)) := by
      ext z
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨w, ew⟩
        obtain ⟨t, rfl⟩ := hgs w
        obtain ⟨i, hi⟩ := covers z t ((ptMap_comp ..).trans ew).symm
        exact ⟨i, t, hi⟩
      · rintro ⟨i, t, rfl⟩
        exact ⟨ptMap g t, by rw [← ptMap_comp (a i), ha]; exact (ptMap_comp ..).symm⟩
    refine ⟨_, by rwa [range_ptMap_ofPoint], oy.isOpen, ?_, ?_⟩
    · rw [e]
      have := qb.qcSepScheme
      exact isCompact_iUnion (fun i => isCompact_range (continuous_ptMap _))
    · rw [e]
      intro z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact ⟨_, a i, ⟨qb, (ha i).symm ▸ eb⟩, hi⟩
  constructor
  · exact compact_neighbor (ptMap π) (fun x => by
      obtain ⟨_, hx, ho, hc, -⟩ := local_cover x
      exact ⟨_, hx, ho, hc⟩)
  · intro z
    obtain ⟨_, hx, -, -, h⟩ := local_cover (ptMap π z)
    exact h z hx

public lemma rangeProof
    (sprout : ∀ {X Y : Space k} {f : X ⟶ Y},
      FpqcSheaf X → CompactSpace X.Pt → PerfectQP Y →
      OpenImm (Space.diagonal f) →
      (∀ x, ∃ (U : Space k) (g : U ⟶ X), PQPChart (g ≫ f) ∧ x ∈ Set.range (ptMap g)) →
      Charted X ∧ MiniEtale f) :
    RangeAPI k := by
  have all {X Z : Space k} {f : Z ⟶ X} (hf : Branch f) (hx : PerfectQP X)
      (α : Type) [Finite α] : Charted (colors f α) ∧ MiniEtale (proj f α) := by
    have cf := hf.finiteMap.affine.isColorable
    cases isEmpty_or_nonempty α with
    | inl he =>
      have u := colors.open_empty hf.finiteMap cf α
      exact ⟨hx.charted.openImm u, MiniEtale.of_etale u.etale⟩
    | inr hn =>
      obtain ⟨hc, cov⟩ := nonempty_range hf hx α
      have := hx.charted.fpqcSheaf
      exact sprout (colors.fpqc cf _) hc hx (colors.diagonal_open hf.finiteMap _) cov
  refine ⟨all, ?_⟩
  intro X Z f hf hx α _
  have u := palette.open_inclusion hf α
  obtain ⟨hc, he⟩ := all hf hx (Option α)
  exact ⟨hc.openImm u, (MiniEtale.of_etale u.etale).comp he⟩

end OAI.NumberTheory.Langlands.AG
