import OAI.Geometry.Skein.BallGerm.LabeledBalls
import OAI.Geometry.Skein.PhasedTangle.Families

/-!
Labeled chart germs vary in families of ball diagrams. Concatenation of compatible families gives
transitivity of the isotopy relation.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {D : BoundaryCondition h W}

variable {i : LabeledGerm K W} {w : Frame W.toOpenManifold}

lemma LabeledGerm.center_repr {c : AmbientSpace → W.X} (h : ChartGerm.mk c = i.chartGerm) :
    i.center = c 0 := congrArg ChartGerm.center h.symm

lemma LabeledGerm.Fits.repr (hi : i.Fits w) {c : AmbientSpace → W.X}
    (h : ChartGerm.mk c = i.chartGerm) :
    Manifold.Orientation.PreservesOrientationAt standard W.orientation c 0 ∧
      pullFrame (TangleCategory.Euclidean 4) c w =ᶠ[𝓝 0] i.label.boundaryLink.cone.frame := by
  obtain ⟨d, hd, hp, eq⟩ := hi
  have e := ChartGerm.mk_eq.mp (h.trans hd.symm)
  exact ⟨hp.germ e.symm, (pullFrame_congr w e).trans eq⟩

lemma LabeledGerm.Fits.zero (hi : i.Fits w) : w i.center = 0 := by
  obtain ⟨c, hc, hp, eq⟩ := hi
  rw [LabeledGerm.center_repr hc]
  have hh : LocalDiffeoAt (TangleCategory.Euclidean 4) W.toOpenManifold c 0 := hp.regular
  by_contra hw
  apply i.label.boundaryLink.zero_not_mem_cone
  apply i.label.boundaryLink.cone.frame_ne.mp
  rw [← eq.eq_of_nhds]
  exact (hh.supp_iff (b := w)).mpr hw

lemma LabeledGerm.Fits.near (hi : i.Fits w) {p : W.X → Prop}
    (h : ∀ᶠ x in 𝓝 i.center, p x) {c : AmbientSpace → W.X} (hc : ChartGerm.mk c = i.chartGerm) :
    ∀ᶠ x in 𝓝 (0 : AmbientSpace), p (c x) :=
  LocalDiffeoAt.continuous (hi.repr hc).1.regular (LabeledGerm.center_repr hc ▸ h)

lemma LabeledGerm.Fits.map_congr (hi : i.Fits w) {f g : W.X → V.X} (e : f =ᶠ[𝓝 i.center] g) :
    LabeledGerm.map V f i = LabeledGerm.map V g i := by
  obtain ⟨c, hc⟩ := ChartGerm.surj i.chartGerm
  refine LabeledGerm.ext ?_ rfl
  change i.chartGerm.map _ = i.chartGerm.map _
  rw [← hc]
  exact ChartGerm.mk_eq.mpr (hi.near e hc)

lemma LabeledGerm.Fits.congr (hi : i.Fits w) {w' : Frame W.toOpenManifold}
    (e : w' =ᶠ[𝓝 i.center] w) :
    i.Fits w' := by
  obtain ⟨c, hc⟩ := ChartGerm.surj i.chartGerm
  obtain ⟨hp, hb⟩ := hi.repr hc
  refine ⟨c, hc, hp, EventuallyEq.trans ?_ hb⟩
  exact (hi.near e hc).mono fun _ h => pullFrame_mono h

lemma LabeledGerm.Fits.map (hi : i.Fits w) {f : W.X → V.X}
    (hf : Manifold.Orientation.PreservesOrientationAt W.orientation V.orientation f i.center)
      {v : Frame V.toOpenManifold}
    (he : pullFrame W.toOpenManifold f v =ᶠ[𝓝 i.center] w) :
    (LabeledGerm.map V f i).Fits v := by
  obtain ⟨c, hc, hp, hb⟩ := hi.congr he
  have pf := LabeledGerm.center_repr hc ▸ hf
  refine ⟨f ∘ c, ?_, hp.comp pf, ?_⟩
  · change _ = i.chartGerm.map _
    rw [← hc]; rfl
  exact ((LocalDiffeoAt.smoothAt hp.regular).pullFrame_near (LocalDiffeoAt.smoothAt pf.regular)
      v).symm.trans hb

abbrev DistinctCenters (l : List (LabeledGerm K W)) := (l.map LabeledGerm.center).Nodup

variable {l₁ l₂ : List (LabeledGerm K W)}

lemma mem_centers {x : W.X} : x ∈ centers l₁ ↔ x ∈ l₁.map LabeledGerm.center :=
  ⟨by rintro ⟨i,hi,rfl⟩; exact List.mem_map.mpr ⟨_,hi,rfl⟩,
    fun h => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h; exact ⟨_,hi,rfl⟩⟩

lemma centers_nil : centers ([] : List (LabeledGerm K W)) = ∅ := by ext; simp [mem_centers]

lemma centers_append : centers (l₁ ++ l₂) = centers l₁ ∪ centers l₂ := by ext; simp [mem_centers]

lemma centers_cons : centers (i :: l₁) = insert i.center (centers l₁) := by ext; simp [mem_centers]

lemma mapped_centers (f : W.X → V.X) :
    (l₁.map (LabeledGerm.map V f)).map LabeledGerm.center = (l₁.map LabeledGerm.center).map f := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left (fun i _ => LabeledGerm.center_map ..)

lemma centers_map (f : W.X → V.X) :
    centers (l₁.map (LabeledGerm.map V f)) = f '' centers l₁ := by
  ext; rw [mem_centers, mapped_centers, List.mem_map]
  exact exists_congr (fun _ => and_congr mem_centers.symm Iff.rfl)

lemma finite_centers : (centers l₁).Finite :=
  (l₁.map LabeledGerm.center).finite_toSet.subset (fun _ => mem_centers.mp)

lemma apart_append :
    DistinctCenters (l₁ ++ l₂) ↔ DistinctCenters l₁ ∧ DistinctCenters l₂ ∧ Disjoint (centers l₁)
      (centers l₂) := by
  unfold DistinctCenters
  rw [List.map_append, List.nodup_append, disjoint_left]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · exact fun h _ hx hy => h _ (mem_centers.mp hx) _ (mem_centers.mp hy) rfl
  · rintro h a ha b hb rfl; exact h (mem_centers.mpr ha) (mem_centers.mpr hb)

lemma DistinctCenters.map (hl : DistinctCenters l₁) {f : W.X → V.X} (hf : Injective f) :
    DistinctCenters (l₁.map (LabeledGerm.map V f)) := by
  unfold DistinctCenters
  rw [mapped_centers]; exact List.Nodup.map hf hl

variable {a : GermDiagram K W} {L : W.X → LocalPhases}

lemma Admissible.no_center (ha : Admissible h L a) {x : W.X} (hx : x ∈ TangleCategory.support a.w) :
    x ∉ a.centers := by
  rintro ⟨i, hi, rfl⟩; exact hx (ha.fits i hi).zero

lemma Admissible.regularOffCenters (ha : Admissible h L a) : Neat (n := 2) W.toOpenManifold a.w :=
  neat_iff.mpr fun x hx => (ha.phaseCompatible x (ha.no_center hx)).regularFrame

lemma Admissible.lc (ha : Admissible h L a) : IsLocallyClosed (TangleCategory.support a.w) := by
  refine ⟨a.centersᶜ, closure (TangleCategory.support a.w), finite_centers.isClosed.isOpen_compl, isClosed_closure,
      ?_⟩
  exact subset_antisymm (fun x hx => ⟨ha.no_center hx, subset_closure hx⟩)
    (fun x hx => by_contradiction fun he => mem_closure_iff_frequently.mp hx.2 ((ha.phaseCompatible x hx.1).regularFrame.off he))

variable {j : ChartFamily K P W} {w₁ w₂ : P.X → Frame W.toOpenManifold}

def ChartFamily.reparam (j : ChartFamily K P W) (Q : OpenManifold l) (r : Q.X → P.X) :
    ChartFamily K Q W :=
  ⟨j.c ∘ r, j.label⟩

lemma ConeFamily.reparam (hj : ConeFamily s j w₁) {r : Q.X → P.X}
    (hr : SmoothChangeOn Q P t s r) :
    ConeFamily t (j.reparam Q r) (w₁ ∘ r) where
  smooth p hp :=
    let h := hr.crossing (TangleCategory.Euclidean 4)
    (hj.smooth _ (hr.maps hp)).comp (A := Q.prod (TangleCategory.Euclidean 4)) (B := P.prod (TangleCategory.Euclidean 4)) (s := Prod.fst ⁻¹' t)
      (x := (p, (0 : AmbientSpace))) (f := prodMapLeft r) (h.smooth (_, 0) hp) hp (h.near _)
  cone _ hp :=
    let h := hr.crossing (TangleCategory.Euclidean 4)
    ((h.cts (_, 0) hp).tendsto_nhdsWithin h.maps).eventually (hj.cone _ (hr.maps hp))

lemma ConeFamily.center_cts (hj : ConeFamily s j w₁) :
    ContinuousOn (fun p => j.center p) s :=
  fun p hp =>
    ((hj.smooth p hp).continuous hp).comp (f := fun p => (p, 0))
      (continuousWithinAt_id.prodMk continuousWithinAt_const)
      (fun _ => id)

lemma ConeFamily.near (hj : ConeFamily s j w₁) {p} (hp : p ∈ s) :
    Tendsto (fun z : P.X × AmbientSpace => (z.1, j.c z.1 z.2)) (𝓝[Prod.fst ⁻¹' s] (p, 0))
      (𝓝[Prod.fst ⁻¹' s] (p, j.center p)) :=
  (continuousWithinAt_fst.prodMk ((hj.smooth p hp).continuous hp)).tendsto_nhdsWithin (fun _ => id)

lemma ConeFamily.congr (hj : ConeFamily s j w₁)
    (he : ∀ p ∈ s, ∀ᶠ z : P.X × W.X in 𝓝[Prod.fst ⁻¹' s] (p, j.center p),
      w₂ z.1 z.2 = w₁ z.1 z.2) :
    ConeFamily s j w₂ where
  smooth := hj.smooth
  cone p hp := by
    filter_upwards [(hj.near hp).eventually (he p hp), hj.cone p hp] with z hz hc
    exact (pullFrame_mono hz).trans hc

variable {A : P.X → GermDiagram K W} {st : List (ChartFamily K P W)}

lemma ChartsRepresent.labeledGerm (ha : ChartsRepresent s A st) {p} (hp : p ∈ s) (hj : j ∈ st) :
    j.labeledGerm p ∈ (A p).labeledGerms := ha.labeledGerms p hp ▸ List.mem_map.mpr ⟨_, hj, rfl⟩

lemma ChartsRepresent.dot (ha : ChartsRepresent s A st) {p} (hp : p ∈ s) (hj : j ∈ st) :
    j.center p ∈ (A p).centers := ⟨_, ha.labeledGerm hp hj, rfl⟩

lemma ChartsRepresent.mem_dot (ha : ChartsRepresent s A st) {p} (hp : p ∈ s) {x} :
    x ∈ (A p).centers ↔ ∃ j ∈ st, x = j.center p := by
  rw [GermDiagram.centers, ha.labeledGerms p hp]
  constructor
  · rintro ⟨i, hi, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact ⟨_, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, List.mem_map.mpr ⟨_, hj, rfl⟩, rfl⟩

lemma ChartsRepresent.reparam (ha : ChartsRepresent s A st) {r : Q.X → P.X}
    (hr : SmoothChangeOn Q P t s r) :
    ChartsRepresent t (A ∘ r) (st.map (fun j => j.reparam Q r)) where
  labeledGerms p hp := by rw [List.map_map]; exact ha.labeledGerms _ (hr.maps hp)
  coneFamily j hj := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact (ha.coneFamily i hi).reparam hr

variable {L₁ L₂ : P.X → W.X → LocalPhases}

lemma DiagramFamily.reparam (ha : DiagramFamily h P s L₁ A) {r : Q.X → P.X}
    (hr : SmoothChangeOn Q P t s r) :
    DiagramFamily h Q t (L₁ ∘ r) (A ∘ r) where
  admissible _ hp := ha.admissible _ (hr.maps hp)
  phaseCompatible p hp x hx :=
    (ha.phaseCompatible _ (hr.maps hp) x hx).reparam (w := (p, x)) (i := r) (area hp)
      (hr.smooth p hp) (hr.near _) ((hr.crossing W.toOpenManifold).near _)
  chartsRepresent := let ⟨_, h⟩ := ha.chartsRepresent; ⟨_, h.reparam hr⟩

lemma DiagramFamily.mono (ha : DiagramFamily h P s L₁ A) {s' : Set P.X} (hi : s' ⊆ s) :
    DiagramFamily h P s' L₁ A :=
  ha.reparam (r := id) ⟨hi, fun _ _ => smoothAt_id.smoothGermWithin⟩

lemma DiagramFamily.compact (ha : DiagramFamily h P s L₁ A) (hc : IsCompact s) :
    IsCompact {z : P.X × W.X | z.1 ∈ s ∧ z.2 ∈ (A z.1).centers} := by
  obtain ⟨st, g⟩ := ha.chartsRepresent
  let G := fun j : ChartFamily K P W => (fun p => (p, j.center p)) '' s
  have e : {z : P.X × W.X | z.1 ∈ s ∧ z.2 ∈ (A z.1).centers} = ⋃ j ∈ st, G j := by
    ext ⟨p, x⟩
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨hp, hx⟩; obtain ⟨j, hj, rfl⟩ := (g.mem_dot (p := p) (x := x) hp).mp hx
      exact ⟨_, hj, _, hp, rfl⟩
    · rintro ⟨_, hj, q, hq, e⟩; cases e; exact ⟨hq, g.dot hq hj⟩
  rw [e]
  exact st.finite_toSet.isCompact_biUnion (fun j hj =>
    hc.image_of_continuousOn (continuousOn_id.prodMk (g.coneFamily j hj).center_cts))

lemma DiagramFamily.small (ha : DiagramFamily h P s L₁ A) (hc : IsCompact s) :
    ∀ᶠ x in cocompact W.X, ∀ p ∈ s, x ∉ (A p).centers :=
  mem_of_superset ((ha.compact hc).image continuous_snd).compl_mem_cocompact
    (fun x hx p hp h => hx ⟨(p, x), ⟨hp, h⟩, rfl⟩)

lemma DiagramFamily.miss (ha : DiagramFamily h P s L₁ A) {p} (hp : p ∈ s) {x}
    (hx : x ∉ (A p).centers) :
    ∀ᶠ z : P.X × W.X in 𝓝[Prod.fst ⁻¹' s] (p, x), z.2 ∉ (A z.1).centers := by
  obtain ⟨st, g⟩ := ha.chartsRepresent
  have ht : ∀ᶠ z : P.X × W.X in 𝓝[Prod.fst ⁻¹' s] (p, x), ∀ j ∈ st, z.2 ≠ j.center z.1 :=
    (eventually_all_finite st.finite_toSet).mpr (fun j hj => by
      have t : ContinuousWithinAt (fun z => j.center z.1) (Prod.fst ⁻¹' s) (p, x) :=
        ((g.coneFamily j hj).center_cts _ hp).comp (x := (p, x)) (f := Prod.fst) continuousWithinAt_fst (fun _ => id)
      exact (continuousWithinAt_snd.prodMk t)
        (isClosed_diagonal.isOpen_compl.mem_nhds (show x ≠ j.center p from
          fun e => hx ((g.mem_dot hp).mpr ⟨j, hj, e⟩))))
  filter_upwards [self_mem_nhdsWithin, ht] with z hz ez h
  obtain ⟨j, hj, e⟩ := (g.mem_dot hz).mp h
  exact ez j hj e

lemma Admissible.const (ha : Admissible h L a) :
    DiagramFamily h P s (fun _ => L) (fun _ => a) := by
  let c (i : LabeledGerm K W) := (ChartGerm.surj i.chartGerm).choose
  let b (i : LabeledGerm K W) : ChartFamily K P W := ⟨fun _ => c i, i.label⟩
  exact
    { admissible := fun _ _ => ha
      phaseCompatible := fun p hp x hx => (ha.phaseCompatible x hx).toFamily (z := (p, x)) (W := univ) (area hp) (Eventually.of_forall fun _ => trivial)
      chartsRepresent := by
        refine ⟨a.labeledGerms.map b, ?_, ?_⟩
        · intro p _
          rw [List.map_map, show ChartFamily.labeledGerm p ∘ b = id from funext fun i =>
            LabeledGerm.ext (ChartGerm.surj i.chartGerm).choose_spec rfl, List.map_id]
        · intro j hj
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
          obtain ⟨hp, hb⟩ := (ha.fits i hi).repr (ChartGerm.surj i.chartGerm).choose_spec
          constructor
          · intro p _
            exact ((LocalDiffeoAt.smoothAt hp.regular).comp
              (x := (p, (0 : AmbientSpace))) (f := Prod.snd) (A := P.prod (TangleCategory.Euclidean 4)) smoothAt_snd).smoothGermWithin
          · intro p _
            exact (show Tendsto (@Prod.snd P.X AmbientSpace) (𝓝[Prod.fst ⁻¹' s] (p, 0)) (𝓝 0) from continuousWithinAt_snd).eventually hb }

lemma ChartsRepresent.congr (ha : ChartsRepresent s A st) {B : P.X → GermDiagram K W}
    (e : EqOn A B s) :
    ChartsRepresent s B st where
  labeledGerms p hp := by rw [← e hp, ha.labeledGerms p hp]
  coneFamily j hj := (ha.coneFamily j hj).congr fun p _ =>
    mem_of_superset self_mem_nhdsWithin (fun z hz => congrArg (fun a : GermDiagram K W => a.w z.2) (e hz).symm)

lemma DiagramFamily.congr (ha : DiagramFamily h P s L₁ A) {B : P.X → GermDiagram K W}
    (e : EqOn A B s) (f : EqOn L₁ L₂ s) :
    DiagramFamily h P s L₂ B where
  admissible p hp := by rw [← e hp, ← f hp]; exact ha.admissible p hp
  phaseCompatible p hp x hx := (ha.phaseCompatible p hp x ((e hp).symm ▸ hx)).congr (area hp)
    (mem_of_superset self_mem_nhdsWithin (fun _ hz => congrFun (f hz) _))
    (mem_of_superset self_mem_nhdsWithin (fun z hz => congrArg (fun a : GermDiagram K W => a.field z.2) (e hz)))
  chartsRepresent := let ⟨_, h⟩ := ha.chartsRepresent; ⟨_, h.congr e⟩

def ChartFamily.map (V : Manifold.Collars.OrientedManifold 4) (f : P.X → W.X → V.X)
    (j : ChartFamily K P W) :
    ChartFamily K P V :=
  ⟨fun p => f p ∘ j.c p, j.label⟩

/-- Transport a through-family by a smooth family of maps. -/
lemma ConeFamily.map (hj : ConeFamily s j w₁) {f : P.X → W.X → V.X}
    {v : P.X → Frame V.toOpenManifold}
    (hf : ∀ p ∈ s, SmoothGermWithin (P.prod W.toOpenManifold) V.toOpenManifold
      (uncurry f) (Prod.fst ⁻¹' s) (p, j.center p))
    (hv : ∀ p ∈ s, ∀ᶠ z : P.X × W.X in fiberNhds s (p, j.center p),
      pullFrame W.toOpenManifold (f z.1) (v z.1) z.2 = w₁ z.1 z.2) :
    ConeFamily s (j.map V f) v where
  smooth p hp :=
    SmoothGermWithin.comp (A := P.prod (TangleCategory.Euclidean 4)) (B := P.prod W.toOpenManifold)
      (f := «over» (uncurry j.c)) (x := (p, (0 : AmbientSpace))) (s := Prod.fst ⁻¹' s)
      (hf p hp) (smoothAt_fst.smoothGermWithin.pair (hj.smooth p hp)) hp self_mem_nhdsWithin
  cone p hp := by
    filter_upwards [hj.cone p hp, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hj.smooth p hp).near,
      (hj.near hp).eventually (hv p hp),
      (hj.near hp).eventually ((hf p hp).near.filter_mono nhdsWithin_le_nhds)]
      with z hc hz hj hv hf
    exact ((hj.slice hz).pullFrame_comp (hf.slice hz) (v z.1)).symm.trans
      ((pullFrame_mono hv).trans hc)

lemma DiagramFamily.of
    (fit : ∀ p ∈ s, ∀ i ∈ (A p).labeledGerms, i.Fits (A p).w)
    (apart : ∀ p ∈ s, DistinctCenters (A p).labeledGerms)
    (bare : h = .bare → ∀ p ∈ s, ∀ x ∈ (A p).centers, (A p).u x = 1)
    (glow : ∀ p ∈ s, ∀ x ∉ (A p).centers,
      FamilyCompatibleAt h P W.toOpenManifold s L₁ (fun p => (A p).field) (Prod.fst ⁻¹' s) (p, x))
    (shows : ∃ st, ChartsRepresent s A st) :
    DiagramFamily h P s L₁ A := by
  refine ⟨?_, glow, shows⟩
  intro p hp
  have g (x) (hx : x ∉ (A p).centers) : CompatibleAt h W.toOpenManifold (L₁ p) (A p).field univ x :=
    (glow p hp x hx).fiberwise hp (Eventually.of_forall fun _ => hp)
  refine ⟨fit p hp, apart p hp, ?_, g⟩
  intro he; funext x
  by_cases hx : x ∈ (A p).centers
  · exact bare he p hp x hx
  exact (g x hx).unphased he

end

end OAI.Geometry.Skein.BallGerm

/-! ## Composition of motions -/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {D : BoundaryCondition h W}

variable {L : W.X → LocalPhases} {a b c : GermDiagram K W}

private abbrev loop : Set ℝ := Icc 0 1

lemma Motion.last (hab : Motion h L a b) : Admissible h L b := by
  obtain ⟨f, _, rfl, hf, _⟩ := hab
  exact hf.admissible (1 : ℝ) (show (1 : ℝ) ∈ loop by exact right_mem_Icc.mpr zero_le_one)

lemma Motion.tail_eq (hab : Motion h L a b) : a.field =ᶠ[cocompact W.X] b.field := by
  obtain ⟨f, _, rfl, _, e⟩ := hab
  exact e.mono fun _ h => (h 1 (right_mem_Icc.mpr zero_le_one)).symm

lemma Motion.refl (ha : Admissible h L a) : Motion h L a a :=
  ⟨fun _ => a, rfl, rfl, ha.const, Eventually.of_forall fun _ _ _ => rfl⟩

lemma Motion.symm (hab : Motion h L a b) : Motion h L b a := by
  have e := hab.tail_eq
  obtain ⟨f, rfl, rfl, hf, hs⟩ := hab
  have hr : SmoothChangeOn R R loop loop (fun t : ℝ => 1 - t) :=
    ⟨fun _ h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩,
      fun _ _ => (smoothAt_of_global (A := R) (B := R)
        ((contDiff_const.sub contDiff_id).contMDiff) _).smoothGermWithin⟩

  refine ⟨fun t => f (1-t), congrArg f (sub_zero 1), congrArg f (sub_self 1), hf.reparam hr, ?_⟩
  filter_upwards [hs, e] with x hs e p hp
  exact (hs _ (hr.maps hp)).trans e

lemma Motion.of_all
    (f : ℝ → GermDiagram K W) (h₀ : f 0 = a) (h₁ : f 1 = b)
    (hf : DiagramFamily h R univ (fun _ => L) f)
    (hs : ∀ᶠ x in cocompact W.X, ∀ t, (f t).field x = a.field x) :
    Motion h L a b :=
  ⟨f, h₀, h₁, hf.mono (subset_univ _), hs.mono fun _ h _ _ => h _⟩

private def cutoff (r t : ℝ) : ℝ := Real.smoothTransition (4*t-r)

private lemma cutoff_change (r) : SmoothChangeOn R R (univ : Set ℝ) loop (cutoff r) :=
  ⟨fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun _ _ => (smoothAt_of_global (A := R) (B := R)
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff _).smoothGermWithin⟩

lemma Motion.all (hab : Motion h L a b) :
    ∃ f : ℝ → GermDiagram K W, f 0 = a ∧ f 1 = b ∧
      DiagramFamily h R univ (fun _ => L) f ∧
      ∀ᶠ x in cocompact W.X, ∀ t, (f t).field x = a.field x := by
  obtain ⟨f, rfl, rfl, hf, hs⟩ := hab
  refine ⟨_, ?_, ?_, hf.reparam (cutoff_change 1), ?_⟩
  · exact congrArg f (Real.smoothTransition.zero_of_nonpos (by norm_num))

  · exact congrArg f (Real.smoothTransition.one_of_one_le (by norm_num))
  exact hs.mono fun _ h t => h _ ((cutoff_change 1).maps (mem_univ t))

private abbrev seam : ℝ := 1/2

private lemma ramp : ∀ᶠ t in 𝓝 seam, cutoff 0 t = 1 ∧ cutoff 3 t = 0 := by
  filter_upwards [lt_mem_nhds (show (1 : ℝ)/4 < seam by norm_num [seam]),
    gt_mem_nhds (show seam < (3:ℝ)/4 by norm_num [seam])] with t ht hu
  exact ⟨Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩

private abbrev pairTime {X : Type} (f g : ℝ → X) (t : ℝ) :=
  if t < seam then f (cutoff 0 t) else g (cutoff 3 t)

private lemma pair_germ {X : Type} {f g : ℝ → X} (h : f 1 = g 0) (t : ℝ) :
    (f ∘ cutoff 0) =ᶠ[𝓝 t] pairTime f g ∨ (g ∘ cutoff 3) =ᶠ[𝓝 t] pairTime f g := by
  rcases lt_trichotomy t seam with ht|rfl|ht
  · exact Or.inl ((gt_mem_nhds ht).mono fun _ h => (ite_eq_left h).symm)
  · left
    filter_upwards [ramp] with t ht
    simp [pairTime, ht.1, ht.2, h]
  · exact Or.inr ((lt_mem_nhds ht).mono fun _ h => (ite_eq_right (not_lt.mpr h.le)).symm)

private def concatCharts (i j : ChartFamily K R W) : ChartFamily K R W :=
  ⟨pairTime i.c j.c, i.label⟩

variable {f g : ℝ → GermDiagram K W}

private lemma concat_compatible {i j : ChartFamily K R W}
    (hi : ConeFamily loop i (fun t => (f t).w))
    (hj : ConeFamily loop j (fun t => (g t).w))
    (e : i.labeledGerm (1 : ℝ) = j.labeledGerm (0 : ℝ)) :
    ConeFamily univ (concatCharts i j) (fun t => (pairTime f g t).w) ∧
    ∀ t : ℝ, (concatCharts i j).labeledGerm t = pairTime i.labeledGerm j.labeledGerm t := by
  have hl : i.label = j.label := congrArg LabeledGerm.label e
  have hc :=
    ChartGerm.mk_eq.mp (show ChartGerm.mk (i.c (1 : ℝ)) = ChartGerm.mk
        (j.c (0 : ℝ)) from congrArg LabeledGerm.chartGerm e)
  have hi := hi.reparam (cutoff_change 0)
  have hj := hj.reparam (cutoff_change 3)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro (t : ℝ) ht
    have turn : Tendsto (@Prod.fst ℝ AmbientSpace) (𝓝[Prod.fst ⁻¹' univ] (t, 0)) (𝓝 t) :=
      continuousWithinAt_fst
    rcases lt_trichotomy t seam with h|rfl|h
    · apply (hi.smooth t ht).congr
      exact (turn.eventually (gt_mem_nhds h)).mono fun _ h => by
        change i.c _ _ = pairTime i.c j.c _ _; unfold pairTime; rw [ite_eq_left h]

    · apply (hi.smooth _ ht).congr
      have turn₂ : Tendsto (@Prod.snd ℝ AmbientSpace) (𝓝[Prod.fst ⁻¹' univ] (seam, 0)) (𝓝 0) :=
        continuousWithinAt_snd
      filter_upwards [turn.eventually ramp, turn₂.eventually hc] with z hz hc
      change i.c (cutoff 0 z.1) z.2 = pairTime i.c j.c z.1 z.2
      unfold pairTime
      rw [hz.1, hz.2]
      split
      · rfl
      · exact hc
    · apply (hj.smooth t ht).congr
      exact (turn.eventually (lt_mem_nhds h)).mono fun _ h =>
        by change j.c _ _ = pairTime i.c j.c _ _; unfold pairTime; rw [ite_eq_right (not_lt.mpr h.le)]
  · intro t ht
    filter_upwards [hi.cone t ht, hj.cone t ht] with z hi hj
    change pullFrame (TangleCategory.Euclidean 4) (pairTime i.c j.c z.1) (pairTime f g z.1).w z.2 =
      i.label.boundaryLink.cone.frame z.2
    unfold pairTime
    split
    · exact hi
    · rw [hl]
      exact hj
  · intro t
    change LabeledGerm.mk (.mk (pairTime i.c j.c t)) i.label =
      pairTime i.labeledGerm j.labeledGerm t
    unfold pairTime
    split
    · rfl
    · rw [hl]

private lemma combine {I J : List (ChartFamily K R W)}
    (hi : ∀ i ∈ I, ConeFamily loop i (fun t => (f t).w))
    (hj : ∀ j ∈ J, ConeFamily loop j (fun t => (g t).w))
    (e : I.map (ChartFamily.labeledGerm (1 : ℝ)) = J.map (ChartFamily.labeledGerm (0 : ℝ))) :
    ∃ S : List (ChartFamily K R W),
      (∀ i ∈ S, ConeFamily univ i (fun t => (pairTime f g t).w)) ∧
      (∀ t : ℝ, S.map (ChartFamily.labeledGerm t) =
        pairTime (fun s => I.map (ChartFamily.labeledGerm s)) (fun s => J.map (ChartFamily.labeledGerm s)) t) := by
  induction I generalizing J with
  | nil =>
    cases J
    · exact ⟨[], by simp, by simp [pairTime]⟩
    · simp at e
  | cons i I ih =>
    cases J with
    | nil => simp at e
    | cons j J =>
      simp only [List.forall_mem_cons] at hi hj
      obtain ⟨e₁, e₂⟩ := List.cons.inj e
      obtain ⟨S, hS, pS⟩ := ih hi.2 hj.2 e₂
      obtain ⟨ht, hp⟩ := concat_compatible hi.1 hj.1 e₁
      refine ⟨_ :: S, List.forall_mem_cons.mpr ⟨ht, hS⟩, ?_⟩
      intro t
      rw [List.map_cons, pS, hp]
      unfold pairTime
      split <;> rfl

private lemma follow
    (hf : DiagramFamily h R loop (fun _ => L) f)
    (hg : DiagramFamily h R loop (fun _ => L) g)
    (e : f 1 = g 0) :
    DiagramFamily h R univ (fun _ => L) (pairTime f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    unfold pairTime
    split
    · exact hf.admissible _ ((cutoff_change _).maps ht)
    · exact hg.admissible _ ((cutoff_change _).maps ht)
  · intro t ht x hx
    suffices mex : ∃ k : ℝ → GermDiagram K W, DiagramFamily h R univ (fun _ => L) k ∧
        k =ᶠ[𝓝 t] pairTime f g by
      obtain ⟨k, hk, ek⟩ := mex
      refine (hk.phaseCompatible t ht x (ek.eq_of_nhds.symm ▸ hx)).congr (area ht) .rfl ?_
      have turn : Tendsto (@Prod.fst R.X W.X) (fiberNhds univ (t, x)) (𝓝 t) :=
        continuousWithinAt_fst
      exact (turn.eventually ek).mono fun z ez => congrArg (fun a : GermDiagram K W => a.field z.2)
        ez
    rcases pair_germ e t with e|e
    · exact ⟨_, hf.reparam (cutoff_change 0), e⟩
    · exact ⟨_, hg.reparam (cutoff_change 3), e⟩
  · obtain ⟨_, hi⟩ := hf.chartsRepresent
    obtain ⟨_, hj⟩ := hg.chartsRepresent
    have ep := (hi.labeledGerms (1 : ℝ) (show (1 : ℝ) ∈ loop by simp [loop])).symm.trans
      ((congrArg GermDiagram.labeledGerms e).trans (hj.labeledGerms (0 : ℝ) (show (0 : ℝ) ∈ loop by simp [loop])))

    obtain ⟨S, ht, hp⟩ := combine hi.coneFamily hj.coneFamily ep
    refine ⟨S, ?_, ht⟩
    intro t ht
    rw [hp]
    unfold pairTime
    split
    · exact hi.labeledGerms _ ((cutoff_change _).maps ht)
    · exact hj.labeledGerms _ ((cutoff_change _).maps ht)

lemma Motion.trans (hab : Motion h L a b) (hbc : Motion h L b c) : Motion h L a c := by
  have et := hab.tail_eq
  obtain ⟨f, rfl, hf₁, hf, tf⟩ := hab
  obtain ⟨g, rfl, rfl, hg, tg⟩ := hbc
  refine Motion.of_all _ ?_ ?_ (follow hf hg hf₁) ?_
  · unfold pairTime
    rw [ite_eq_left (by norm_num [seam])]
    exact congrArg f (Real.smoothTransition.zero_of_nonpos (by norm_num))
  · unfold pairTime
    rw [ite_eq_right (by norm_num [seam])]
    exact congrArg g (Real.smoothTransition.one_of_one_le (by norm_num))
  · filter_upwards [tf, tg, et] with x hx hy e t
    unfold pairTime
    split
    · exact hx _ ((cutoff_change _).maps (mem_univ t))
    · exact (hy _ ((cutoff_change _).maps (mem_univ t))).trans e.symm

end

end OAI.Geometry.Skein.BallGerm
