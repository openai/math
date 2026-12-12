import OAI.Geometry.Skein.PhasedTangle.GaugePullback

/-!
Families of decorated tangles are stable under reparametrization and insertion.
-/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {P : OpenManifold k} {Q : OpenManifold l} {A : OpenManifold m}
  {s : Set P.X} {t : Set Q.X} {v : Set A.X}

variable {r : P.X → Q.X}

theorem SmoothChangeOn.cts (hr : SmoothChangeOn P Q s t r) : ContinuousOn r s :=
  fun _ hx => (hr.smooth _ hx).continuous hx

theorem SmoothChangeOn.near (hr : SmoothChangeOn P Q s t r) (p : P.X) :
    ∀ᶠ y in 𝓝[s] p, r y ∈ t :=
  mem_of_superset self_mem_nhdsWithin hr.maps

theorem SmoothChangeOn.congr (hr : SmoothChangeOn P Q s t r) {r' : P.X → Q.X} (e : EqOn r r' s) :
    SmoothChangeOn P Q s t r' :=
  ⟨fun _ hx => e hx ▸ hr.maps hx,
   fun _ hx => (hr.smooth _ hx).congr (mem_of_superset self_mem_nhdsWithin e)⟩

theorem SmoothChangeOn.comp {f : Q.X → A.X} (hf : SmoothChangeOn Q A t v f)
    (hr : SmoothChangeOn P Q s t r) :
    SmoothChangeOn P A s v (f ∘ r) :=
  ⟨hf.maps.comp hr.maps, fun _ hx =>
    (hf.smooth _ (hr.maps hx)).comp (hr.smooth _ hx) hx (hr.near _)⟩

theorem SmoothChangeOn.crossing (hr : SmoothChangeOn P Q s t r) (A : OpenManifold m) :
    SmoothChangeOn (P.prod A) (Q.prod A) (Prod.fst ⁻¹' s) (Prod.fst ⁻¹' t) (prodMapLeft r) := by
  have hf : SmoothChangeOn (P.prod A) P (Prod.fst ⁻¹' s) s Prod.fst :=
    ⟨fun _ => id, fun _ _ => smoothAt_fst.smoothGermWithin⟩
  exact ⟨fun _ hx => hr.maps hx, fun _ hx => ((hr.comp hf).smooth _ hx).pair
      smoothAt_snd.smoothGermWithin⟩

theorem SmoothChangeOn.refl : SmoothChangeOn P P s s id :=
  ⟨fun _ => id, fun _ _ => smoothAt_id.smoothGermWithin⟩

theorem SmoothChangeOn.const (y : Q.X) (hy : y ∈ t) : SmoothChangeOn P Q s t (fun _ => y) :=
  ⟨fun _ _ => hy, fun _ _ => (smoothAt_const _).smoothGermWithin⟩

theorem CompatibleFamily.reparam {L : Q.X → A.X → LocalPhases} {a : Q.X → Field A}
    (ha : CompatibleFamily h Q A t L a) (hr : SmoothChangeOn P Q s t r) :
    CompatibleFamily h P A s (L ∘ r) (a ∘ r) :=
  fun _ hz => (ha _ (hr.maps hz)).reparam (area hz)
    (hr.smooth _ hz) (hr.near _) ((hr.crossing A).near _)

variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2} {B : OpenManifold 2}

theorem BoundaryFamilyOn.reparam {d : Q.X → Boundary h B}
    (hd : BoundaryFamilyOn Q t d) (hr : SmoothChangeOn P Q s t r) :
    BoundaryFamilyOn P s (fun x => d (r x)) :=
  ⟨hd.regularBackground.comp (hr.crossing B).cts (hr.crossing B).maps,
    hd.compatible.reparam hr,
    hd.trivialAtInfinity.mono fun _ hx _ hp => hx _ (hr.maps hp)⟩

variable {c : Q.X → Background h N} {b : Q.X → ∀ i, Background h (M i)}

theorem BackgroundFamilyOn.reparam (hc : BackgroundFamilyOn Q t c) (hr : SmoothChangeOn P Q s t r) :
    BackgroundFamilyOn P s (fun x => c (r x)) :=
  ⟨hc.boundary.reparam hr,
    hc.regularBackground.comp (hr.crossing (Inner N)).cts (hr.crossing (Inner N)).maps,
    hc.trivialAtInfinity.mono fun _ hx _ hp => hx _ (hr.maps hp),
    hc.collar.mono fun _ hx _ hp => hx _ (hr.maps hp)⟩

theorem DecoratedTangleFamilyOn.reparam {a : ∀ q, DecoratedTangle (c q)}
    (ha : DecoratedTangleFamilyOn Q t a) (hr : SmoothChangeOn P Q s t r) :
    DecoratedTangleFamilyOn P s (fun x => a (r x)) :=
  ⟨ha.background.reparam hr,
    ha.compatible.reparam hr,
    ha.trivialAtInfinity.mono fun _ hx _ hp => hx _ (hr.maps hp),
    ha.collar.mono fun _ hx _ hp => hx _ (hr.maps hp)⟩

theorem UndecoratedFamilyOn.reparamFamilyOn {a : ∀ q, Undecorated (c q)}
    (ha : UndecoratedFamilyOn Q t c a) (hr : SmoothChangeOn P Q s t r) :
    UndecoratedFamilyOn P s (fun x => c (r x)) (fun x => a (r x)) :=
  ha.reparam hr.smooth hr.maps

theorem InsertionFamilyOn.reparam {F : ∀ q, Insertion (b q) (c q)}
    (hF : InsertionFamilyOn Q t F) (hr : SmoothChangeOn P Q s t r) :
    InsertionFamilyOn P s (fun x => F (r x)) where
  dom i := (hF.dom i).reparam hr
  cod := hF.cod.reparam hr
  smooth i z hz :=
    let hp := hr.crossing (Inner (M i))
    SmoothGermWithin.comp (A := P.prod (Inner (M i))) (B := Q.prod (Inner (M i)))
      (C := Inner N) (f := prodMapLeft r) (g := fun y => ((F y.1).placements i).f y.2) (x := z)
      (hF.smooth i (prodMapLeft r z) (hp.maps hz)) (hp.smooth z hz) hz (hp.near _)
  gauge i :=
    let hp := hr.crossing (Inner (M i))
    (hF.gauge i).comp hp.cts hp.maps
  insertRaw_familyOn hf := hF.insertRaw_familyOn (hr.comp hf)
  insert_familyOn hf := hF.insert_familyOn (hr.comp hf)

theorem CompatibleField.const {a : Field A} {L : A.X → LocalPhases}
    (ha : CompatibleField h A L a) :
    CompatibleFamily h P A s (fun _ => L) (fun _ => a) :=
  fun _ hz => (ha _).toFamily (area hz) (.of_forall fun _ => trivial)

theorem BoundaryFamilyOn.const (d : Boundary h B) : BoundaryFamilyOn P s (fun _ => d) :=
  ⟨d.regularBackground.comp continuous_snd.continuousOn (mapsTo_univ ..), d.compatible.const,
    d.trivialAtInfinity.mono fun _ hx _ _ => hx⟩

theorem BackgroundFamilyOn.const (c : Background h N) : BackgroundFamilyOn P s (fun _ => c) :=
  ⟨.const _, c.regularBackground.comp continuous_snd.continuousOn (mapsTo_univ ..),
    c.trivialAtInfinity.mono fun _ hx _ _ => hx, c.collar.mono fun _ hx _ _ => hx⟩

theorem DecoratedTangleFamilyOn.const {c : Background h N} (a : DecoratedTangle c) :
    DecoratedTangleFamilyOn P s (fun _ => a) :=
  ⟨.const _, a.compatible.const, a.trivialAtInfinity.mono fun _ hx _ _ => hx,
      a.collar.mono fun _ hx _ _ => hx⟩

theorem UndecoratedFamilyOn.const (c : Background h N) (a : Undecorated c) :
    UndecoratedFamilyOn P s (fun _ => c) (fun _ => a) :=
  constant_tangle _

theorem regularBackground_empty (L : Q.X × A.X → LocalPhases) (he : ¬ t.Nonempty) :
    RegularBackground h L (Prod.fst ⁻¹' t) :=
  ⟨fun z hz => (he ⟨z.1, hz⟩).elim, fun _ z hz => (he ⟨z.1, hz⟩).elim⟩

private theorem ev_empty {α : Type} {l : Filter α} {p : α → Q.X → Prop} (he : ¬ t.Nonempty) :
    ∀ᶠ x in l, ∀ y ∈ t, p x y :=
  .of_forall fun _ y hy => (he ⟨y, hy⟩).elim

theorem BoundaryFamilyOn.empty {d : Q.X → Boundary h B} (he : ¬ t.Nonempty) :
    BoundaryFamilyOn Q t d :=
  ⟨regularBackground_empty _ he, fun z hz => (he ⟨z.1, hz⟩).elim, ev_empty he⟩

theorem BackgroundFamilyOn.empty (he : ¬ t.Nonempty) : BackgroundFamilyOn Q t c :=
  ⟨.empty he, regularBackground_empty _ he, ev_empty he, ev_empty he⟩

theorem DecoratedTangleFamilyOn.empty {a : ∀ q, DecoratedTangle (c q)} (he : ¬ t.Nonempty) :
    DecoratedTangleFamilyOn Q t a :=
  ⟨.empty he, fun z hz => (he ⟨z.1, hz⟩).elim, ev_empty he, ev_empty he⟩

theorem UndecoratedFamilyOn.empty {a : ∀ q, Undecorated (c q)} (he : ¬ t.Nonempty) :
    UndecoratedFamilyOn Q t c a :=
  ⟨⟨fun z hz => (he ⟨z.1, hz⟩).elim,∅, isCompact_empty,
      fun y hy => (he ⟨y, hy⟩).elim⟩,
    fun z hz => (he ⟨z.1, hz⟩).elim,
    ⟨∅, isCompact_empty, fun y hy => (he ⟨y, hy⟩).elim⟩,
    ⟨⟨1/2,by norm_num⟩,fun y hy => (he ⟨y,hy⟩).elim⟩⟩

theorem InsertionFamilyOn.empty {F : ∀ q, Insertion (b q) (c q)} (he : ¬ t.Nonempty) :
    InsertionFamilyOn Q t F where
  dom _ := .empty he
  cod := .empty he
  smooth _ z hz := (he ⟨z.1, hz⟩).elim
  gauge _ := ⟨fun _ z hz => (he ⟨z.1, hz⟩).elim, fun _ z hz => (he ⟨z.1, hz⟩).elim⟩
  insertRaw_familyOn hr _ _ _ := .empty fun ⟨_, hx⟩ => he ⟨_, hr.maps hx⟩
  insert_familyOn hr _ _ _ := .empty fun ⟨_, hx⟩ => he ⟨_, hr.maps hx⟩

theorem CompatibleFamily.congr {L L' : P.X → A.X → LocalPhases} {a a' : P.X → Field A}
    (ha : CompatibleFamily h P A s L a) (eL : EqOn L L' s) (ea : EqOn a a' s) :
    CompatibleFamily h P A s L' a' :=
  fun _ hz => (ha _ hz).congr (area hz)
    (mem_of_superset self_mem_nhdsWithin fun _ hy => congrFun (eL hy) _)
    (mem_of_superset self_mem_nhdsWithin fun _ hy => congrFun (ea hy) _)

theorem BoundaryFamilyOn.congr {d d' : Q.X → Boundary h B}
    (hd : BoundaryFamilyOn Q t d) (e : EqOn d d' t) : BoundaryFamilyOn Q t d' :=
  ⟨hd.regularBackground.congr (fun _ hz => congrFun (congrArg Boundary.phases (e hz)) _),
    hd.compatible.congr (fun _ hz => congrArg Boundary.phases (e hz))
      (fun _ hz => congrArg Boundary.field (e hz)),
    hd.trivialAtInfinity.mono fun _ hx _ hp => e hp ▸ hx _ hp⟩

theorem BackgroundFamilyOn.congr {c' : Q.X → Background h N}
    (hc : BackgroundFamilyOn Q t c) (e : EqOn c c' t) : BackgroundFamilyOn Q t c' :=
  ⟨hc.boundary.congr (fun _ hp => congrArg Background.boundary (e hp)),
    hc.regularBackground.congr (fun _ hz => congrFun (congrArg Background.phases (e hz)) _),
    hc.trivialAtInfinity.mono fun _ hx _ hp => e hp ▸ hx _ hp,
    hc.collar.mono fun _ hx _ hp => e hp ▸ hx _ hp⟩

theorem DecoratedTangleFamilyOn.congr {c' : Q.X → Background h N} {a : ∀ q, DecoratedTangle (c q)}
    {a' : ∀ q, DecoratedTangle (c' q)}
    (ha : DecoratedTangleFamilyOn Q t a) (ec : EqOn c c' t)
    (ea : EqOn (fun q => (a q).field) (fun q => (a' q).field) t) :
      DecoratedTangleFamilyOn Q t a' := by
  refine ⟨ha.background.congr ec, ha.compatible.congr (fun _ hp => congrArg Background.phases
        (ec hp)) ea,
    ha.trivialAtInfinity.mono (fun _ hx _ hp => (congrFun (ea hp) _).symm.trans (hx _ hp)),
    ha.collar.mono (fun _ hx p hp => ?_)⟩
  have ex := hx p hp
  rwa [← show (a p).field = (a' p).field from ea hp, ← congrArg Background.boundary (ec hp)]

end

end OAI.Geometry.Skein.PhasedTangle

/-! Families defined precisely on parameter subsets. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {P : OpenManifold k} {Q : OpenManifold l} {A : OpenManifold m}
  {s : Set P.X} {t : Set Q.X} {v : Set A.X}

variable {r : s → t}

theorem exists_retract {X : Type} {s : Set X} (hs : s.Nonempty) : ∃ ρ : X → s, Retracts ρ := by
  classical
  obtain ⟨x, hx⟩ := hs
  exact ⟨fun y => if h : y ∈ s then ⟨y, h⟩ else ⟨x, hx⟩, fun y => dite_eq_left y.property⟩

theorem Retracts.fix {X : Type} {s : Set X} {ρ : X → s}
    (hρ : Retracts ρ) {x} (hx : x ∈ s) : (ρ x).val = x :=
  congrArg Subtype.val (hρ ⟨x, hx⟩)

theorem Retracts.change {ρ : P.X → s} (hρ : Retracts ρ) :
    SmoothChangeOn P P s s (fun x => ρ x) :=
  SmoothChangeOn.refl.congr (fun _ hx => (hρ.fix hx).symm)

theorem SmoothChangeOn.reparam {f : P.X → Q.X} (hf : SmoothChangeOn P Q s t f) :
    Reparam P Q (fun x : s => (⟨f x, hf.maps x.property⟩ : ↥t)) :=
  fun _ hρ => hf.comp hρ.change

variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2} {B : OpenManifold 2}

theorem BoundaryFamily.reparam {d : t → Boundary h B}
    (hd : BoundaryFamily Q d) (hr : Reparam P Q r) :
    BoundaryFamily P (fun p => d (r p)) := by
  intro ρ hρ
  by_cases hs : s.Nonempty
  · obtain ⟨σ, hσ⟩ := exists_retract (s := t) ⟨_, (r (ρ hs.some)).property⟩
    let good (f : P.X → t) := BoundaryFamilyOn P s (fun p => d (f p))
    have e : (fun p => σ (r (ρ p))) = (fun p => r (ρ p)) := funext fun _ => hσ _
    exact (congrArg good e).mp ((hd σ hσ).reparam (hr ρ hρ))
  · exact .empty hs

theorem BackgroundFamily.reparam {c : t → Background h N}
    (hc : BackgroundFamily Q c) (hr : Reparam P Q r) :
    BackgroundFamily P (fun p => c (r p)) := by
  intro ρ hρ
  by_cases hs : s.Nonempty
  · obtain ⟨σ, hσ⟩ := exists_retract (s := t) ⟨_, (r (ρ hs.some)).property⟩
    let good (f : P.X → t) := BackgroundFamilyOn P s (fun p => c (f p))
    have e : (fun p => σ (r (ρ p))) = (fun p => r (ρ p)) := funext fun _ => hσ _
    exact (congrArg good e).mp ((hc σ hσ).reparam (hr ρ hρ))
  · exact .empty hs

theorem DecoratedTangleFamily.reparam {c : t → Background h N} {a : ∀ q, DecoratedTangle (c q)}
    (ha : DecoratedTangleFamily Q a) (hr : Reparam P Q r) :
    DecoratedTangleFamily P (fun p => a (r p)) := by
  intro ρ hρ
  by_cases hs : s.Nonempty
  · obtain ⟨σ, hσ⟩ := exists_retract (s := t) ⟨_, (r (ρ hs.some)).property⟩
    let good (f : P.X → t) := DecoratedTangleFamilyOn P s (fun p => a (f p))
    have e : (fun p => σ (r (ρ p))) = (fun p => r (ρ p)) := funext fun _ => hσ _
    exact (congrArg good e).mp ((ha σ hσ).reparam (hr ρ hρ))
  · exact .empty hs

theorem InsertionFamily.reparam {b : t → ∀ i, Background h (M i)} {c : t → Background h N}
    {F : ∀ q, Insertion (b q) (c q)}
    (hF : InsertionFamily Q F) (hr : Reparam P Q r) :
    InsertionFamily P (fun p => F (r p)) := by
  intro ρ hρ
  by_cases hs : s.Nonempty
  · obtain ⟨σ, hσ⟩ := exists_retract (s := t) ⟨_, (r (ρ hs.some)).property⟩
    let good (f : P.X → t) := InsertionFamilyOn P s (fun p => F (f p))
    have e : (fun p => σ (r (ρ p))) = (fun p => r (ρ p)) := funext fun _ => hσ _
    exact (congrArg good e).mp ((hF σ hσ).reparam (hr ρ hρ))
  · exact .empty hs

theorem BoundaryFamilyOn.family {d : Q.X → Boundary h B}
    (hd : BoundaryFamilyOn Q t d) :
    BoundaryFamily Q (fun q : t => d q) :=
  fun _ hρ => hd.reparam hρ.change

theorem BackgroundFamilyOn.family {c : Q.X → Background h N}
    (hc : BackgroundFamilyOn Q t c) :
    BackgroundFamily Q (fun q : t => c q) :=
  fun _ hρ => hc.reparam hρ.change

theorem DecoratedTangleFamilyOn.family {c : Q.X → Background h N} {a : ∀ q, DecoratedTangle (c q)}
    (ha : DecoratedTangleFamilyOn Q t a) :
    DecoratedTangleFamily Q (fun q : t => a q) :=
  fun _ hρ => ha.reparam hρ.change

theorem UndecoratedFamilyOn.family {c : Q.X → Background h N} {a : ∀ q, Undecorated (c q)}
    (ha : UndecoratedFamilyOn Q t c a) :
    UndecoratedFamily Q (fun q : t => c q) (fun q : t => a q) :=
  fun _ hρ => ha.reparamFamilyOn hρ.change

theorem InsertionFamilyOn.family {b : Q.X → ∀ i, Background h (M i)} {c : Q.X → Background h N}
    {F : ∀ q, Insertion (b q) (c q)}
    (hF : InsertionFamilyOn Q t F) :
    InsertionFamily Q (fun q : t => F q) :=
  fun _ hρ => hF.reparam hρ.change

theorem BoundaryFamilyOn.of_family {d : Q.X → Boundary h B}
    (hd : BoundaryFamily Q (fun q : t => d q)) :
    BoundaryFamilyOn Q t d := by
  by_cases he : t.Nonempty
  · obtain ⟨ρ, hρ⟩ := exists_retract he
    exact (hd ρ hρ).congr (fun _ hp => congrArg d (hρ.fix hp))
  · exact .empty he

theorem BackgroundFamilyOn.of_family {c : Q.X → Background h N}
    (hc : BackgroundFamily Q (fun q : t => c q)) :
    BackgroundFamilyOn Q t c := by
  by_cases he : t.Nonempty
  · obtain ⟨ρ, hρ⟩ := exists_retract he
    exact (hc ρ hρ).congr (fun _ hp => congrArg c (hρ.fix hp))
  · exact .empty he

theorem DecoratedTangleFamilyOn.of_family {c : Q.X → Background h N}
    {a : ∀ q, DecoratedTangle (c q)}
    (ha : DecoratedTangleFamily Q (fun q : t => a q)) :
    DecoratedTangleFamilyOn Q t a := by
  by_cases he : t.Nonempty
  · obtain ⟨ρ, hρ⟩ := exists_retract he
    exact (ha ρ hρ).congr (fun _ hp => congrArg c (hρ.fix hp))
      (fun _ hp => congrArg (fun q => (a q).field) (hρ.fix hp))
  · exact .empty he

theorem UndecoratedFamilyOn.of_family {c : Q.X → Background h N} {a : ∀ q, Undecorated (c q)}
    (ha : UndecoratedFamily Q (fun q : t => c q) (fun q : t => a q)) :
    UndecoratedFamilyOn Q t c a := by
  by_cases he : t.Nonempty
  · obtain ⟨ρ, hρ⟩ := exists_retract he
    exact (ha ρ hρ).congr (fun _ hp => congrArg (fun q => (c q).boundary.points.w) (hρ.fix hp))
      (fun _ hp => congrArg (fun q => (a q).w) (hρ.fix hp))
  · exact .empty he

theorem BoundaryFamily.const (d : Boundary h B) : BoundaryFamily P (fun _ : s => d) :=
  fun _ _ => .const _

theorem BackgroundFamily.const (c : Background h N) : BackgroundFamily P (fun _ : s => c) :=
  fun _ _ => .const _

theorem DecoratedTangleFamily.const {c : Background h N} (a : DecoratedTangle c) :
    DecoratedTangleFamily P (fun _ : s => a) :=
  fun _ _ => .const _

section
variable {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
  {F : ∀ p, Insertion (b p) (c p)}

theorem BackgroundFamily.boundary (hc : BackgroundFamily P c) :
    BoundaryFamily P (fun p => (c p).boundary) :=
  fun ρ hρ => (hc ρ hρ).boundary

theorem DecoratedTangleFamily.background {a : ∀ p, DecoratedTangle (c p)}
    (ha : DecoratedTangleFamily P a) : BackgroundFamily P c :=
  fun ρ hρ => (ha ρ hρ).background

theorem InsertionFamily.dom (hF : InsertionFamily P F) (i : ι) :
    BackgroundFamily P (fun p => b p i) :=
  fun ρ hρ => (hF ρ hρ).dom i

theorem InsertionFamily.cod (hF : InsertionFamily P F) : BackgroundFamily P c :=
  fun ρ hρ => (hF ρ hρ).cod

variable [T2Space P.X]

theorem InsertionFamily.insert_family (hF : InsertionFamily P F) (hs : IsCompact s)
    (a : ∀ p i, DecoratedTangle (b p i)) (ha : ∀ i, DecoratedTangleFamily P (fun p => a p i)) :
    DecoratedTangleFamily P (fun p => (F p).insert (a p)) :=
  fun ρ hρ => (hF ρ hρ).insert_familyOn .refl hs _ (fun i => ha i ρ hρ)

theorem InsertionFamily.insertRaw_family (hF : InsertionFamily P F) (hs : IsCompact s)
    (a : ∀ p i, Undecorated (b p i))
    (ha : ∀ i, UndecoratedFamily P (fun p => b p i) (fun p => a p i)) :
    UndecoratedFamily P c (fun p => (F p).insertRaw (a p)) :=
  fun ρ hρ => (hF ρ hρ).insertRaw_familyOn .refl hs _ (fun i => ha i ρ hρ)

end

theorem InsertionFamilyOn.of_family {b : Q.X → ∀ i, Background h (M i)} {c : Q.X → Background h N}
    {F : ∀ q, Insertion (b q) (c q)}
    (hF : InsertionFamily Q (fun q : t => F q)) :
    InsertionFamilyOn Q t F := by
  by_cases he : t.Nonempty
  swap; · exact .empty he
  obtain ⟨ρ, hρ⟩ := exists_retract he
  refine ⟨fun i => .of_family (hF.dom i), .of_family hF.cod, ?_, ?_, ?_, ?_⟩
  · intro i z hz
    apply ((hF ρ hρ).smooth i z hz).congr
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact congrArg (fun p => ((F p).placements i).f y.2) (hρ.fix hy)
  · intro i
    exact ((hF ρ hρ).gauge i).congr
      (fun z hz => congrArg (fun p => (b p i).phases z.2) (hρ.fix hz))
      (fun z hz => congrArg (fun p => (c p).phases (((F p).placements i).f z.2)) (hρ.fix hz))
      (fun z hz => congrArg (fun p => (F p).gauges i z.2) (hρ.fix hz))
  · intro _ _ _ _ _ hr hs a ha
    exact .of_family ((hF.reparam hr.reparam).insertRaw_family hs
      (fun p => a p) (fun i => (ha i).family))
  · intro _ _ _ _ _ hr hs a ha
    exact .of_family ((hF.reparam hr.reparam).insert_family hs
      (fun p => a p) (fun i => (ha i).family))

end

end OAI.Geometry.Skein.PhasedTangle
