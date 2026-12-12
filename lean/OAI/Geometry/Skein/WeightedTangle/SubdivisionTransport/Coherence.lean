import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.Resolutions

/-!
Aligning presentations along a subdivision compares the transports assigned by different
resolutions.
-/

namespace OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
variable {X : Labels} {R : Subdivision.LocalModels} {t : ∀ i, WeightedTangle.Site (L i)}
  {s : WeightedTangle.Site M}
variable {x : Term X True t s}

open Subdivision (Index CutData Cutting)

namespace Closure

variable (a : Index R) (b : Term X True (a.sites t) s)

structure Data (x : Term X True t s) (a : Index R) (b : Term X True (a.sites t) s) : Prop where
  marks : b.marks = x.marks
  inside j c :
    pullFrame (Inner (R.chamber (a.key j))) (b.placements (.inr j)).f (x.profile c) =
      (R.wire (a.key j)).profile c
  outside p : p ∈ Exterior b.placements → ∀ c, b.profile c p = x.profile c p

variable {a b}
variable (slot : ∀ i, b.placements (.inl i) = x.placements i)
variable (y : ∀ i, ClosedTerm X True (t i))
include slot

lemma outer {p} (h : p ∈ Exterior b.placements) (c) :
    (x.plug y).profile c p = x.profile c p := by
  refine x.pasted_out _ _ ?_
  intro hx
  obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hx
  rw [← slot] at h
  exact b.occupy (.inl i) q h

lemma inner (j) (c) :
    pullFrame (Inner (R.chamber (a.key j))) (b.placements (.inr j)).f ((x.plug y).profile c) =
      pullFrame (Inner (R.chamber (a.key j))) (b.placements (.inr j)).f (x.profile c) := by
  funext p
  refine pullFrame_mono (x.pasted_out _ _ ?_)
  intro hx
  obtain ⟨i, h⟩ := mem_iUnion.mp hx
  rw [← slot] at h
  exact b.distinct (i := .inr j) (k := .inl i) (by simp) p h

lemma plug_marks :
    (b.plug (sumElim y (fun j => wire R X (a.key j)))).marks =
      b.marks ∪ ⋃ i, (fun z => z.post (x.placements i)) '' (y i).marks := by
  simp only [Term.plug_marks, iUnion_sum, slot]
  exact congrArg (b.marks ∪ ·) <| union_eq_left.mpr <|
    iUnion_subset fun _ => (image_empty _).subset.trans (empty_subset _)

lemma close (h : Data x a b) :
    b.plug (sumElim y (fun j => wire R X (a.key j))) = x.plug y := by
  apply ClosedTerm.ext
  · symm
    apply b.paste_unique
    · exact fun c p hp => (outer slot y hp c).trans (h.outside p hp c).symm
    · rintro (i|j) c
      · rw [slot]
        exact x.pasted_read _ i c
      · exact (inner slot y j c).trans (h.inside j c)
  · rw [plug_marks slot, Term.plug_marks, h.marks]

omit slot in
lemma of_isResolution (h : IsResolution x a b) : Data x a b := by
  let y := fun i => ClosedTerm.movingContext X (t i)
  constructor
  · have e := congrArg Term.marks (h.close y)
    have empty : (⋃ i, (fun z => z.post (x.placements i)) '' (y i).marks) = ∅ :=
      iUnion_eq_empty.mpr fun _ => image_empty _
    rwa [plug_marks h.slot, Term.plug_marks, empty, union_empty, union_empty] at e
  · intro j c
    rw [← inner h.slot y, ← h.close]
    exact b.pasted_read _ (.inr j) c
  · intro p hp c
    rw [← outer h.slot y hp, ← h.close]
    exact (b.pasted_out _ c hp).symm

end Closure

namespace Alignment

structure MovingLabel (X : Labels) (M : Manifold.Collars.CollaredPiece 2) (P : Topology.Prism) where
  labelAtSite : LabelAtSite X
  e : P → WeightedTangle.Placement labelAtSite.chamber M
  continuous : ∀ q, Continuous fun p => (e p).f q

def MovingLabel.mark (b : MovingLabel X M P) (p : P) : WeightedTangle.Mark X M :=
  ⟨b.labelAtSite, b.e p⟩

lemma closed (b c : MovingLabel X M P) : IsClosed {p | b.mark p = c.mark p} := by
  obtain ⟨a, e, he⟩ := b
  obtain ⟨a', e', he'⟩ := c
  by_cases h : a = a'
  · subst a'
    change IsClosed {p | Mark.mk a (e p) = Mark.mk a (e' p)}
    have : {p | Mark.mk a (e p) = Mark.mk a (e' p)} =
        ⋂ q, {p | (e p).f q = (e' p).f q} := by
      ext
      rw [mem_iInter]
      exact ⟨fun h q => by rw [mem_ofPred]; rw [Mark.same h],
        fun h => congrArg (Mark.mk a) (Manifold.Collars.OrientedEmbedding.ext_fun (funext h))⟩
    rw [this]
    exact isClosed_iInter fun q => isClosed_eq (he q) (he' q)
  have : {p | Mark.mk a (e p) = Mark.mk a' (e' p)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hp => h (congrArg Mark.labelAtSite hp)
  change IsClosed {p | Mark.mk a (e p) = Mark.mk a' (e' p)}
  rw [this]
  exact isClosed_empty

lemma match_beacons {I J : Type} [Finite J]
    (b : I → MovingLabel X M P) (c : J → MovingLabel X M P)
    (bi : ∀ p, Injective fun i => (b i).mark p)
    (ci : ∀ p, Injective fun j => (c j).mark p)
    (h : ∀ p, range (fun i => (b i).mark p) = range (fun j => (c j).mark p)) :
    ∃ w : I ≃ J, ∀ i p, (b i).mark p = (c (w i)).mark p := by
  let : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected
  have pick (i) (p) : ∃ j, (c j).mark p = (b i).mark p := (h p).subset (mem_range_self i)
  choose w hw using fun i => pick i P.point
  have bij : Bijective w := by
    constructor
    · intro i i' e
      apply bi P.point
      dsimp only
      rw [← hw, ← hw, e]
    · intro j
      obtain ⟨i, e⟩ := (h P.point).symm.subset (mem_range_self j)
      exact ⟨i, ci _ ((hw i).trans e)⟩
  refine ⟨Equiv.ofBijective _ bij, fun i p => ?_⟩
  let S j := {q | (c j).mark q = (b i).mark q}
  have cs j : IsClosed (S j) := closed ..
  have comp (j) : (S j)ᶜ = ⋃ k : {k // k ≠ j}, S k := by
    ext q
    rw [mem_iUnion]
    constructor
    · intro g
      obtain ⟨k, e⟩ := pick i q
      have : k ≠ j := by rintro rfl; exact g e
      exact ⟨⟨k, this⟩, e⟩
    · rintro ⟨⟨k, hk⟩, ek⟩ ej
      exact hk (ci _ (Eq.trans ek (Eq.symm ej)))
  have os : IsOpen (S (w i)) := by
    rw [← isClosed_compl_iff, comp]
    exact isClosed_iUnion_of_finite fun _ => cs _
  have : IsClopen (S (w i)) := ⟨cs _, os⟩
  exact Eq.symm ((this.eq_univ ⟨_, hw i⟩).symm.subset (mem_univ p))

lemma admissibleOp_continuous {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)} {A : ∀ p, AdmissibleOp (t p) (s p)}
    (pp : AdmissibleOpPlot A) (i : I) (q) :
    Continuous (fun p => ((A p).placements i).f q) :=
  continuous_iff_continuousAt.mpr fun p =>
    (pp.slot i p q).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

def inputPlacementRange (p : InputPlacement M) := range p.placement.f

lemma inputPlacement_inj (A : AdmissibleOp t s) :
    Injective (fun i => asInputPlacement (A.placements i)) := by
  intro i j h
  by_contra n
  obtain ⟨q⟩ := (A.nondegenerateInputs i).resolve_right (fun a => n (a.2.allEq ..))
  exact A.distinct n q ((congrArg inputPlacementRange h).subset (mem_range_self q))

end Alignment

namespace Present

variable {K : Type} {H : K → Manifold.Collars.CollaredPiece 2}

structure Scheme (X : Labels) (I : Type) (H : K → Manifold.Collars.CollaredPiece 2) where
  B : Type
  fin : Finite B
  fork : I ⊕ B ≃ K
  labelSite (b : B) : WeightedTangle.Site (H (fork (.inr b)))
  label (b : B) : X (labelSite b)

attribute [local instance] Scheme.fin

namespace Scheme
variable (S : Scheme X I H)

abbrev v (i : I) := S.fork (.inl i)

abbrev tag (b : S.B) := S.fork (.inr b)

abbrev labels : LabelFamily X := ⟨S.B, fun b => labelAtSite (S.label b), S.fin⟩

abbrev sites (u : ∀ k, WeightedTangle.Site (H k)) := fun i => u (S.v i)

variable {u : ∀ k, WeightedTangle.Site (H k)}

def mark (A : RegularOp u s) (b : S.B) : WeightedTangle.Mark X M :=
  ⟨S.labels.labelAtSite b, A.placements (S.tag b)⟩

/-- The slot bijection, with any extra slots inserted. -/
def interleave (J : Type) {D : Type} (m : D ≃ S.B) :
    ((I ⊕ J) ⊕ D) ≃ (K ⊕ J) :=
  (Equiv.sumAssoc I J D).trans <|
    ((Equiv.refl I).sumCongr (Equiv.sumComm J D)).trans <|
      (Equiv.sumAssoc I D J).symm.trans <|
        (((Equiv.refl I).sumCongr m).trans S.fork).sumCongr (Equiv.refl J)

end Scheme

variable {S : Scheme X I H} {u : ∀ k, WeightedTangle.Site (H k)}

structure Model (S : Scheme X I H) (A : RegularOp u s) (x : Term X True (S.sites u) s) :
    Prop where
  flag b : S.labelSite b = u (S.tag b)
  w : x.profile = A.profile
  slot i : x.placements i = A.placements (S.v i)
  marks : x.marks = range (S.mark A)

variable {A : RegularOp u s} {x : Term X True (S.sites u) s}

namespace Model

variable {a : Index R}

abbrev route (S : Scheme X I H) (a : Index R) :=
  S.interleave a.J (Equiv.refl S.B)

lemma fit (h : Model S A x) (a : Index R) :
    ∀ z, (a.sites u z).bundledSite =
      (S.labels.site (a.sites (S.sites u)) ((route S a).symm z)).bundledSite := by
  intro z
  obtain ⟨w, rfl⟩ := (route S a).surjective z
  rw [Equiv.symm_apply_apply]
  rcases w with (i|j)|b
  · rfl
  · rfl
  · exact congrArg Site.bundledSite (h.flag b).symm

variable [Finite K]

def presentation (h : Model S A x) (D : CutData a A) :
    Presentation S.labels (a.sites (S.sites u)) s :=
  D.cut.toAdmissibleOp.shuffle _ (route S a).symm.bijective (h.fit a)

lemma presentation_w (h : Model S A x) (D : CutData a A) :
    (h.presentation D).profile = D.cut.profile :=
  AdmissibleOp.shuffle_w ..

lemma presentation_e (h : Model S A x) (D : CutData a A) (w) :
    asInputPlacement ((h.presentation D).placements w) = asInputPlacement
      (D.cut.placements (route S a w)) := by
  have := D.cut.toAdmissibleOp.shuffle_inputPlacement _ (h.fit a) (route S a w)
      (hr := (route S a).symm.bijective)
  rw [Equiv.symm_apply_apply] at this
  exact this

abbrev legs (S : Scheme X I H) (D : CutData a A) : Slots (a.chamber (fun i => H (S.v i))) M :=
  sumElim (fun i => D.cut.placements (.inl (S.v i))) (fun j => D.cut.placements (.inr j))

lemma presentation_ms (h : Model S A x) (D : CutData a A) :
    range (Presentation.mark (h.presentation D)) = x.marks := by
  rw [h.marks]
  refine congrArg range (funext fun b => congrArg (Mark.mk (S.labels.labelAtSite b)) ?_)
  exact (InputPlacement.same (h.presentation_e D (.inr b))).trans (D.old (S.tag b))

lemma presentation_slot (h : Model S A x) (D : CutData a A) :
    ∀ i, (h.presentation D).placements (.inl i) = legs S D i := by
  rintro (i|j)
  · exact InputPlacement.same (h.presentation_e D (.inl (.inl i)))
  · exact InputPlacement.same (h.presentation_e D (.inl (.inr j)))

def term (h : Model S A x) (D : CutData a A) :
    Term X True (a.sites (S.sites u)) s where
  profile := D.cut.profile
  marks := x.marks
  placements := legs S D
  guarded _ := D.cut.disjointWeights
  finite := letI := x.finite; inferInstance
  writes := ⟨S.labels, h.presentation D, h.presentation_w D, h.presentation_ms D, h.presentation_slot D⟩

lemma isResolution (h : Model S A x) (D : CutData a A) : IsResolution x a (h.term D) := by
  have hs (i) : (h.term D).placements (.inl i) = x.placements i :=
    (D.old (S.v i)).trans (h.slot i).symm
  refine ⟨fun _ => D.finiteFibers, hs, fun y => Closure.close hs y ?_⟩
  refine ⟨rfl, fun j c => by rw [h.w]; exact D.inside j c, ?_⟩
  intro p hp c
  change D.cut.profile c p = x.profile c p
  rw [h.w]
  rcases D.cut.orOuter p with g | ⟨k|j,q,rfl⟩
  · exact D.outside _ g _
  · rw [D.cut.erased _ (D.cut.occupy _ _), D.old, A.erased _ (A.occupy _ _)]
  · exact ((h.term D).occupy (.inr j) q hp).elim

def send (h : Model S A x) (D : Cutting R A) : Resolution R x :=
  ⟨D.idx, h.term D.plan, h.isResolution D.plan⟩

lemma send_injective (h : Model S A x) : Injective (h.send (R := R)) := by
  rintro ⟨a, D⟩ ⟨a', E⟩ e
  have : a = a' := congrArg Resolution.idx e
  subst a'
  have pack := congrArg (fun r => (⟨r.idx, r.cut⟩ :
    Σ d : Index R, Term X True (d.sites (S.sites u)) s)) e
  have term_eq := sigma_mk_injective pack
  change h.term D = h.term E at term_eq
  have data : D.cut = E.cut := by
    refine RegularOp.ext (AdmissibleOp.ext (ColoredOp.ext ?_ (congrArg Term.profile term_eq)))
    rintro (i|j)
    · rw [D.old, E.old]
    · exact congrArg (fun t => (t.placements (.inr j)).f) term_eq
  cases D; cases E; cases data; rfl

end Model

section family
variable {u : P → ∀ k, WeightedTangle.Site (H k)} {s : P → WeightedTangle.Site M}
variable {A : ∀ p, RegularOp (u p) (s p)} {x : ∀ p, Term X True (S.sites (u p)) (s p)}
variable [Finite K]

def resolutionFamily (h : ∀ p, Model S (A p) (x p)) (D : Subdivision.CutFamily R A) :
    ResolutionFamily R x where
  idx := D.idx
  cut p := (h p).term (D.plan p)
  isResolution p := (h p).isResolution (D.plan p)
  plot :=
    ⟨S.labels, fun p => (h p).presentation (D.plan p),
      AdmissibleOpPlot.shuffle D.plot _ (Model.route S D.idx).symm.bijective (fun p => (h p).fit _),
      fun p => ⟨(h p).presentation_w _, (h p).presentation_ms _, (h p).presentation_slot _⟩⟩

end family

lemma recognize [Finite K]
    (h : Model S A x) {a : Index R} {t : Term X True (a.sites (S.sites u)) s}
    (g : IsResolution x a t) (C : AdmissibleOp (a.sites u) s)
    (cw : C.profile = t.profile) (old : ∀ k, C.placements (.inl k) = A.placements k)
    (arc : ∀ j, C.placements (.inr j) = t.placements (.inr j)) :
    ∃ D : CutData a A, D.cut.toAdmissibleOp = C ∧ h.term D = t := by
  have old_var i : C.placements (.inl (S.v i)) = t.placements (.inl i) := by rw [old,g.slot,h.slot]
  have data := Closure.of_isResolution g
  have mist : DisjointWeights C.profile := cw ▸ t.disjointWeights
  have dry : FiniteNonzeroFibers C.profile := cw ▸ g.hasFiniteFibers trivial
  have inside j c :
      pullFrame (Inner (R.chamber (a.key j))) (C.placements (.inr j)).f (A.profile c) =
        (R.wire (a.key j)).profile c := by rw [← h.w,arc,data.inside]
  have outside p (hp : p ∈ Exterior C.placements) c : C.profile c p = A.profile c p := by
    rw [cw, ← h.w]
    refine data.outside p ?_ c
    intro mem
    obtain ⟨i|j,q,rfl⟩ := mem_iUnion.mp mem
    · rw [← old_var] at hp; exact C.occupy _ _ hp
    · rw [← arc] at hp; exact C.occupy _ _ hp
  refine ⟨⟨⟨C, mist⟩, dry, old, inside, outside⟩, rfl, Term.ext cw data.marks.symm ?_⟩
  rintro (i|j)
  · exact old_var i
  · exact arc j

section
open Alignment

variable {u : P → ∀ k, WeightedTangle.Site (H k)} {s : P → WeightedTangle.Site M}
variable {A : ∀ p, RegularOp (u p) (s p)} {x : ∀ p, Term X True (S.sites (u p)) (s p)}

lemma align {d : LabelFamily X}
    (h : ∀ p, Model S (A p) (x p)) (pp : RegularOpPlot A) (v : ResolutionFamily R x)
    {F : ∀ p, Presentation d (v.idx.sites (S.sites (u p))) (s p)}
    (f : AdmissibleOpPlot F) (say : ∀ p, Represents (F p) (v.cut p)) :
    ∃ m : d.slot ≃ S.B, ∀ j p, Presentation.mark (F p) j = S.mark (A p) (m j) := by
  let b j : MovingLabel X M P := ⟨d.labelAtSite j, _, admissibleOp_continuous f (.inr j)⟩
  let c k : MovingLabel X M P := ⟨S.labels.labelAtSite k, _, admissibleOp_continuous pp (S.tag k)⟩
  let peg (m : WeightedTangle.Mark X M) := asInputPlacement m.placement
  refine match_beacons b c ?_ ?_ (fun p => ?_)
  · intro p i j e
    exact Sum.inr.inj (inputPlacement_inj (F p) (congrArg peg e))
  · intro p i j e
    exact Sum.inr.inj (S.fork.injective (inputPlacement_inj (A p).toAdmissibleOp (congrArg peg e)))
  · exact (say p).marks.trans
      ((Closure.of_isResolution (v.isResolution p)).marks.trans (h p).marks)

lemma resolutionFamily_surjective [Finite K] (h : ∀ p, Model S (A p) (x p)) (pp : RegularOpPlot A) :
    Surjective (resolutionFamily (R := R) h) := by
  intro v
  have := (x P.point).finite
  obtain ⟨d, F, f, say⟩ := v.plot
  obtain ⟨m, match_m⟩ := align h pp v f say
  let r := S.interleave v.idx.J m
  have sites p z :
      (d.site (v.idx.sites (S.sites (u p))) z).bundledSite =
        (v.idx.sites (u p) (r z)).bundledSite := by
    rcases z with (i|j)|k
    · rfl
    · rfl
    · exact (congrArg (fun mk => mk.labelAtSite.toBundledSite) (match_m k p)).trans
        (congrArg Site.bundledSite ((h p).flag (m k)))
  let C p := (F p).shuffle _ r.bijective (sites p)
  have cpp : AdmissibleOpPlot C := f.shuffle _ r.bijective sites
  have layout p :
      ∃ D : CutData v.idx (A p), D.cut.toAdmissibleOp = C p ∧ (h p).term D = v.cut p := by
    refine recognize _ (v.isResolution p) _ ?_ ?_ ?_
    · exact (AdmissibleOp.shuffle_w ..).trans (say p).profile
    · intro k
      obtain ⟨z, rfl⟩ := S.fork.surjective k
      rcases z with i|b
      · exact (InputPlacement.same ((F p).shuffle_inputPlacement _ r.bijective (sites p)
              (.inl (.inl i)))).trans
          (((say p).placements _).trans ((v.isResolution p).slot i |>.trans ((h p).slot i)))
      · obtain ⟨j, rfl⟩ := m.surjective b
        apply InputPlacement.same
        exact ((F p).shuffle_inputPlacement _ r.bijective (sites p) (.inr j)).trans
          (congrArg (fun mk => asInputPlacement mk.placement) (match_m j p))
    · intro j
      exact (InputPlacement.same ((F p).shuffle_inputPlacement _ r.bijective (sites p)
            (.inl (.inr j)))).trans
        ((say p).placements _)
  choose D dc dt using layout
  have dpp : RegularOpPlot (fun p => (D p).cut) := by
    change AdmissibleOpPlot (fun p => (D p).cut.toAdmissibleOp)
    simpa only [dc] using cpp
  refine ⟨⟨v.idx, D, dpp⟩, ?_⟩
  suffices ext : ∀ (a : Index R) (p q : ∀ i, Term X True (a.sites (S.sites (u i))) (s i))
      l r f g, p = q → (⟨a, p, l, f⟩ : ResolutionFamily R x) = ⟨a, q, r, g⟩ from
    ext _ _ _ _ _ _ _ (funext dt)
  rintro _ _ _ _ _ _ _ rfl; rfl

end

variable [Finite K]

lemma Model.surjective (h : Model S A x) : Surjective (h.send (R := R)) := by
  intro v
  obtain ⟨D, e⟩ :=
    resolutionFamily_surjective (fun _ => h) (RegularOpPlot.const A) (v.const Topology.Prism.unit)
  exact ⟨D.pt Topology.Prism.unit.point, congrArg (ResolutionFamily.pt · Topology.Prism.unit.point)
      e⟩

/-! Application to intermediate layers and transport of the graphs. -/

abbrev empty (X : Labels) :
    Scheme X Empty (Empty.elim : Empty → Manifold.Collars.CollaredPiece 2) where
  B := Empty
  fin := inferInstance
  fork :=
    { toFun := Sum.elim id id
      invFun := Sum.inl
      left_inv := by rintro (e|e) <;> exact e.elim
      right_inv := fun _ => rfl }
  labelSite b := b.elim
  label b := b.elim

lemma model_nullaryWire (R : Subdivision.LocalModels) (X : Labels) (k : R.Key) :
    Model (empty X) (Subdivision.nullaryWire R k) (wire R X k) :=
  ⟨fun e => e.elim, rfl, fun e => e.elim,
      (range_eq_empty (fun e : Empty => (empty X).mark _ e)).symm⟩

lemma refine_iff (h : Model S A x) (D E : Cutting R A) :
    SubdivisionTransport.Refine (h.send D) (h.send E) ↔ Subdivision.Refine D E := by
  constructor
  · rintro ⟨l, e⟩
    choose c f using fun j : D.idx.J =>
      (model_nullaryWire R X (D.idx.key j)).surjective (l j)
    rw [← funext f] at e
    exact ⟨c, e⟩
  · rintro ⟨c, e⟩
    exact ⟨fun j => (model_nullaryWire R X _).send (c j), e⟩

section
open _root_.CategoryTheory
variable {u : P → ∀ k, WeightedTangle.Site (H k)} {s : P → WeightedTangle.Site M}
variable {A : ∀ p, RegularOp (u p) (s p)} {x : ∀ p, Term X True (S.sites (u p)) (s p)}
variable (h : ∀ p, Model S (A p) (x p))

lemma refinesFamily {D E : Subdivision.CutFamily R A} (g : Subdivision.RefinesFamily D E) :
    SubdivisionTransport.RefinesFamily (resolutionFamily h D) (resolutionFamily h E) := by
  obtain ⟨c, e⟩ := g
  exact ⟨fun j => resolutionFamily (fun _ => model_nullaryWire R X _) (c j), e⟩

lemma resolutionFamily_step {D E : Subdivision.CutFamily R A} (g : Subdivision.CutFamilyStep D E) :
    ResolutionFamilyStep (resolutionFamily h D) (resolutionFamily h E) := by
  cases g with
  | finer e => exact .finer (refinesFamily h e)
  | move c i j =>
      exact ResolutionFamilyStep.move (x := x) (resolutionFamily
          (fun z => h (Topology.Prism.left z)) c) i j

include h in
lemma locallyResolvable (g : Subdivision.Coherent R) (pp : RegularOpPlot A) :
    LocallyResolvable R x where
  exists_resolutionFamily p :=
    let ⟨v, hv, e⟩ := (g.locallyCuttable pp).exists_cutFamily p
    ⟨v, hv, fun f i => (e f i).map (resolutionFamily (fun q => h (f q)))⟩
  compare D E p := by
    obtain ⟨D, rfl⟩ := resolutionFamily_surjective h pp D
    obtain ⟨E, rfl⟩ := resolutionFamily_surjective h pp E
    obtain ⟨v, hv, e⟩ := (g.locallyCuttable pp).compare D E p
    exact ⟨v, hv, fun f i =>
      eqv_map (resolutionFamily (fun q => h (f q))) (resolutionFamily_step _) (e f i)⟩

end

open _root_.CategoryTheory
variable {C : Type} [Category.{0} C]

def diagram (h : Model S A x) (s : SubdivisionTransport.Diagram R x C) :
    Subdivision.Diagram R A C where
  val D := s.val (h.send D)
  finer e := s.finer ((refine_iff h ..).mpr e)
  triangle _ _ _ := s.triangle ..
  move D := s.move (resolutionFamily (fun _ => h) D)
  move_trans _ := s.move_trans _
  move_res D := s.move_resolution (resolutionFamily (fun _ => h) D)
  square g := s.square (refinesFamily (fun _ => h) g)

private lemma descend {α β : Type*} (f : α → β) (b : Bijective f)
    (p : β → β → Sort*) (c : ∀ x y, p (f x) (f y)) :
    ∃ d : ∀ x y, p x y, ∀ x y, d (f x) (f y) = c x y :=
  let e := Equiv.ofBijective _ b
  let s := e.prodCongr e
  let t (z : β × β) := p z.1 z.2
  let a (z : α × α) : t (s z) := c z.1 z.2
  ⟨fun x y => s.piCongrLeft t a (x, y),
    fun x y => Equiv.piCongrLeft_apply_apply t s a (x, y)⟩

lemma coherence (g : Subdivision.Coherent R) (h : Model S A x)
    (s : SubdivisionTransport.Diagram R x C) :
    Nonempty (SubdivisionTransport.Coherence s) := by
  obtain ⟨c⟩ := g.coherence (diagram h s)
  obtain ⟨cmp, hc⟩ := descend (h.send (R := R))
    ⟨h.send_injective, h.surjective⟩ (fun D E => s.val D ≅ s.val E) c.cmp
  refine ⟨cmp, ?_, ?_, ?_⟩
  · intro D E F
    obtain ⟨D, rfl⟩ := h.surjective D
    obtain ⟨E, rfl⟩ := h.surjective E
    obtain ⟨F, rfl⟩ := h.surjective F
    rw [hc, hc, hc]
    exact c.trans D E F
  · intro D E
    obtain ⟨D, rfl⟩ := h.surjective D
    obtain ⟨E, rfl⟩ := h.surjective E
    intro e
    exact (c.finer ((refine_iff h D E).mp e)).trans (hc D E).symm
  · intro P D
    obtain ⟨D, rfl⟩ := resolutionFamily_surjective (fun _ => h) (RegularOpPlot.const A) D
    exact fun p q => (c.move D p q).trans (hc ..).symm

end Present

open Present

abbrev writing (d : LabelFamily X) (L : I → Manifold.Collars.CollaredPiece 2) :
    Scheme X I (d.chambers L) where
  B := d.slot
  fin := d.fin
  fork := Equiv.refl _
  labelSite b := (d.labelAtSite b).site
  label b := (d.labelAtSite b).name

section
variable {d : LabelFamily X} {A : Presentation d t s}

def presenting (h : Represents A x) : RegularOp (d.site t) s :=
  ⟨A, h.profile ▸ x.disjointWeights⟩

lemma model (h : Represents A x) : Model (writing d L) (presenting h) x :=
  ⟨fun _ => rfl, h.profile.symm, fun i => (h.placements i).symm, h.marks.symm⟩

end

lemma coherent (g : Subdivision.Coherent R) (X : Labels) : SubdivisionTransport.Coherent R X where
  coherence := by
    intro M I L s t x C c S
    have := x.finite
    obtain ⟨_, _, h⟩ := x.rep
    exact coherence g (model h) S
  locallyResolvable := by
    intro M I L P s t x pp
    have := (x P.point).finite
    obtain ⟨d, A, f, h⟩ := pp
    exact Present.locallyResolvable (fun p => model (h p)) g f

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport
