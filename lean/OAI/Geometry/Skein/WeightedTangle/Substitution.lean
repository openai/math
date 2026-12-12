import OAI.Geometry.Skein.WeightedTangle.Terms

/-!
Substitution into terms and one-hole contexts respects their marked presentations and varies in
plots.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {X : Labels} {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M} {g g' : Prop}
  {d : LabelFamily X}

namespace Term

lemma distinct (x : Term X g t s) {i k} (h : i ≠ k) (p) :
    (x.placements i).f p ∉ range (x.placements k).f := by
  obtain ⟨_, A, a⟩ := x.rep
  rw [← a.placements, ← a.placements]
  exact A.distinct (fun e => h (Sum.inl.inj e)) _

lemma occupy (x : Term X g t s) (i p) :
    (x.placements i).f p ∉ Exterior x.placements :=
  fun m => m (mem_iUnion.mpr ⟨i, mem_range_self _⟩)

lemma orOuter (x : Term X g t s) (y : M.inside.X) :
    y ∈ Exterior x.placements ∨ ∃ i p, y = (x.placements i).f p := by
  by_cases h : y ∈ ⋃ i, range (x.placements i).f
  · obtain ⟨i, p, h⟩ := mem_iUnion.mp h
    exact .inr ⟨i, p, h.symm⟩
  exact .inl h

lemma erase (x : Term X g t s) (c i p) : x.profile c ((x.placements i).f p) = 0 := by
  obtain ⟨_, A, a⟩ := x.rep
  rw [← a.placements, ← a.profile]
  exact A.erased c (A.occupy _ _)

private def placementData (x : Term X g t s) : InteriorPlacements L M :=
  ⟨x.placements, fun _ _ h => disjoint_left.mpr (by rintro _ ⟨p, rfl⟩; exact x.distinct h p), 1⟩

variable (x : Term X g t s) (w : ∀ i, Profile (L i))

/-- Insert arbitrary input frames in the variable slots. -/
def paste : Profile M :=
  fun c => (x.placementData.glueFields (fun i => makeField (w i c) 1)
    (makeField (x.profile c) 1)).frame

lemma pasted_out (c) {y} (h : y ∈ Exterior x.placements) :
    x.paste w c y = x.profile c y :=
  congrArg Fiber.frame ((x.placementData.extendsFields _ _).2 h)

lemma pasted_read (i c) :
    pullFrame (Inner (L i)) (x.placements i).f (x.paste w c) = w i c :=
  congrArg Field.frame ((x.placementData.extendsFields _ _).1 i)

lemma paste_unique (v : Profile M)
    (out : ∀ c, EqOn (v c) (x.profile c) (Exterior x.placements))
    (read : ∀ i c, pullFrame (Inner (L i)) (x.placements i).f (v c) = w i c) :
    v = x.paste w :=
  funext fun c => GaugedPlacements.frame_unique (A := x.placementData)
    (fun i => (read i c).trans (x.pasted_read w i c).symm)
    (fun _ h => (out c h).trans (x.pasted_out w c h).symm)

lemma pasted_supp (i c p) :
    x.paste w c ((x.placements i).f p) ≠ 0 ↔ w i c p ≠ 0 :=
  ((place_here (x.placements i) p).same (congrFun (x.pasted_read w i c) p)).symm

lemma paste_empty :
    x.paste (fun _ => 0) = x.profile := by
  funext c y
  rcases x.orOuter y with r|⟨i,p,rfl⟩
  · exact x.pasted_out _ c r
  rw [x.erase]
  exact not_not.mp ((x.pasted_supp _ i c p).not.mpr (fun h => h rfl))

lemma paste_disjointWeights (h : DisjointWeights x.profile) (k : ∀ i, DisjointWeights (w i)) :
    DisjointWeights (x.paste w) := by
  intro c d y
  rcases x.orOuter y with r|⟨i,p,rfl⟩
  · rw [x.pasted_out w c r, x.pasted_out w d r]
    exact h c d _
  rw [x.pasted_supp, x.pasted_supp]; exact k i c d _

end Term

lemma Represents.paste {A : Presentation d t s} {x : Term X g t s} (h : Represents A x)
    (w : ∀ i, Profile (L i)) (v : ∀ k, Profile (d.chambers L k))
    (hw : ∀ i, v (.inl i) = w i) (hv : ∀ j, v (.inr j) = 0) :
    A.paste v = x.paste w := by
  apply x.paste_unique
  · intro c y hy
    rw [← h.profile]
    rcases A.orOuter y with r|⟨i|j,p,rfl⟩
    · exact A.pasted_out v c r
    · rw [h.placements] at hy
      exact (x.occupy _ _ hy).elim
    · rw [A.erased c (A.occupy _ _)]
      exact not_not.mp <| (A.pasted_supp v _ c p).not.mpr (by rw [hv]; exact fun e => e rfl)
  intro i c
  rw [← h.placements]
  exact (A.pasted_read ..).trans (congrFun (hw i) c)

variable {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2}
  {r : ∀ i, J i → K} {u : ∀ k, WeightedTangle.Site (R k)}

def LabelFamily.join [Finite I] (d : LabelFamily X) (c : I → LabelFamily X) : LabelFamily X :=
  ⟨d.slot ⊕ Σ i, (c i).slot, Sum.elim d.labelAtSite (fun z => (c z.1).labelAtSite z.2),
    inferInstance⟩

namespace LabelFamily
variable [Finite I] [∀ i, Finite (J i)]

abbrev packAt (d : LabelFamily X) (c : I → LabelFamily X) (J : I → Type) :
    I ⊕ d.slot → Type
  | .inl i => J i ⊕ (c i).slot
  | .inr _ => Unit

def put (d : LabelFamily X) (c : I → LabelFamily X) (r : ∀ i, J i → K) :
    ∀ j, d.packAt c J j → K ⊕ (d.join c).slot
  | .inl i, .inl a => .inl (r i a)
  | .inl i, .inr b => .inr (.inr ⟨i,b⟩)
  | .inr j, _ => .inr (.inl j)

instance (d : LabelFamily X) (c : I → LabelFamily X) (j : I ⊕ d.slot) :
    Finite (d.packAt c J j) := by
  cases j <;> unfold packAt <;> infer_instance

omit [∀ i, Finite (J i)] in
lemma put_split (d : LabelFamily X) (c : I → LabelFamily X) (hr : InputPartition r) :
    InputPartition (d.put c r) := by
  constructor
  · rintro (⟨i|j,a⟩) (⟨k|l,b⟩)
    · rcases a with a|a <;> rcases b with b|b
      · intro h
        cases hr.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨k, b⟩) (Sum.inl.inj h)
        rfl
      all_goals intro h; cases h
      rfl
    · cases a <;> intro h <;> cases h
    · cases b <;> intro h <;> cases h
    · intro h; cases h; rfl
  · rintro (k|j|⟨i,a⟩)
    · obtain ⟨⟨i, a⟩, rfl⟩ := hr.2 k
      exact ⟨⟨.inl i, .inl a⟩, rfl⟩
    · exact ⟨⟨.inr j, ()⟩, rfl⟩
    · exact ⟨⟨.inl i, .inr a⟩, rfl⟩

variable {c : I → LabelFamily X}

abbrev packedChamber (d : LabelFamily X) (c : I → LabelFamily X) (r : ∀ i, J i → K)
    (R : K → Manifold.Collars.CollaredPiece 2) : ∀ j, d.packAt c J j →
      Manifold.Collars.CollaredPiece 2
  | .inl i => (c i).chambers (fun a => R (r i a))
  | .inr j => fun _ => (d.labelAtSite j).chamber

def packSite (d : LabelFamily X) (c : I → LabelFamily X) (r : ∀ i, J i → K)
    (u : ∀ k, WeightedTangle.Site (R k)) : ∀ j a, WeightedTangle.Site (d.packedChamber c r R j a)
  | .inl i => (c i).site (fun b => u (r i b))
  | .inr j => fun _ => (d.labelAtSite j).site

def packPresentation (d : LabelFamily X) (r : ∀ i, J i → K) (u : ∀ k, WeightedTangle.Site (R k))
    (B : ∀ i, Presentation (c i) (fun a => u (r i a)) (t i)) :
    ∀ j, AdmissibleOp (d.packSite c r u j) (d.site t j)
  | .inl i => B i
  | .inr j => AdmissibleOp.var (fun _ => (d.labelAtSite j).site) ()

omit [∀ i, Finite (J i)] in
lemma pack_fit (d : LabelFamily X) (c : I → LabelFamily X) (r : ∀ i, J i → K)
    (u : ∀ k, WeightedTangle.Site (R k)) :
    ∀ j a, (d.packSite c r u j a).bundledSite =
      ((d.join c).site u (d.put c r j a)).bundledSite := by
  rintro (i|j)
  · rintro (a|b) <;> rfl
  · intro a; rfl

end LabelFamily

variable {c : I → LabelFamily X}

section
variable [Finite I] [∀ i, Finite (J i)]

def Presentation.splice (A : Presentation d t s)
    (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
    (B : ∀ i, Presentation (c i) (fun a => u (r i a)) (t i)) :
    Presentation (d.join c) u s :=
  A.join _ (d.put_split c hr) (d.packPresentation r u B) (d.pack_fit c r u)

variable (A : Presentation d t s) (hr : InputPartition r)
 (B : ∀ i, Presentation (c i) (fun a => u (r i a)) (t i))

lemma Presentation.splice_e (i) (a : J i) :
    (A.splice u hr B).placements (.inl (r i a)) =
      ((B i).placements (.inl a)).comp (A.placements (.inl i)) :=
  InputPlacement.same <| A.join_inputPlacement _ (d.put_split c hr) (d.packPresentation r u B) (d.pack_fit c r u)
    (.inl i) (.inl a)

lemma Presentation.splice_mark_in (i) (b : (c i).slot) :
    Presentation.mark (A.splice u hr B) (.inr ⟨i, b⟩) =
      (Presentation.mark (B i) b).post (A.placements (.inl i)) :=
  congrArg (Mark.mk ((c i).labelAtSite b)) <| InputPlacement.same <|
    A.join_inputPlacement _ (d.put_split c hr) (d.packPresentation r u B) (d.pack_fit c r u)
      (.inl i) (.inr b)

lemma Presentation.splice_mark_out (j : d.slot) :
    Presentation.mark (A.splice u hr B) (.inl j) = Presentation.mark A j := by
  refine congrArg (Mark.mk (d.labelAtSite j)) <| InputPlacement.same <|
    (A.join_inputPlacement _ (d.put_split c hr) (d.packPresentation r u B) (d.pack_fit c r u)
      (.inr j) ()).trans ?_
  exact congrArg asInputPlacement <| Manifold.Collars.OrientedEmbedding.ext_fun <| funext fun x =>
    congrArg (A.placements (.inr j)).f <| var_eq (t:=fun _ : Unit => (d.labelAtSite j).site) () x

variable {A B} {x : Term X g t s}
variable {y : ∀ i, Term X g (fun a => u (r i a)) (t i)}

lemma Presentation.splice_marks (hx : Represents A x) (hy : ∀ i, Represents (B i) (y i)) :
    range (Presentation.mark (A.splice u hr B)) =
      x.marks ∪ ⋃ i, (fun z => z.post (x.placements i)) '' (y i).marks := by
  ext m
  rw [← hx.marks]
  simp only [← hx.placements, ← (hy _).marks, mem_union, mem_iUnion]
  constructor
  · rintro ⟨j|⟨i,b⟩,rfl⟩
    · exact .inl ⟨_, (A.splice_mark_out hr B j).symm⟩
    · exact .inr ⟨i, _, mem_range_self b, (A.splice_mark_in hr B i b).symm⟩
  · rintro (⟨j,rfl⟩ | ⟨i,_,⟨b,rfl⟩,rfl⟩)
    · exact ⟨_, A.splice_mark_out ..⟩
    · exact ⟨_, A.splice_mark_in ..⟩

lemma Presentation.splice_w (hx : Represents A x) (hy : ∀ i, Represents (B i) (y i)) :
    (A.splice u hr B).profile = x.paste fun i => (y i).profile :=
  (A.join_w ..).trans <| hx.paste _ _ (fun i => (hy i).profile) (fun _ => rfl)

end

def reindexFamily (hr : InputPartition r) (C : K → Type*) (f : ∀ i a, C (r i a)) :
    ∀ k, C k :=
  (Equiv.ofBijective _ hr).piCongrLeft C (fun z => f z.1 z.2)

lemma reindexFamily_at (hr : InputPartition r) (C : K → Type*) (f : ∀ i a, C (r i a)) (i a) :
    reindexFamily hr C f (r i a) = f i a :=
  Equiv.piCongrLeft_apply_apply C (Equiv.ofBijective _ hr) _ ⟨i, a⟩

namespace Term

variable (x : Term X g t s) (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
  (y : ∀ i, Term X g (fun a => u (r i a)) (t i))

def splice : Term X g u s where
  profile := x.paste fun i => (y i).profile
  placements := reindexFamily hr _ fun i a => ((y i).placements a).comp (x.placements i)
  marks := x.marks ∪ ⋃ i, (fun z => z.post (x.placements i)) '' (y i).marks
  guarded h := x.paste_disjointWeights _ (x.guarded h) (fun i => (y i).guarded h)
  finite := by
    let := x.finite
    let := fun i => (y i).finite
    exact Finite.of_surjective _ hr.2
  writes := by
    let := x.finite
    let := fun i => (y i).finite
    obtain ⟨d, A, hx⟩ := x.rep
    choose c B hy using fun i => (y i).rep
    refine ⟨_, A.splice u hr B, Presentation.splice_w hr hx hy,
      Presentation.splice_marks hr hx hy, ?_⟩
    intro k
    obtain ⟨⟨i, a⟩, rfl⟩ := hr.2 k
    rw [Presentation.splice_e, reindexFamily_at, hx.placements, (hy i).placements]

lemma splice_profile : (x.splice u hr y).profile = x.paste fun i => (y i).profile := rfl

lemma splice_marks : (x.splice u hr y).marks =
    x.marks ∪ ⋃ i, (fun z => z.post (x.placements i)) '' (y i).marks := rfl

lemma splice_placements (i a) :
    (x.splice u hr y).placements (r i a) = ((y i).placements a).comp (x.placements i) :=
  reindexFamily_at hr (fun k => WeightedTangle.Placement (R k) M)
    (fun i a => ((y i).placements a).comp (x.placements i)) i a

end Term

lemma Represents.splice [Finite I] [∀ i, Finite (J i)]
    {x : Term X g t s} {A : Presentation d t s}
    {y : ∀ i, Term X g (fun a => u (r i a)) (t i)}
    {B : ∀ i, Presentation (c i) (fun a => u (r i a)) (t i)}
    (hx : Represents A x) (hy : ∀ i, Represents (B i) (y i)) (hr : InputPartition r) :
    Represents (A.splice u hr B) (x.splice u hr y) where
  profile := Presentation.splice_w hr hx hy
  marks := Presentation.splice_marks hr hx hy
  placements k := by
    obtain ⟨⟨i, a⟩, rfl⟩ := hr.2 k
    rw [Presentation.splice_e, Term.splice_placements, hx.placements, (hy i).placements]

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}

lemma AdmissibleOpPlot.splice [Finite I] [∀ i, Finite (J i)]
    {A : ∀ p, Presentation d (t p) (s p)} (a : AdmissibleOpPlot A)
    (u : P → ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
    {B : ∀ p i, Presentation (c i) (fun k => u p (r i k)) (t p i)}
    (b : ∀ i, AdmissibleOpPlot (fun p => B p i)) :
    AdmissibleOpPlot (fun p => (A p).splice (u p) hr (B p)) := by
  unfold Presentation.splice
  apply AdmissibleOpPlot.join a
  rintro (i|j)
  · exact b i
  · exact AdmissibleOpPlot.const (AdmissibleOp.var _ ())

lemma TermPlot.splice
    {x : ∀ p, Term X g (t p) (s p)} (hx : TermPlot x)
    (u : P → ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
    {y : ∀ p i, Term X g (fun k => u p (r i k)) (t p i)}
    (hy : ∀ i, TermPlot (fun p => y p i)) :
    TermPlot (fun p => (x p).splice (u p) hr (y p)) := by
  let := (x P.point).finite
  let := fun i => (y P.point i).finite
  obtain ⟨d, A, a, hx⟩ := hx
  choose c B b hy using hy
  exact ⟨_, _, AdmissibleOpPlot.splice a u hr (B := fun p i => B i p) b,
    fun p => (hx p).splice (fun i => hy i p) hr⟩

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {X : Labels} {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M} {g g' : Prop}
  {d : LabelFamily X}

lemma noneSplit (I : Type) : InputPartition (fun (_ : I) => id (α := Empty)) :=
  ⟨fun {v _} _ => v.2.elim, fun i => i.elim⟩

def Term.plug (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) : ClosedTerm X g s :=
  x.splice noSites (noneSplit I) y

lemma TermPlot.plug {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M}
    {x : ∀ p, Term X g (t p) (s p)} (hx : TermPlot x)
    {y : ∀ p i, ClosedTerm X g (t p i)} (hy : ∀ i, TermPlot (fun p => y p i)) :
    TermPlot (fun p => (x p).plug (y p)) :=
  hx.splice _ _ hy

namespace Term
variable (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i))

lemma plug_profile : (x.plug y).profile = x.paste fun i => (y i).profile := rfl

lemma plug_marks :
    (x.plug y).marks = x.marks ∪ ⋃ i, (fun z => z.post (x.placements i)) '' (y i).marks := rfl

lemma plug_disjointWeights (hx : DisjointWeights x.profile)
    (hy : ∀ i, DisjointWeights (y i).profile) :
    DisjointWeights (x.plug y).profile :=
  x.paste_disjointWeights _ hx hy

lemma mark_away (i : I) (z : Mark X (L i)) :
    z.post (x.placements i) ∉ x.marks := by
  obtain ⟨d, A, w⟩ := x.rep
  rw [← w.marks, ← w.placements]
  rcases z with ⟨b, e⟩
  rintro ⟨j, h⟩
  have n : (Sum.inr j : I ⊕ d.slot) ≠ Sum.inl i := by simp
  obtain ⟨p⟩ := (A.nondegenerateInputs (.inr j)).resolve_right (fun a => n (a.2.allEq ..))
  have hh : d.labelAtSite j = b := congrArg Mark.labelAtSite h
  subst b
  exact A.distinct n p ⟨e.f p,
    (congrArg (fun v : WeightedTangle.Placement (d.labelAtSite j).chamber M => v.f p) (Mark.same h)).symm⟩

lemma mark_sub {x x' : Term X g t s} (y y' : ∀ i, ClosedTerm X g (t i))
    (e : ∀ i, x.placements i = x'.placements i)
    (h : x.plug y = x'.plug y') :
    x.marks ⊆ x'.marks := by
  intro m hm
  have : m ∈ (x'.plug y').marks := h ▸ Or.inl hm
  rcases this with a|k
  · exact a
  obtain ⟨i, z, _, rfl⟩ := mem_iUnion.mp k
  rw [← e] at hm
  exact (x.mark_away i z hm).elim

lemma plug_ext {x x' : Term X g t s} (y y' : ∀ i, ClosedTerm X g (t i))
    (e : ∀ i, x.placements i = x'.placements i)
    (h : x.plug y = x'.plug y') :
    x = x' := by
  refine Term.ext ?_ (Subset.antisymm (mark_sub y y' e h)
    (mark_sub y' y (fun i => (e i).symm) h.symm)) e
  funext c z
  have hw := congrArg (fun v => v.profile c z) h
  simp only [plug_profile] at hw
  rcases x.orOuter z with r|⟨i,p,rfl⟩
  · rw [x.pasted_out _ c r, x'.pasted_out] at hw
    · exact hw
    · rwa [← funext e]
  rw [x.erase, e, x'.erase]

lemma plug_empty (z : ClosedTerm X g s) (y : ∀ i, ClosedTerm X g (noSites i)) :
    z.plug y = z := by
  apply ClosedTerm.ext
  · rw [plug_profile]
    exact (congrArg z.paste (funext fun i => i.elim)).trans z.paste_empty
  simp only [plug_marks, iUnion_of_empty, union_empty]

variable {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2}
  {r : ∀ i, J i → K}
variable (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
variable (a : ∀ i, Term X g (fun j => u (r i j)) (t i))

lemma splice_paste (v : ∀ k, Profile (R k)) :
    (x.splice u hr a).paste v =
      x.paste (fun i => (a i).paste fun j => v (r i j)) := by
  symm
  apply paste_unique
  · intro c z hz
    rw [splice_profile]
    rcases x.orOuter z with h|⟨i,p,rfl⟩
    · rw [x.pasted_out _ _ h, x.pasted_out _ _ h]
    have hy : p ∈ Exterior (a i).placements := by
      intro hy
      obtain ⟨j, q, rfl⟩ := mem_iUnion.mp hy
      apply hz
      exact mem_iUnion.mpr ⟨r i j, q, by rw [splice_placements]; rfl⟩
    apply (place_here (x.placements i) p).cancel.mp
    rw [x.pasted_read, x.pasted_read]
    exact (a i).pasted_out _ _ hy
  · intro k c
    obtain ⟨⟨i, j⟩, rfl⟩ := hr.2 k
    rw [splice_placements]
    funext q
    refine ((place_here ((a i).placements j) q).smoothAt.pullFrame_comp
      (place_here (x.placements i) _).smoothAt _).symm.trans ?_
    rw [x.pasted_read]
    exact congrFun ((a i).pasted_read _ _ _) q

lemma plug_splice (b : ∀ k, ClosedTerm X g (u k)) :
    (x.splice u hr a).plug b =
      x.plug (fun i => (a i).plug fun j => b (r i j)) := by
  apply ClosedTerm.ext
  · exact x.splice_paste u hr a _
  rw [plug_marks, plug_marks, splice_marks]
  simp only [plug_marks, image_union, image_iUnion, image_image,
    iUnion_union_distrib, ← union_assoc]
  congr 1
  rw [← hr.2.iUnion_comp, iUnion_sigma]
  simp only [splice_placements]
  rfl

end Term

namespace Context

def fill {t : WeightedTangle.Site N} (A : Context X g t s) (x : ClosedTerm X g t) :
    ClosedTerm X g s :=
  A.plug (fun _ => x)

end Context

namespace Context
variable {t : WeightedTangle.Site N} (A : Context X g t s)

lemma fill_id (x : ClosedTerm X g s) :
    (Context.id X s).fill x = x := by
  let I := Context.id X (g := g) s
  apply ClosedTerm.ext
  · funext c
    have h := I.pasted_read (fun _ => x.profile) () c
    unfold I at h
    rw [Context.id_e] at h
    exact (pullFrame_id _).symm.trans h

  have he (i : Unit) :
      (Context.id X (g := g) s).placements i = Manifold.Collars.OrientedEmbedding.refl _ := id_e ..
  simp only [fill, Term.plug_marks, he, iUnion_const]
  exact (empty_union _).trans (image_id _)

lemma test {A B : Context X g t s} (x y : ClosedTerm X g t)
    (e : A.placements () = B.placements ()) (h : A.fill x = B.fill y) :
    A = B :=
  Term.plug_ext _ _ (fun _ => e) h

lemma fill_disjointWeights (x : ClosedTerm X g t) (a : DisjointWeights A.profile)
    (h : DisjointWeights x.profile) :
    DisjointWeights (A.fill x).profile :=
  Term.plug_disjointWeights A _ a (fun _ => h)

lemma unitSplit (I : Type) : InputPartition (fun (_ : Unit) => _root_.id (α := I)) :=
  ⟨by rintro ⟨_,a⟩ ⟨_,b⟩ e; change a = b at e; cases e; rfl,
   fun i => ⟨⟨(), i⟩, rfl⟩⟩

variable {u : ∀ i, WeightedTangle.Site (L i)}

def onTerm (x : Term X g u t) : Term X g u s :=
  A.splice u (unitSplit I) (fun _ => x)

lemma onTerm_e (x : Term X g u t) (i) :
    (A.onTerm x).placements i = (x.placements i).comp (A.placements ()) :=
  Term.splice_placements A u (unitSplit I) _ () i

lemma plug_onTerm (x : Term X g u t) (y : ∀ i, ClosedTerm X g (u i)) :
    (A.onTerm x).plug y = A.fill (x.plug y) :=
  Term.plug_splice A u (unitSplit I) _ _

variable {R : Manifold.Collars.CollaredPiece 2} {v : WeightedTangle.Site R}

def pre (B : Context X g v t) : Context X g v s :=
  A.onTerm B

lemma pre_e (B : Context X g v t) :
    (A.pre B).placements () = (B.placements ()).comp (A.placements ()) :=
  A.onTerm_e B ()

lemma fill_pre (B : Context X g v t) (x : ClosedTerm X g v) :
    (A.pre B).fill x = A.fill (B.fill x) :=
  A.plug_onTerm B (fun _ => x)

end Context

lemma TermPlot.fill {t : P → WeightedTangle.Site N} {s : P → WeightedTangle.Site M}
    {A : ∀ p, Context X g (t p) (s p)} (a : TermPlot A)
    {x : ∀ p, ClosedTerm X g (t p)} (b : TermPlot x) :
    TermPlot (fun p => (A p).fill (x p)) :=
  a.plug fun _ => b

lemma TermPlot.pre {t : P → WeightedTangle.Site N} {s : P → WeightedTangle.Site M}
    {R : Manifold.Collars.CollaredPiece 2} {u : P → WeightedTangle.Site R}
    {A : ∀ p, Context X g (t p) (s p)} (a : TermPlot A)
    {B : ∀ p, Context X g (u p) (t p)} (b : TermPlot B) :
    TermPlot (fun p => (A p).pre (B p)) :=
  a.splice _ _ (fun _ => b)

lemma ClosedTermPlot.reflag {s : P → WeightedTangle.Site M}
    (L : Empty → Manifold.Collars.CollaredPiece 2)
    (t : P → ∀ i, WeightedTangle.Site (L i)) {x : ∀ p, ClosedTerm X g (s p)} (h : TermPlot x) :
    ∃ y : ∀ p, Term X g (t p) (s p), TermPlot y ∧ ∀ p z, (y p).plug z = x p := by
  cases (show L = Empty.elim from funext fun e => e.elim)
  cases (show t = fun _ => noSites from funext fun _ => funext fun e => e.elim)
  exact ⟨x, h, fun p z => Term.plug_empty (x p) z⟩

def PartialSubstitution (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i))
    (i : I) (A : Context X g (t i) s) : Prop :=
  A.placements () = x.placements i ∧
    ∀ z : ∀ j, ClosedTerm X g (t j), (∀ j, j ≠ i → z j = y j) →
     A.fill (z i) = x.plug z

lemma TermPlot.drills {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} (h : TermPlot x)
    {y : ∀ p i, ClosedTerm X g (t p i)} (a : ∀ i, TermPlot (fun p => y p i))
    (i : I) :
    ∃ A : ∀ p, Context X g (t p i) (s p), TermPlot A ∧ ∀ p, PartialSubstitution (x p) (y p) i
      (A p) := by
  classical
  let u (p : P) (_ : Unit) := t p i
  have part (j : I) : ∃ (J : Type) (q : ∀ p, Term X g (fun _ : J => u p ()) (t p j)),
      TermPlot q ∧ (∀ p (z : ∀ k, ClosedTerm X g (t p k)), (∀ k, k ≠ i → z k = y p k) →
        (q p).plug (fun _ => z i) = z j)
      ∧ ∀ p, (j ≠ i ∧ IsEmpty J ∨ j = i ∧
         Subsingleton J ∧ ∃ b : J, asInputPlacement ((q p).placements b) = asInputPlacement (Manifold.Collars.OrientedEmbedding.refl _)) := by
    by_cases e : j = i
    · subst j
      refine ⟨Unit, fun p => Context.id X (t p i), TermPlot.id X (h.dom i),
        fun p z _ => Context.fill_id (z i), ?_⟩
      exact fun p => .inr ⟨rfl, inferInstance, (), congrArg asInputPlacement (Context.id_e _ _)⟩
    obtain ⟨q, b, f⟩ := ClosedTermPlot.reflag _ (fun p _ => u p ()) (a j)
    exact ⟨Empty, q, b, fun p z m => (f p _).trans (m j e).symm,
      fun _ => .inl ⟨e, inferInstance⟩⟩
  choose J q b f k using part
  have some (p : P) := ((k i p).resolve_left (fun z => z.1 rfl)).2
  have hr : InputPartition (fun j (_ : J j) => ()) := by
    constructor
    · have which (j) (v : J j) : j = i :=
        ((k j P.point).resolve_left (fun w => w.2.false v)).1
      rintro ⟨j, v⟩ ⟨l, w⟩ _
      cases which j v
      cases which l w
      cases (some P.point).1.allEq v w
      rfl
    · exact fun _ => ⟨⟨i, (some P.point).2.choose⟩, rfl⟩
  refine ⟨_, h.splice u hr (y := fun p i => q i p) b, fun p => ⟨?_, fun z m => ?_⟩⟩
  · obtain ⟨v, e⟩ := (some p).2
    exact (Term.splice_placements _ _ hr _ i v).trans <| by rw [InputPlacement.same e]; rfl
  exact (Term.plug_splice ..).trans <| congrArg (x p).plug (funext fun j => f j p z m)

namespace Term
variable (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) (i : I)

lemma partialSubstitutions : ∃ A, PartialSubstitution x y i A :=
  let ⟨_, _, f⟩ :=
    (TermPlot.const x (P := Topology.Prism.unit)).drills (y := fun _ => y) (fun j => .const (y j)) i
  ⟨_, f Topology.Prism.unit.point⟩

def partialSubstitution : Context X g (t i) s := (x.partialSubstitutions y i).choose

lemma partialSubstitution_placements : (x.partialSubstitution y i).placements () = x.placements i :=
  (x.partialSubstitutions y i).choose_spec.1

lemma fill_partialSubstitution_at (z : ∀ i, ClosedTerm X g (t i)) (m : ∀ j, j ≠ i → z j = y j) :
    (x.partialSubstitution y i).fill (z i) = x.plug z :=
  (x.partialSubstitutions y i).choose_spec.2 z m

lemma fill_partialSubstitution : (x.partialSubstitution y i).fill (y i) = x.plug y :=
  x.fill_partialSubstitution_at y i y (fun _ _ => rfl)

lemma test_partialSubstitution (A : Context X g (t i) s) (e : A.placements () = x.placements i)
    (f : A.fill (y i) = x.plug y) :
    A = x.partialSubstitution y i :=
  Context.test _ _ (e.trans (x.partialSubstitution_placements y i).symm)
    (f.trans (x.fill_partialSubstitution y i).symm)

lemma partialSubstitution_eq (z : ∀ j, ClosedTerm X g (t j)) (m : ∀ j, j ≠ i → z j = y j) :
    x.partialSubstitution y i = x.partialSubstitution z i :=
  x.test_partialSubstitution z i _ (x.partialSubstitution_placements y i)
    (x.fill_partialSubstitution_at y i z m)

lemma partialSubstitution_allowCollisions :
    (x.partialSubstitution y i).allowCollisions = x.allowCollisions.partialSubstitution
      (fun j => (y j).allowCollisions) i :=
  test_partialSubstitution _ _ _ _ (x.partialSubstitution_placements _ _)
    (congrArg allowCollisions (x.fill_partialSubstitution _ _))

end Term

lemma TermPlot.partialSubstitution {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} (h : TermPlot x)
    {y : ∀ p i, ClosedTerm X g (t p i)} (b : ∀ i, TermPlot (fun p => y p i)) (i : I) :
    TermPlot (fun p => (x p).partialSubstitution (y p) i) := by
  obtain ⟨A, a, d⟩ := h.drills b i
  rwa [← funext fun p => Term.test_partialSubstitution _ _ _ _ (d p).1 ((d p).2 _ (fun _ _ => rfl))]

end

end OAI.Geometry.Skein.WeightedTangle
