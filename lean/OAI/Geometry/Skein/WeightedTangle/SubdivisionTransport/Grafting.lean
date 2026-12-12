import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.Resolutions

/-!
Resolutions of an operation and its inputs graft together to resolve the substituted term and its
marks.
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

open Subdivision (Index)
open Subdivision.Mark (post)

abbrev clusterIndex (fin : Finite I) (a : I → Index R) : Index R :=
  letI := fin
  ⟨Σ i, (a i).J, inferInstance, fun p => (a p.1).key p.2⟩

lemma clusterSplit (a : I → Index R) : InputPartition (Sigma.mk (β := fun i => (a i).J)) :=
  bijective_id

namespace Grafting
variable (x : Term X True t s) {y : ∀ i, ClosedTerm X True (t i)}
variable (q : ∀ i, Resolution R (y i))

abbrev index := clusterIndex x.finite (fun i => (q i).idx)

def arcContext : Term X True (arcSites (index x q)) s :=
  x.splice _ (clusterSplit (fun i => (q i).idx)) (fun i => (q i).arcContext)

lemma close :
    (arcContext x q).plug (fun j => wire R X ((index x q).key j)) = x.plug y :=
  (x.plug_splice ..).trans (congrArg x.plug <| funext fun i => (q i).plug_arcContext_wire)

lemma hasFiniteFibers (h : x.HasFiniteFibers True) : (arcContext x q).HasFiniteFibers True :=
  h.splice (fun i => (q i).hasFiniteFibers_arcContext)

end Grafting

namespace Resolution
variable {y : ∀ i, ClosedTerm X True (t i)}
variable (h : x.HasFiniteFibers True) (q : ∀ i, Resolution R (y i))

def graft (h : x.HasFiniteFibers True) (q : ∀ i, Resolution R (y i)) : Resolution R (x.plug y) :=
  ofArcContext _ _ (Grafting.hasFiniteFibers x q h) (Grafting.close x q)

lemma graft_arcContext :
    (graft h q).arcContext =
      x.splice (arcSites (Grafting.index x q))
        (clusterSplit (fun i => (q i).idx)) (fun i => (q i).arcContext) :=
  ofArcContext_arcContext ..

lemma graft_substituteArcs (z : (graft h q).Inserts) :
    (graft h q).substituteArcs z =
      x.plug (fun i => (q i).substituteArcs (fun j => z ⟨i, j⟩)) := by
  rw [← plug_arcContext, graft_arcContext]
  exact (x.plug_splice ..).trans (congrArg x.plug <| funext fun i => (q i).plug_arcContext _)

lemma graft_resolvedTerm (d : Arcs R X) :
    (graft h q).resolvedTerm d = x.plug (fun i => (q i).resolvedTerm d) :=
  graft_substituteArcs ..

lemma graft_spot (i) (j) :
    (graft h q).spot ⟨i, j⟩ = ((q i).spot j).comp (x.placements i) := by
  rw [← arcContext_e, graft_arcContext, Term.splice_placements, arcContext_e]

lemma graft_mark (i) (j) :
    (graft h q).mark ⟨i, j⟩ = post (x.placements i) ((q i).mark j) :=
  congrArg (Sigma.mk _) (graft_spot h q i j)

lemma graft_marks :
    (graft h q).marks = ⋃ i, post (x.placements i) '' (q i).marks := by
  ext
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨i, _, mem_range_self j, (graft_mark h q i j).symm⟩
  · rintro ⟨i, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨i, j⟩, graft_mark ..⟩

end Resolution

def ResolutionFamily.graft {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M}
    {x : ∀ p, Term X True (t p) (s p)} (pp : TermPlot x) (h : ∀ p, (x p).HasFiniteFibers True)
    {y : ∀ p i, ClosedTerm X True (t p i)} (q : ∀ i, ResolutionFamily R (fun p => y p i)) :
    ResolutionFamily R (fun p => (x p).plug (y p)) :=
  let a := fun i => (q i).idx
  let c := clusterIndex (x P.point).finite a
  ResolutionFamily.ofArcContext c (fun p => Grafting.arcContext (x p) (fun i => (q i).pt p))
    (pp.splice (fun _ => arcSites c) (clusterSplit a) (fun i => (q i).plot_arcContext))
    (fun p => Grafting.hasFiniteFibers _ _ (h p)) (fun _ => Grafting.close ..)

namespace Children

def idx (c : Index R) (a : I → Index R) : I ⊕ c.J → Index R :=
  sumElim a (fun j => oneIndex R (c.key j))

abbrev closedTerm (c : Index R) (y : ∀ i, ClosedTerm X True (t i)) :
    ∀ k, ClosedTerm X True (c.sites t k) :=
  sumElim y (fun j => wire R X (c.key j))

def cut (c : Index R) {y : ∀ i, ClosedTerm X True (t i)} (q : ∀ i, Resolution R (y i)) :
    ∀ k, Term X True ((idx c (fun i => (q i).idx) k).sites noSites) (c.sites t k) :=
  sumElim (fun i => (q i).cut) (fun j => (Resolution.unit R X (c.key j)).cut)

end Children

namespace Resolution
variable {y : ∀ i, ClosedTerm X True (t i)} (r : Resolution R x) (q : ∀ i, Resolution R (y i))

def child (k) : Resolution R (Children.closedTerm r.idx y k) where
  idx := Children.idx r.idx (fun i => (q i).idx) k
  cut := Children.cut r.idx q k
  isResolution := by
    cases k with
    | inl i => exact (q i).isResolution
    | inr j => exact (unit R X (r.idx.key j)).isResolution

def plug : Resolution R (x.plug y) :=
  (graft r.hasFiniteFibers (r.child q)).rename (r.close y)

lemma plug_resolvedTerm_eq (d : Arcs R X) :
    (r.plug q).resolvedTerm d = (r.resolvedTerm d).plug (fun i => (q i).resolvedTerm d) := by
  rw [r.plug_resolvedTerm]
  refine (graft_resolvedTerm r.hasFiniteFibers (r.child q) d).trans
    (congrArg r.cut.plug (funext ?_))
  rintro (i|j)
  · rfl
  · exact unit_resolvedTerm ..

lemma plug_mark_left (i : I) (j) :
    (r.plug q).mark ⟨.inl i, j⟩ = post (x.placements i) ((q i).mark j) := by
  rw [← r.slot]
  exact graft_mark r.hasFiniteFibers (r.child q) (.inl i) j

lemma plug_mark_right (j : r.idx.J) : (r.plug q).mark ⟨.inr j, ()⟩ = r.mark j :=
  (graft_mark r.hasFiniteFibers (r.child q) (.inr j) ()).trans
    (congrArg (post (r.spot j)) (unit_mark R X (r.idx.key j)))

lemma plug_marks :
    (r.plug q).marks = r.marks ∪ ⋃ i, post (x.placements i) '' (q i).marks := by
  ext
  rw [mem_union, mem_iUnion]
  constructor
  · rintro ⟨⟨i|j,a⟩,rfl⟩
    · exact .inr ⟨i, _, mem_range_self _, (r.plug_mark_left q i a).symm⟩
    · exact .inl ⟨j, (r.plug_mark_right q j).symm⟩
  · rintro (⟨j,rfl⟩|⟨i,_,⟨a,rfl⟩,rfl⟩)
    · exact ⟨⟨.inr j, ()⟩, plug_mark_right ..⟩
    · exact ⟨⟨.inl i, a⟩, plug_mark_left ..⟩

end Resolution

namespace ResolutionFamily
variable {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M}
  {x : ∀ p, Term X True (t p) (s p)}
variable {y : ∀ p i, ClosedTerm X True (t p i)}
variable (r : ResolutionFamily R x) (q : ∀ i, ResolutionFamily R (fun p => y p i))

def child (k) : ResolutionFamily R (fun p => Children.closedTerm r.idx (y p) k) where
  idx := Children.idx r.idx (fun i => (q i).idx) k
  cut p := ((r.pt p).child (fun i => (q i).pt p) k).cut
  isResolution p := ((r.pt p).child (fun i => (q i).pt p) k).isResolution
  plot := by
    cases k with
    | inl i => exact (q i).plot
    | inr j => exact TermPlot.const (Resolution.unit R X (r.idx.key j)).cut

def plug : ResolutionFamily R (fun p => (x p).plug (y p)) :=
  (graft r.plot (fun p => (r.pt p).hasFiniteFibers) (r.child q)).rename
    (fun p => (r.pt p).close (y p))

end ResolutionFamily

namespace Resolution
variable {r v : Resolution R x}

lemma match_marks (h : r.marks = v.marks) :
    ∃ b : r.idx.J ≃ v.idx.J, ∀ j, v.mark (b j) = r.mark j := by
  choose b e using fun j => show r.mark j ∈ v.marks by rw [← h]; exact mem_range_self _
  have hb : Bijective b := by
    constructor
    · intro j k hj
      apply r.marks_inj
      rw [← e, ← e, hj]
    · intro k
      have : v.mark k ∈ r.marks := by rw [h]; exact mem_range_self _
      obtain ⟨j, hj⟩ := this
      exact ⟨j, v.marks_inj ((e j).trans hj)⟩
  exact ⟨Equiv.ofBijective b hb, e⟩

lemma substituteArcs_congr (h : r.marks = v.marks)
    (z : ∀ m : Subdivision.Mark R M, ClosedTerm X True (R.site m.1)) :
    r.substituteArcs (fun j => z (r.mark j)) = v.substituteArcs (fun j => z (v.mark j)) := by
  obtain ⟨b, e⟩ := match_marks h
  let f := (Equiv.refl I).sumCongr b
  have sites (k) : (r.idx.sites t k).bundledSite = (v.idx.sites t (f k)).bundledSite := by
    cases k with
    | inl => rfl
    | inr j => exact congrArg (fun m => (R.site m.1).bundledSite) (e j).symm
  have cut : v.cut = renameInputs r.cut _ f.bijective sites := by
    let y := fun i => ClosedTerm.movingContext X (t i)
    let w : ∀ k, ClosedTerm X True (v.idx.sites t k) :=
      sumElim y (fun j => wire R X (v.idx.key j))
    refine Term.plug_ext w w ?_ ?_
    · intro i
      obtain ⟨k, rfl⟩ := f.surjective i
      apply InputPlacement.same
      rw [inputPlacement_renameInputs]
      cases k with
      | inl i => exact congrArg asInputPlacement ((v.slot i).trans (r.slot i).symm)
      | inr j => exact congrArg (fun m => asInputPlacement m.2) (e j)
    · refine (v.close y).trans ?_
      rw [← r.close]
      symm
      refine plug_renameInputs _ _ f.bijective _ _ _ ?_
      rintro (i|j)
      · rfl
      · exact congrArg (fun m => box (wire R X m.1)) (e j)
  symm
  refine test (fun i => by rw [substituteArcs_e, substituteArcs_e]) (fun y => ?_)
  rw [plug_substituteArcs, plug_substituteArcs, cut]
  refine plug_renameInputs _ _ f.bijective _ _ _ ?_
  rintro (i|j)
  · rfl
  · exact congrArg (fun m => box (z m)) (e j)

lemma resolvedTerm_congr (h : r.marks = v.marks) (d : Arcs R X) :
    r.resolvedTerm d = v.resolvedTerm d :=
  substituteArcs_congr h (fun m => d m.1)

end Resolution

namespace LocalResolution
variable {K : Type} {H : K → Manifold.Collars.CollaredPiece 2} {u : ∀ k, WeightedTangle.Site (H k)}
  {a : WeightedTangle.Site N}

structure ResolutionPiece (R : Subdivision.LocalModels) (X : Labels)
    (u : ∀ k, WeightedTangle.Site (H k)) (a : WeightedTangle.Site N) where
  J : Type
  gradedObject : J → K
  idx : Index R
  cut : Term X True (idx.sites (fun j => u (gradedObject j))) a

abbrev Piece (R : Subdivision.LocalModels) (X : Labels) (u : ∀ k, WeightedTangle.Site (H k))
    (a : WeightedTangle.Site N) :=
  Arcs R X → (∀ k, ClosedTerm X True (u k)) → ClosedTerm X True a

def ResolutionPiece.mark (t : ResolutionPiece R X u a) (j : t.idx.J) : Subdivision.Mark R N :=
  ⟨_, t.cut.placements (.inr j)⟩

structure Correct (t : ResolutionPiece R X u a) (v : Arcs R X → Term X True u s)
    (e : WeightedTangle.Placement N M) (U : Set K) (p : Piece R X u a)
    (B : Set (Subdivision.Mark R N)) : Prop where
  hasFiniteFibers : t.cut.HasFiniteFibers True
  inj : Injective t.gradedObject
  image : range t.gradedObject = U
  slot d j : (v d).placements (t.gradedObject j) = (t.cut.placements (.inl j)).comp e
  plug d y :
    t.cut.plug (sumElim (fun j => y (t.gradedObject j)) (fun j => d (t.idx.key j))) = p d y
  marks : range t.mark = B

def HasResolutionPiece (v : Arcs R X → Term X True u s)
    (e : WeightedTangle.Placement N M) (U : Set K) (p : Piece R X u a)
    (B : Set (Subdivision.Mark R N)) :=
  ∃ t, Correct t v e U p B

section
variable {v : Arcs R X → Term X True u s} {e : WeightedTangle.Placement N M}
variable {U : Set K} {p : Piece R X u a}

lemma HasResolutionPiece.closed {x : ClosedTerm X True a} (r : Resolution R x)
    (hU : U = ∅) (hp : ∀ d y, p d y = r.resolvedTerm d) :
    HasResolutionPiece v e U p r.marks := by
  let b : Empty → K := Empty.elim
  have sites : ∀ j, (r.idx.sites noSites j).bundledSite =
      (r.idx.sites (fun j => u (b j)) j).bundledSite := by
    rintro (j|_)
    · exact j.elim
    · rfl
  let t : ResolutionPiece R X u a :=
    ⟨Empty, b, r.idx, renameInputs r.cut _ bijective_id sites⟩
  refine ⟨t, hasFiniteFibers_renameInputs (hb := bijective_id) r.hasFiniteFibers,
      fun {i} => Empty.elim i,
    (range_eq_empty b).trans hU.symm, fun _ i => Empty.elim i,
    fun d y => ?_, ?_⟩
  · rw [hp, ← Term.plug_empty (r.resolvedTerm d) (fun i => i.elim), Resolution.plug_resolvedTerm]
    refine plug_renameInputs r.cut _ bijective_id sites _ _ ?_
    rintro (i|j)
    · exact i.elim
    · rfl
  · have : t.mark = r.mark :=
      funext fun j => congrArg (Sigma.mk _)
        (InputPlacement.same (inputPlacement_renameInputs r.cut _ bijective_id sites (.inr j)))
    exact congrArg range this

lemma HasResolutionPiece.one (k : K) {x : Context X True (u k) a} (r : Resolution R x)
    (hU : U = {k}) (hs : ∀ d, (v d).placements k = (x.placements ()).comp e)
    (hp : ∀ d y, p d y = Context.fill (r.resolvedTerm d) (y k)) :
    HasResolutionPiece v e U p r.marks :=
  ⟨⟨Unit, fun _ => k, r.idx, r.cut⟩, r.hasFiniteFibers, fun _ _ _ => rfl,
    (show range (fun _ : Unit => k) = _ from range_const).trans hU.symm,
    fun d _ => (hs d).trans (congrArg (·.comp e) (r.slot ()).symm),
    fun d y => ((hp d y).trans (r.plug_resolvedTerm d (fun _ => y k))).symm,
    rfl⟩

lemma HasResolutionPiece.gradedObject (k : K) {e : WeightedTangle.Placement (H k) M}
    {p : Piece R X u (u k)}
    (hU : U = {k}) (hs : ∀ d, (v d).placements k = e)
    (hp : ∀ d y, p d y = y k) :
    HasResolutionPiece v e U p ∅ := by
  have f : (Context.id X (g := True) (u k)).HasFiniteFibers True := Term.HasFiniteFibers.id
  rw [← Resolution.nil_marks R f]
  refine HasResolutionPiece.one k _ hU (fun d => ?_) (fun d y => ?_)
  · rw [Context.id_e]; exact hs d
  · rw [hp, Resolution.nil_resolvedTerm, Context.fill_id]

end

def Solves (v : Arcs R X → Term X True u s) (B : Set (Subdivision.Mark R M)) :=
  ∃ r : Resolution R (v (wire R X)), r.marks = B ∧ ∀ d, r.resolvedTerm d = v d

lemma Solves.for_term {v : Arcs R X → Term X True u s} {y : Term X True u s}
    {B : Set (Subdivision.Mark R M)}
    (h : Solves v B) (e : v (wire R X) = y) :
    ∃ r : Resolution R y, r.marks = B ∧ ∀ d, r.resolvedTerm d = v d := by
  rw [← e]
  exact h

lemma assemble (x : Term X True t s) (hx : x.HasFiniteFibers True)
    (v : Arcs R X → Term X True u s)
    (alloc : K → I) (p : ∀ i, Piece R X u (t i)) (B : ∀ i, Set (Subdivision.Mark R (L i)))
    (tiles : ∀ i, HasResolutionPiece v (x.placements i) {k | alloc k = i} (p i) (B i))
    (use_p : ∀ d y, (v d).plug y = x.plug (fun i => p i d y)) :
    Solves v (⋃ i, post (x.placements i) '' (B i)) := by
  choose c ht using tiles
  have alloc_port i j : alloc ((c i).gradedObject j) = i :=
    (ht i).image.subset (mem_range_self j)
  have all_port k : ∃ i j, (c i).gradedObject j = k :=
    ⟨alloc k, (ht _).image.symm.subset (show alloc k = _ from rfl)⟩
  let a := clusterIndex x.finite (fun i => (c i).idx)
  let route i : (c i).J ⊕ (c i).idx.J → K ⊕ a.J :=
    Sum.map (c i).gradedObject (fun j => ⟨i, j⟩)
  have split : InputPartition route := by
    constructor
    · rintro ⟨i,j|j⟩ ⟨i',j'|j'⟩ h
      · have e : (c i).gradedObject j = (c i').gradedObject j' := Sum.inl.inj h
        have : i = i' := (alloc_port i j).symm.trans ((congrArg alloc e).trans (alloc_port i' j'))
        subst i'
        cases (ht i).inj e; rfl
      · cases h
      · cases h
      · cases h; rfl
    · rintro (k|⟨i,j⟩)
      · obtain ⟨i, j, rfl⟩ := all_port k
        exact ⟨⟨i, .inl j⟩, rfl⟩
      · exact ⟨⟨i, .inr j⟩, rfl⟩
  have sites (i) : ∀ w, ((c i).idx.sites (fun j => u ((c i).gradedObject j)) w).bundledSite =
      (a.sites u (route i w)).bundledSite := by
    rintro (j|j) <;> rfl
  let child i := renameInputs (c i).cut (fun w => a.sites u (route i w)) bijective_id (sites i)
  let cut := x.splice (a.sites u) split child
  have peg i w :
      asInputPlacement (cut.placements (route i w)) = asInputPlacement (((c i).cut.placements w).comp (x.placements i)) :=
    (congrArg asInputPlacement (x.splice_placements _ split child i w)).trans <|
      congrArg (InputPlacement.post · (x.placements i))
        (inputPlacement_renameInputs (c i).cut (fun w => a.sites u (route i w)) bijective_id (sites i) w)
  have slot (d) (k) : cut.placements (.inl k) = (v d).placements k := by
    obtain ⟨i, j, rfl⟩ := all_port k
    rw [(ht i).slot]
    exact InputPlacement.same (peg i (.inl j))
  have close (d : Arcs R X) (y) :
      cut.plug (sumElim y (fun j => d (a.key j))) = (v d).plug y := by
    rw [use_p]
    refine (x.plug_splice ..).trans (congrArg x.plug (funext fun i => ?_))
    rw [← (ht i).plug]
    refine plug_renameInputs _ _ bijective_id (sites i) _ _ ?_
    rintro (j|j) <;> rfl
  have firm : cut.HasFiniteFibers True :=
    hx.splice fun i => hasFiniteFibers_renameInputs (hb := bijective_id) (ht i).hasFiniteFibers
  let r : Resolution R (v (wire R X)) := ⟨a, cut, firm, slot _, close _⟩
  have mark (i) (j) :
      r.mark ⟨i, j⟩ = post (x.placements i) ((c i).mark j) :=
    congrArg (Sigma.mk _) <| InputPlacement.same (peg i (.inr j))
  refine ⟨r, ?_, fun d => test ?_ ?_⟩
  · ext
    simp only [mem_iUnion, ← (ht _).marks]
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨i, _, mem_range_self _, (mark i j).symm⟩
    · rintro ⟨i, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨i, j⟩, mark i j⟩
  · intro k
    exact (r.resolvedTerm_e d k).trans ((r.slot k).symm.trans (slot d k))
  · intro y
    exact (r.plug_resolvedTerm d y).trans (close d y)

lemma adhere (r : Resolution R x) (l : r.Layers)
    (v : Arcs R X → Term X True u s)
    (alloc : K → I) (p : ∀ i, Piece R X u (t i)) (B : ∀ i, Set (Subdivision.Mark R (L i)))
    (tiles : ∀ i, HasResolutionPiece v (x.placements i) {k | alloc k = i} (p i) (B i))
    (plug : ∀ d y, (v d).plug y =
      (r.substituteArcs (fun j => (l j).resolvedTerm d)).plug (fun i => p i d y)) :
    Solves v ((⋃ j, post (r.spot j) '' (l j).marks) ∪ ⋃ i, post (x.placements i) '' B i) := by
  let p' : ∀ i, Piece R X u (r.idx.sites t i) :=
    sumElim p (fun j d _ => (l j).resolvedTerm d)
  let B' : ∀ i, Set (Subdivision.Mark R (r.idx.chamber L i)) :=
    sumElim B (fun j => (l j).marks)
  have board : (⋃ i, post (r.cut.placements i) '' B' i) =
      (⋃ j, post (r.spot j) '' (l j).marks) ∪ ⋃ i, post (x.placements i) '' B i := by
    rw [iUnion_sum, union_comm]
    simp only [r.slot]
    rfl
  rw [← board]
  apply assemble r.cut r.hasFiniteFibers v (fun k => .inl (alloc k)) p' B'
  · rintro (i|j)
    · simp only [r.slot, Sum.inl.injEq]
      exact tiles i
    · exact HasResolutionPiece.closed (l j) (by simp) (fun _ _ => rfl)
  · intro d y
    rw [plug, Resolution.plug_substituteArcs]
    exact congrArg r.cut.plug (funext (by rintro (i|j) <;> rfl))

lemma adhere_unit (r : Resolution R x)
    (v : Arcs R X → Term X True u s)
    (alloc : K → I) (p : ∀ i, Piece R X u (t i)) (B : ∀ i, Set (Subdivision.Mark R (L i)))
    (tiles : ∀ i, HasResolutionPiece v (x.placements i) {k | alloc k = i} (p i) (B i))
    (plug : ∀ d y, (v d).plug y = (r.resolvedTerm d).plug (fun i => p i d y)) :
    Solves v (r.marks ∪ ⋃ i, post (x.placements i) '' B i) := by
  have board : (⋃ j, post (r.spot j) '' (Resolution.unit R X (r.idx.key j)).marks) = r.marks := by
    ext
    simp only [Resolution.unit_marks, image_singleton, mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨j, e⟩ => ⟨j, e.symm⟩, fun ⟨j, e⟩ => ⟨j, e.symm⟩⟩
  rw [← board]
  apply adhere r _ v alloc p B tiles
  simp only [Resolution.unit_resolvedTerm]
  exact plug

end LocalResolution

namespace Resolution
open LocalResolution

lemma layerable (r : Resolution R x) (l : r.Layers) :
    ∃ v : Resolution R x, r.Becomes l v ∧
    ∀ d, v.resolvedTerm d = r.substituteArcs (fun j => (l j).resolvedTerm d) := by
  let w d := r.substituteArcs (fun j => (l j).resolvedTerm d)
  have wire_eq : w (wire R X) = x := by
    simp only [w, resolvedTerm_wire]
    exact r.resolvedTerm_wire
  have sol : Solves w ((⋃ j, post (r.spot j) '' (l j).marks) ∪
      ⋃ i, post (x.placements i) '' ∅) :=
    adhere r l w id (fun i _ y => y i) _ (fun i =>
      HasResolutionPiece.gradedObject i (by rfl) (fun _ => r.substituteArcs_e _ i) (fun _ _ => rfl))
      (fun _ _ => rfl)
  simp only [image_empty, iUnion_empty, union_empty] at sol
  exact sol.for_term wire_eq

lemma Becomes.resolvedTerm {r : Resolution R x} {l : r.Layers} {v : Resolution R x}
    (h : r.Becomes l v) (d : Arcs R X) :
    v.resolvedTerm d = r.substituteArcs (fun j => (l j).resolvedTerm d) := by
  obtain ⟨_, hb, hs⟩ := r.layerable l
  exact (resolvedTerm_congr (h.trans hb.symm) d).trans (hs d)

section
variable {W : Manifold.Collars.CollaredPiece 2} {u : WeightedTangle.Site W}
  {t : WeightedTangle.Site N}
variable {x : Context X True t s} {y : Context X True u t} (r : Resolution R x) (q : Resolution R y)

lemma pre_exists :
    ∃ v : Resolution R (x.pre y), v.marks = r.marks ∪ post (x.placements ()) '' q.marks ∧
    ∀ d, v.resolvedTerm d = Context.pre (r.resolvedTerm d) (q.resolvedTerm d) := by
  let w d := Context.pre (r.resolvedTerm d) (q.resolvedTerm d)
  have sol : Solves w (r.marks ∪ ⋃ _ : Unit, post (x.placements ()) '' q.marks) := by
    refine adhere_unit r w id (fun _ d z => Context.fill (q.resolvedTerm d) (z ()))
      (fun _ => q.marks) (fun _ => ?_) (fun d z => Context.fill_pre _ _ (z ()))
    refine HasResolutionPiece.one (u := fun _ : Unit => u) () q (by rfl) (fun d => ?_)
      (fun _ _ => rfl)
    unfold w
    rw [Context.pre_e, resolvedTerm_e, resolvedTerm_e]
  rw [iUnion_const] at sol
  exact sol.for_term (by simp only [w, resolvedTerm_wire])

def pre : Resolution R (x.pre y) := (pre_exists r q).choose

lemma pre_marks : (r.pre q).marks = r.marks ∪ post (x.placements ()) '' q.marks :=
  (pre_exists r q).choose_spec.1

lemma pre_resolvedTerm (d : Arcs R X) :
    (r.pre q).resolvedTerm d = Context.pre (r.resolvedTerm d) (q.resolvedTerm d) :=
  (pre_exists r q).choose_spec.2 d

end

variable {y : ∀ i, ClosedTerm X True (t i)} (r : Resolution R x) (q : ∀ i, Resolution R (y i))
  (i : I)

lemma partialSubstitution_exists :
    ∃ v : Resolution R (x.partialSubstitution y i),
    v.marks = r.marks ∪ (⋃ k, ⋃ (_ : k ≠ i), post (x.placements k) '' (q k).marks) ∧
    ∀ d, v.resolvedTerm d = (r.resolvedTerm d).partialSubstitution (fun k => (q k).resolvedTerm d)
      i := by
  classical
  let a d k := (q k).resolvedTerm d
  let w d := (r.resolvedTerm d).partialSubstitution (a d) i
  let B k := ⋃ (_ : k ≠ i), (q k).marks
  let p : ∀ k, Piece R X (fun _ : Unit => t i) (t k) :=
    fun k d z => Function.update (a d) i (z ()) k
  have sol : Solves w (r.marks ∪ ⋃ k, post (x.placements k) '' B k) := by
    apply adhere_unit r w (fun _ => i) p B
    · intro k
      by_cases h : k = i
      · subst k
        rw [show B i = ∅ by simp [B]]
        refine HasResolutionPiece.gradedObject () ?_ ?_ ?_
        · ext; simp
        · exact fun d => ((r.resolvedTerm d).partialSubstitution_placements ..).trans
            (r.resolvedTerm_e d i)
        · exact fun _ _ => Function.update_self ..
      · rw [show B k = (q k).marks by simp [B, h]]
        exact HasResolutionPiece.closed (q k) (by simp [Ne.symm h])
          (fun _ _ => Function.update_of_ne h ..)
    · intro d z
      let z' := Function.update (a d) i (z ())
      have hi : z' i = z () := Function.update_self ..
      change Context.fill (w d) (z ()) = (r.resolvedTerm d).plug z'
      rw [← hi]
      exact (r.resolvedTerm d).fill_partialSubstitution_at (a d) i z'
        (fun _ h => Function.update_of_ne h ..)
  simp only [B, image_iUnion] at sol
  exact sol.for_term (by simp only [w, a, resolvedTerm_wire])

def partialSubstitution : Resolution R (x.partialSubstitution y i) :=
  (partialSubstitution_exists r q i).choose

lemma partialSubstitution_marks : (r.partialSubstitution q i).marks =
    r.marks ∪ (⋃ k, ⋃ (_ : k ≠ i), post (x.placements k) '' (q k).marks) :=
  (partialSubstitution_exists r q i).choose_spec.1

lemma partialSubstitution_resolvedTerm (d : Arcs R X) :
    (r.partialSubstitution q i).resolvedTerm d = (r.resolvedTerm d).partialSubstitution
      (fun k => (q k).resolvedTerm d) i :=
  (partialSubstitution_exists r q i).choose_spec.2 d

end Resolution

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport
