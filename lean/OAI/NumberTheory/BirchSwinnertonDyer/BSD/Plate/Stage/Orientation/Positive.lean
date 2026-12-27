module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Orientation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Orientation lemmas for push

We induce compatible orientations on arbitrary open subspaces.
Localize at regular fibres and fibre charts.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
open _root_.Topology Topology Filter TopologicalSpace

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Stage X} {B : Stage Y} {C : Stage Z}
variable {o : A.Orientation} {p : B.Orientation} {q : C.Orientation}
variable {f : X → Y} {g : Y → Z} {n : ℕ}

theorem Preserves.isLocalHomeomorph (hf : o.Preserves p f) :
    IsLocalHomeomorph f := by
  refine LocalHomeo.isLocalHomeomorph fun x => ?_
  obtain ⟨_, h⟩ := (hf x).localIso
  exact ⟨_, h.homeo⟩

theorem Preserves.dim_eq (hf : o.Preserves p f) (x) : A.dim x = B.dim (f x) :=
  (hf x).dim_eq

theorem Preserves.pure_dim (hf : o.Preserves p f) (d : ∀ y, B.dim y = n) (x) :
    A.dim x = n := (hf.dim_eq x).trans (d _)

theorem preserves_cancel {x : X} (hf : ContinuousAt f x)
    (hg : p.PreservesAt q g (f x)) (h : o.PreservesAt q (g ∘ f) x) :
    o.PreservesAt p f x := by
  obtain ⟨u,hu⟩ := hg.localIso
  exact (h.trans (hg.symm hu)).congr (hf.eventually hu.left)

theorem exists_on_open (p : B.Orientation) (hf : IsOpenEmbedding f) :
    ∃ (A : Stage X) (o : A.Orientation), o.Preserves p f := by
  have := B.t2
  have := B.secondCountable
  have := hf.isEmbedding.t2Space
  have := hf.isEmbedding.secondCountableTopology
  exact ⟨_, _, p.preserves_lift hf.isLocalHomeomorph⟩

variable {V U : Type} [TopologicalSpace V] [TopologicalSpace U]
  {i : V → X} {j : U → Y} {r : V → U}

/-- Choose induced positive orientations over an open patch
where a map preserves orientation. -/
theorem square_open (sq : TopPB i r f j) (oj : IsOpenEmbedding j)
    (hf : ∀ v, o.PreservesAt p f (i v)) :
    ∃ (S : Stage V) (T : Stage U) (s : S.Orientation) (t : T.Orientation),
      s.Preserves o i ∧ t.Preserves p j ∧ s.Preserves t r := by
  obtain ⟨S,s,si⟩ := exists_on_open o (sq.isOpenEmbedding_fst oj)
  obtain ⟨T,t,tj⟩ := exists_on_open p oj
  refine ⟨S,T,s,t,si,tj,fun v =>
    preserves_cancel sq.continuous_snd.continuousAt (tj _) ?_⟩
  rw [show j ∘ r = f ∘ i from (funext sq.w).symm]
  exact (si v).trans (hf v)

/-- Around a regular value shrink so all values are regular. -/
theorem regular_patch (hf : IsProperMap f) {y : Y}
    (h : ∀ x, f x = y → o.PreservesAt p f x) :
    ∃ S : Set Y, y ∈ S ∧ IsOpen S ∧ PreconnectedSpace S ∧
      ∀ x, f x ∈ S → o.PreservesAt p f x := by
  let D := {x | o.PreservesAt p f x}
  have op : IsOpen D := isOpen_iff_mem_nhds.mpr fun _ hx =>
    PreservesAt.eventually hx
  have good : y ∈ (f '' Dᶜ)ᶜ := by
    rintro ⟨x,n,e⟩; exact n (h x e)
  have := B.openLC
  obtain ⟨S,⟨hy,os,c⟩,sub⟩ := (OpenLC.basis y).mem_iff.mp
    ((hf.isClosedMap Dᶜ op.isClosed_compl).isOpen_compl.mem_nhds good)
  have : Nonempty S := ⟨⟨y,hy⟩⟩
  exact ⟨S,hy,os,inferInstance,fun x hx => by_contra fun n => sub hx ⟨x,n,rfl⟩⟩

theorem Preserves.open_embedding (hf : o.Preserves p f) (inj : Function.Injective f) :
    IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.isLocalHomeomorph.continuous inj
    hf.isLocalHomeomorph.isOpenMap

/-- Contractible patch with both maps embeddings. -/
theorem Preserves.patch (hf : o.Preserves p f) (x : X) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ContractibleSpace D)
      (T : Stage D) (t : T.Orientation) (k : D → X) (u : D),
      k u = x ∧ t.Preserves o k ∧ IsOpenEmbedding k ∧ IsOpenEmbedding (f ∘ k) := by
  have := A.openLC
  obtain ⟨W,ow,xw,inj⟩ := hf.isLocalHomeomorph.isLocallyInjective x
  obtain ⟨S,⟨hx,os,c⟩,sub⟩ := (OpenLC.basis x).mem_iff.mp (ow.mem_nhds xw)
  obtain ⟨T,t,ht⟩ := exists_on_open o os.isOpenEmbedding_subtypeVal
  refine ⟨S, _, c, T, t, _, ⟨x,hx⟩, rfl, ht, os.isOpenEmbedding_subtypeVal,
    (ht.trans hf).open_embedding ?_⟩
  exact fun _ _ h => Subtype.ext (inj (sub (Subtype.property _)) (sub (Subtype.property _)) h)

/-- Shrink a fibre chart until the base is contractible and the maps
are embeddings. -/
theorem fibre_patch {π : Z → Y} {W : Type} [TopologicalSpace W]
    {F : Stage W} {r : F.Orientation} {g : X × W → Z}
    (hf : o.Preserves p f) (hg : (o.prod r).Preserves q g)
    (bij : ∀ a, Set.BijOn (fun b => g (a,b)) Set.univ (π ⁻¹' {f a})) (x : X) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ContractibleSpace D)
      (T : Stage D) (t : T.Orientation)
      (i : D → Y) (j : D × W → Z) (u : D),
      i u = f x ∧ (∀ b, j (u,b) = g (x,b)) ∧
      t.Preserves p i ∧ (t.prod r).Preserves q j ∧
      IsOpenEmbedding i ∧ IsOpenEmbedding j ∧
      (∀ a, π (j a) = i a.1) ∧ π ⁻¹' Set.range i ⊆ Set.range j := by
  obtain ⟨D,tD,c,T,t,k,u,rfl,hk,_,oi⟩ := hf.patch x
  have pj := (hk.prod (preserves_id r)).trans hg
  have w (a b) : π (g (k a,b)) = f (k a) := (bij _).mapsTo (Set.mem_univ b)
  refine ⟨D,tD,c,T,t,_, _,u,rfl,fun _ => rfl,hk.trans hf,pj,
    oi,pj.open_embedding ?_, fun _ => w _ _, ?_⟩
  · rintro ⟨a,b⟩ ⟨a',b'⟩ e
    have : a = a' := oi.injective
      ((w a b).symm.trans ((congrArg π e).trans (w a' b')))
    subst a'
    exact Prod.ext rfl ((bij _).injOn (Set.mem_univ _) (Set.mem_univ _) e)
  · rintro z ⟨a,h⟩
    obtain ⟨b,-,e⟩ := (bij (k a)).surjOn (show z ∈ π ⁻¹' {f (k a)} from h.symm)
    exact ⟨(a,b),e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
