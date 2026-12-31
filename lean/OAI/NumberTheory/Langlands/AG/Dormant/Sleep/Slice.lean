module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Clad
public import OAI.NumberTheory.Langlands.HasRankExact

/-!
# A stamp on the haze slices as a pd-1 perfect module
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space Mesh

variable {k : Type} [Field k]
variable {X Y : Room k} {A B : CommAlgCat.{0} k}

open Function TensorProduct

variable (s : EStamp X.gd) (L : ELine X.gd)

lemma times_bij (x : X.space A) (b : ∀ p, point x p ∉ s.supp) :
    Bijective ((times s L.sheaf).hom.appL x) := by
  have i : s.ideal.val x = ⊤ := by
    by_contra h
    obtain ⟨m,a,h⟩ := Ideal.exists_le_maximal _ h
    have z : point x ⟨m,a.isPrime⟩ ∈ s.ideal.good := not_not.mp (b _)
    exact z h
  obtain ⟨w,c⟩ : ∃ w, s.e.hom.app x w = (1 : A) := by
    change (1 : A) ∈ s.ideal.val x
    rw [i]; trivial
  have surj : Surjective ((times s L.sheaf).hom.appL x) := by
    intro v
    refine ⟨v ⊗ₜ[A] w,?_⟩
    change s.e.hom.app x w • v = v
    rw [c,one_smul]
  exact ⟨((L.mul s.L).isLine x).injective_of_surjective (L.isLine x) surj,surj⟩

variable {s L} {M : EQC X.gd} {d : Set X.space.Pt}

lemma slice_zero (e : Slice M L s) (x : X.space A) (b : ∀ p, point x p ∉ s.supp) :
    Subsingleton (M.val.obj x) := by
  obtain ⟨g,e⟩ := e
  have z (v) := (e.exact x v).mpr ((times_bij s L x b).2 v)
  refine ⟨?_⟩
  intro a b
  obtain ⟨_,rfl⟩ := e.onto x a
  obtain ⟨_,rfl⟩ := e.onto x b
  rw [z,z]

variable [AtlasInput k] [ChartedAPI k] [ChartedExtra k]

lemma times_inj (hd : X.Haze d) (hs : s.supp ⊆ d)
    (y : X.space A) (a : Flat (ofPoint y)) :
    Injective ((times s L.sheaf).hom.app y) := by
  obtain ⟨_,x,hx⟩ := moon X.floor.chart
  let f := (times s L.sheaf).hom
  refine inj_test (f := f) hx ?_ a
  change Injective (f.appL x)
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine zero_of_residue_map (hx.dense (X.thin hd)) hx.reduced
    ((L.mul s.L).isLine.isBundle x) v (fun p hp => ?_)
  have b (q) : point (X.space.map (toResidue p) x) q ∉ s.supp := by
    rw [point_map,primeMap_toResidue]
    exact fun c => hp (hs c)
  apply (times_bij s L _ b).1
  exact (f.naturality ..).trans (by change L.sheaf.val.mapL _ _ (f.appL x v) = _; rw [hv,map_zero,map_zero])

lemma slice_clad (h : s.supp ⊆ X.cap) (hd : X.Haze d) (hs : s.supp ⊆ d)
    (e : Slice M L s) : Clad X M := by
  have n {A} (x : X.space A) (a : Flat (ofPoint x)) :
      PerfLength A 1 (M.val.obj x) :=
    let ⟨_,p⟩ := e
    PerfLength.one_iff.mpr ⟨_,_,_,_,_,_,_,_,
      seq ⟨p,fun _ => times_inj hd hs⟩ x a,
      (L.mul s.L).isLine.isBundle x,L.isLine.isBundle x⟩
  obtain ⟨_,x,hx⟩ := moon X.floor.chart
  refine ⟨⟨fp_test _ hx.surj (n x hx.flat).finitePresentation,?_⟩,fun _ => n,d,hd,?_⟩
  · intro A fld y p b
    let := fld.toField
    apply slice_zero e
    intro q
    rw [Subsingleton.elim q p]
    exact fun c => b (h c)
  · intro A y b
    have := slice_zero e y (fun p c => b p (hs c))
    constructor <;> infer_instance

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
