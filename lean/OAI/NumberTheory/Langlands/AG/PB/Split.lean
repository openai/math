module

public import OAI.NumberTheory.Langlands.AG.PB.Twist
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.CycleAPI
import OAI.NumberTheory.Langlands.AG.ChowPush
import OAI.NumberTheory.Langlands.LocalBasis
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-!
# Splitting via surjectivity on cycles

To show injectivity of A pullback along a proper map, it suffices that the
push on homology is surjective on a cofinal system of tests. To that end it
suffices that we can lift locally. Apply this to projective bundles, using
tests by schemes coming from the Chow model assumption.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space

namespace PB

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] {X Y : Space k}

section
variable [CycleAPI k] [Good Y] {f : X ⟶ Y}

/-- Push surjectivity criterion. -/
lemma push_surj_of_dim (hf : BProper f)
    (h : ∀ y : Y.Pt, ∃ x : X.Pt, ptMap f x = y ∧ iDim x ≤ iDim y) :
    Function.Surjective (push f) := by
  have := hf.rep (.id_horiz f)
  intro b
  change b ∈ LinearMap.range (push f)
  induction b using ch_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ h h' => exact Submodule.add_mem _ h h'
  | smul _ _ h => exact Submodule.smul_mem _ _ h
  | cl y =>
    obtain ⟨x,rfl,hx⟩ := h y
    have he := (CycleAPI.ptMap_le f x).antisymm hx
    refine ⟨(pushWeight f x)⁻¹ • cl X x, ?_⟩
    rw [map_smul, push_cl hf, inv_smul_smul₀ (pushWeight_pos hf he).ne']

lemma push_surj_of_local [Orientation k] [FlatBasic k] (hf : BProper f)
    (h : ∀ y : Y.Pt, ∃ (U : Space k) (a : U ⟶ X),
      OpenImm (a ≫ f) ∧ y ∈ Set.range (ptMap (a ≫ f))) :
    Function.Surjective (push f) := by
  have := hf.rep (.id_horiz f)
  apply push_surj_of_dim hf
  intro y
  obtain ⟨U,a,ha,t,rfl⟩ := h y
  have := ha.bsmooth.rep (.id_horiz _)
  refine ⟨ptMap a t, (ptMap_comp _ _ _).symm, (CycleAPI.ptMap_le a t).trans ?_⟩
  exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (dimCl_le_of_inducing ha.pt.isInducing t)
    (dimCl_ne_top_of_dim (CycleAPI.dim_finite Y) _))

end

variable [ChowModelAPI k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

include p in
lemma pull_inj {f : X ⟶ Y} (hf : BProper f)
    (h : ∀ (T : Space k) [IsScheme T] [Good T] (u : T ⟶ Y),
      ∃ (V : Space k) (a : V ⟶ X) (b : V ⟶ T), IsPullback a b f u ∧
        Function.Surjective (push b)) :
    Function.Injective (A.pull f) := by
  intro α β he
  apply A.ext
  intro S _ v x
  obtain ⟨T,_,m,hm⟩ := good_model p S
  have e := bequiv_of_model hm
  obtain ⟨x,rfl⟩ := (e.bijective (.id_horiz m)).2 x
  obtain ⟨V,a,b,s,hb⟩ := h (T.perfection p) (m ≫ v)
  obtain ⟨x,rfl⟩ := hb x
  have := hf.rep s
  rw [A.cap_push e.proper, A.cap_push e.proper, A.cap_push (hf.base s),
    A.cap_push (hf.base s), ← s.w, ← A.cap_pull, he, A.cap_pull]

variable [Orientation k] [FlatBasic k] [CycleAPI k] [GrassChowAPI k]

include p in
lemma split : Split k := by
  intro X E n he
  apply pull_inj p (grass_proper he.isBundle 1)
  intro T _ _ u
  refine ⟨_,_,_,Grass.isPullback u _ _,push_surj_of_local
    (grass_proper (he.pull _).isBundle 1) ?_⟩
  intro t
  obtain ⟨R,x,hx,ht,⟨b⟩⟩ := (he.pull u).exists_chart_basis t
  let q := b.coord 0
  have hq : Function.Surjective q := by
    intro r
    exact ⟨r • b 0, by simp [q]⟩
  let y : Grass ((QC.pull u).obj E) 1 R :=
    ⟨x,q.ker,(HasRank.self R).equiv (q.quotKerEquivOfSurjective hq).symm⟩
  refine ⟨_,ofPoint y,?_⟩
  rw [ofPoint_comp, range_ptMap_ofPoint]
  exact ⟨hx,ht⟩

end PB
end OAI.NumberTheory.Langlands.AG
