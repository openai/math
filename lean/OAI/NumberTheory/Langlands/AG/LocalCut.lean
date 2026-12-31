module

public import OAI.NumberTheory.Langlands.AG.LocalPos
public import OAI.NumberTheory.Langlands.AG.LineCut
import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Local positivity: through a line Euler cut
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cy

open Space

variable {k : Type} [Field k] {X : Space k}

lemma mem_carrier_iff (x : X.Pt) (z : Cy X) :
    x ∈ carrier z ↔ ∃ p ≤ x, z p ≠ 0 := by
  simp [carrier, pt_le_iff, and_comm]

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [LineCutAPI k]
  [Good X] {E : QC X} (he : E.HasRank 1) (s : E.Sec) {n : ℤ}
  (x : s.zeros.space.Pt) (hd : ∀ p ≤ x, iDim p ≤ n)

include he hd

omit [LineCutAPI k] in
private lemma zeros_dim (p : X.Pt) (hp : p ≤ ptMap s.zeros.ι x) (h : p ∈ s.zeroSet) :
    iDim p ≤ n := by
  obtain ⟨y,rfl⟩ := h
  have hi := s.zeros_proper he
  have := hi.rep.source
  rw [hi.iDim]
  refine hd _ ?_
  exact hi.embedding.specializes_iff.mp hp

lemma dim_cut (p : X.Pt) (hp : p ≤ ptMap s.zeros.ι x) : iDim p ≤ n + 1 := by
  by_cases h : p ∈ s.zeroSet
  · exact (zeros_dim he s x hd p hp h).trans (by omega)
  · have : ptMap s.zeros.ι x ∈ carrier (eCut s (gen p)) := by
      rw [(LineCutAPI.positive he h).2]
      exact ⟨pt_le_iff.mp hp, x, rfl⟩
    obtain ⟨q,hq,hne⟩ := (mem_carrier_iff ..).mp this
    have hq' := Finsupp.mem_support_iff.mpr hne
    have := mem_graded.mp (eCut_graded he s (gen_mem_graded.mpr rfl)) q hq'
    have := zeros_dim he s x hd q hq
      (carrier_eCut he s _ (supported_carrier _ hq')).2
    omega

lemma local_cut {z : Cy X} (hg : z ∈ graded X (n + 1))
    (hz : z.NonnegAt (ptMap s.zeros.ι x)) :
    (cut (euler s) z).NonnegAt x ∧
    (x ∈ carrier (cut (euler s) z) ↔ ptMap s.zeros.ι x ∈ carrier z) := by
  classical
  let y := ptMap s.zeros.ι x
  let r : Cy X := z.filter (· ≤ y)
  have hr (p : X.Pt) : r p = if p ≤ y then z p else 0 := rfl
  have hrn : 0 ≤ r := fun p => by rw [hr]; split; exact hz p ‹_›; exact le_rfl
  have hreg : Regular s r := by
    intro p hp h
    replace hp := Finsupp.mem_support_iff.mp hp
    rw [hr] at hp
    split at hp
    · have := mem_graded.mp hg p (Finsupp.mem_support_iff.mpr hp)
      have := zeros_dim he s x hd p ‹_› h
      omega
    · exact hp rfl
  have hi := s.zeros_proper he
  have := hi.rep.source
  have heq (p : s.zeros.space.Pt) (hp : p ≤ x) :
      cut (euler s) z p = cut (euler s) r p := by
    by_contra h
    have : x ∈ carrier (cut (euler s) (z - r)) := by
      rw [mem_carrier_iff, map_sub]
      exact ⟨p,hp,sub_ne_zero.mpr h⟩
    have : y ∈ carrier (z - r) := carrier_cut _ _ this
    obtain ⟨q,hq,hne⟩ := (mem_carrier_iff ..).mp this
    exact hne (by rw [Finsupp.sub_apply,hr,ite_eq_left hq,sub_self])
  constructor
  · intro p hp
    rw [heq p hp]
    have h : 0 ≤ push s.zeros.ι (cut (euler s) r) (ptMap s.zeros.ι p) :=
      eCut_nonneg he hreg hrn _
    rwa [push_apply (mono_pt_injective _),
      mul_nonneg_iff_of_pos_left (pushWeight_pos hi (hi.iDim p))] at h
  · refine ⟨fun h => carrier_cut _ _ h, fun h => ?_⟩
    obtain ⟨p,hp,hne⟩ := (mem_carrier_iff ..).mp h
    have : y ∈ carrier (eCut s r) := by
      rw [carrier_eCut_eq he hreg hrn]
      refine ⟨(mem_carrier_iff ..).mpr ⟨p,hp,?_⟩, x, rfl⟩
      rwa [hr,ite_eq_left hp]
    obtain ⟨q,hq,hqx⟩ := carrier_push hi (cut (euler s) r) this
    obtain rfl : q = x := mono_pt_injective _ hqx
    obtain ⟨p,hp,hne⟩ := (mem_carrier_iff ..).mp hq
    exact (mem_carrier_iff ..).mpr ⟨p,hp,by rwa [heq p hp]⟩

end Cy

open Cy Space QC.Sec

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (Space.pt k)] {X Y : Space k} {n : ℕ}

private lemma local_fundamental_flat_aux [Good Y] [FlatBasic k] {f : X ⟶ Y} {d e : ℕ}
    (hf : BFlat f d) (hy : BFlat (toPt Y) e) :
    fundamental X = (flatOp f).eval (fundamental Y) := by
  rw [fundamental, fundamental, ← flatOp_thenAs hy hf (Subsingleton.elim _ (toPt _)),
    Op.thenAs_eval _ _ _ hf.rep]

variable [FlatAPI k] [TotalChowAPI k] [ChowPointAPI k]
  [CycleAPI k] [LineCutAPI k] [LocalDegreeAPI k]

lemma PosOver.total {y : Space.pt k ⟶ Y}
    (h : PosOver n y) (hy : BSmooth (toPt Y) n)
    {E : QC Y} (he : E.HasRank 1) :
    PosOver (n+1) (y ≫ toTotal (0 : E.Sec)) := by
  have ht : BSmooth (toPt E.total) (1+n) := he.bsmooth.comp hy
  have := hy.rep.source
  have := ht.rep.source
  have ea : (zeroEuler E).eval (fundamental E.total) = fundamental Y := by
    rw [local_fundamental_flat_aux he.bsmooth.flat hy.flat, ← Op.thenAs_eval _ _ (toTotal_proj _),
      then_zeroEuler he, Op.unit_eval]
    exact .of_good _
  intro X _ f x hxy hi
  let g := f ≫ E.totalProj
  let F := (QC.pull g).obj E
  let s : F.Sec := E.taut.pull f
  have hh : F.HasRank 1 := he.pull _
  have := (s.zeros_proper hh).rep.source
  have a := QC.isPullback_total g E
  have b : IsPullback g (toTotal (0 : F.Sec)) (toTotal (0 : E.Sec)) (QC.totalPull g E) :=
    .of_bot (.id_vert g) rfl a
  have p : IsPullback (s.zeros.ι ≫ g) s.zeros.ι (toTotal (0 : E.Sec)) f :=
    s.zeros_pb.paste_horiz b
  have eb : (zeroEuler E).base p = euler s := by
    have eb := he.bsmooth.strong.divide_base
      (he.bsmooth.rep.of_section (toTotal_proj 0)) (toTotal_proj 0)
      a b (toTotal_proj 0) (.id_vert g) (Op.unit Y)
    rw [flatOp_base he.bsmooth.flat, Op.unit_base] at eb
    have eb : (zeroEuler E).base b = zeroEuler F := eb
    rw [euler, ← eb, Op.base_base]
    rfl
  let x' := p.flip.lift x y hxy
  have ex : x' ≫ s.zeros.ι = x := p.flip.lift_fst ..
  have hi' : IsolatedAt (s.zeros.ι ≫ g) x' :=
    (LocalDegreeAPI.isolated_base p.flip x').mpr (by rwa [ex])
  obtain ⟨hd,h'⟩ := h _ x' (p.flip.lift_snd ..) hi'
  have ed (z : Cy X) :
      localDegree (s.zeros.ι ≫ g) x'
          (classMap _ (cut (euler s) z)) (fundamental _) =
        localDegree f x (classMap _ z) (fundamental _) := by
    have l := localDegree_base (n := n) p.flip hi' (classMap X z)
      ht.duality (zeroEuler E) (by rw [ea]; exact hy.duality)
    rw [ea,ex, ← Op.base_eval,eb] at l
    rwa [classMap_cut]
  have ept : ptMap s.zeros.ι (bpt x') = bpt x := by rw [← bpt_comp,ex]
  rw [Nat.cast_add,Nat.cast_one,← ept]
  refine ⟨dim_cut hh s _ hd, ?_⟩
  intro z hg hz
  obtain ⟨hc,he⟩ := local_cut hh s _ hd hg hz
  rw [← ed]
  have hm : cut (euler s) z ∈ graded _ n := by
    simpa using cut_graded (euler_degree hh s) hg
  exact ⟨(h' _ hm hc).1, (h' _ hm hc).2.trans he⟩

omit [CycleAPI k] [LineCutAPI k] [TotalChowAPI k] in
lemma PosOver.of_open {i : X ⟶ Y} (hi : OpenImm i)
    (hy : BSmooth (toPt Y) n)
    {x : Space.pt k ⟶ X} (h : PosOver n (x ≫ i)) : PosOver n x := by
  have hx : BSmooth (toPt X) (0+n) := hi.bsmooth.comp hy
  have := hy.rep.source
  have := hx.rep.source
  intro Z _ f z ez hf
  have hi' : IsolatedAt i (z ≫ f) :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ h => hi.injective h⟩
  obtain ⟨hd,h⟩ := h _ z (by rw [← Category.assoc, ez]) (hf.comp hi')
  refine ⟨hd, ?_⟩
  intro a hg ha
  have eq : localDegree i (z ≫ f) (fundamental _) (fundamental _) = 1 := by
    rw [local_fundamental_flat_aux hi.bsmooth.flat hy.flat, localDegree_open hi _ hy.duality]
  specialize h a hg ha
  rwa [localDegree_comp hf hi' _ hx.duality hy.duality, eq, mul_one] at h

end OAI.NumberTheory.Langlands.AG
