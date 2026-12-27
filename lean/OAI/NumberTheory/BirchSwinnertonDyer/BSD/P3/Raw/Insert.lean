module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {n : Node} {live : Set ℝ}
variable {J : Finset ℝ} (e : Insertion (n.Ok live) J)

lemma corner_face (s : Subsets J) :
    (e.stars.obj s).val.face = e.base.face ∪ s.val :=
  e.base.put_face e.w s.val

lemma corner_inc (s : Subsets J) : e.base.face ⊆ (e.stars.obj s).val.face := by
  rw [corner_face]; exact Finset.subset_union_left

lemma trim_corner (t : ℝ → ShardTint n) (s : Subsets J) :
    Trim t s.val (e.stars.obj s).val (e.base.put (fun i => (t i).trim (e.w i)) s.val) where
  face := by rw [Aster.put_face, corner_face]
  root := rfl
  leaf i hi := ⟨by rw [corner_face]; exact Finset.mem_union_right _ hi,
    ne_of_mem_of_not_mem (s.property hi)
      (Finset.disjoint_left.mp e.disjoint e.base.root_mem)⟩
  yes i hi := by
    change _ = (t i).trim ((e.base.put e.w s.val).wind i)
    simp only [Aster.put_wind, _root_.ite_eq_left hi]
  no i hi := by
    change _ = (e.base.put e.w s.val).wind i
    simp only [Aster.put_wind, _root_.ite_eq_right hi]

def trimInsertion (t : ℝ → ShardTint n) : Insertion (n.Ok live) J where
  base := e.base
  w i := (t i).trim (e.w i)
  disjoint := e.disjoint
  good s h := (trim_corner e t ⟨s,h⟩).ok (e.good s h)

lemma trimInsertion_all : trimInsertion e (fun _ => .all n) = e := by
  simp only [trimInsertion, ShardTint.all_trim]

namespace Transport

variable (X : Transport n)

/-- A base summand whose fate in a growing face is determined by
individual colour tests at new vertices. -/
structure Shard (B : Finset ℝ) (r : ℝ) where
  d : Paint → (X.A ⟶ X.A)
  label : n.Label B d
  idem (x) : d x ≫ d x = d x
  t : ℝ → ShardTint n
  lives (s : Finset ℝ) : Disjoint B s → ∀ x,
    (∀ i ∈ s, (t i).ok (x i * (x r)⁻¹)) →
    X.turn (B ∪ s) r r x ≫ d x = d x
  dies (s : Finset ℝ) : Disjoint B s → ∀ x,
    (d x ≫ X.turn (B ∪ s) r r x ≠ 0) → ∀ i ∈ s, (t i).ok (x i * (x r)⁻¹)

end Transport
end BSD.P3.Raw
end
end

noncomputable section
namespace BSD.P3.Raw.Transport
open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

lemma descNat {I C : Type*} [Category* I] [Category* C]
    {A B D : I ⥤ C} (p : A ⟶ B) (u : A ⟶ D) (hp : ∀ i, Epi (p.app i))
    (h : ∀ i, ∃ f, p.app i ≫ f = u.app i) :
    ∃ f, p ≫ f = u := by
  choose f hf using h
  refine ⟨⟨f, fun i j a => ?_⟩, ?_⟩
  · rw [← cancel_epi (p.app i), ← p.naturality_assoc, hf, ← Category.assoc, hf, u.naturality]
  · ext i; exact hf i

variable {C : Type*} [Category* C] [Abelian C]
  {n : Node} {live : Set ℝ} {J : Finset ℝ}
  (X : Transport n) (P : Venue live C n) (e : Insertion (n.Ok live) J)

abbrev plain := e.diagram (P.plain X.A)
abbrev sector := e.diagram (X.system P)

def p : plain X P e ⟶ sector X P e where
  app _ := (X.split P _).π
  naturality _ _ f := (X.π_map_fixed P (e.stars.map f) rfl).symm

instance (s : Subsets J) : Epi ((p X P e).app s) :=
  inferInstanceAs <| Epi (X.split P _).π

def piece (d : Paint → (X.A ⟶ X.A)) (h : n.Label e.base.face d) :
    plain X P e ⟶ plain X P e where
  app _ := P.act _ d
  naturality s _ f := (P.act_res (leOfHom (e.stars.map f))
    (h.mono le_rfl (corner_inc e s))).symm

def q (t : ℝ → ShardTint n) : plain X P e ⟶ plain X P (trimInsertion e t) where
  app s := P.res (show e.stars.obj s ≤ (trimInsertion e t).stars.obj s from
    (trim_corner e t s).le) X.A
  naturality _ _ f := (P.res_comp (leOfHom (e.stars.map f)) _ _).trans
    (P.res_comp _ (leOfHom ((trimInsertion e t).stars.map f)) _).symm

namespace Shard

variable (k : X.Shard e.base.face e.base.root)

abbrev u := piece X P e k.d k.label

lemma u_idem : u X P e k ≫ u X P e k = u X P e k := by
  ext s
  have h := k.label.mono le_rfl (corner_inc e s)
  exact (P.act_comp _ h h).trans (P.act_eq _ k.idem)

abbrev b (s : Subsets J) := (trimInsertion e k.t).stars.obj s

lemma trim (s : Subsets J) : Trim k.t s.val (e.stars.obj s).val (b X e k s).val :=
  trim_corner e k.t s

lemma out : ∃ i, p X P e ≫ i = u X P e k ≫ q X P e k.t := by
  apply descNat _ _ (fun _ => inferInstance)
  intro s
  let a := e.stars.obj s
  have h := trim X e k s
  change ∃ i, (X.split P a).π ≫ i = P.act a k.d ≫ P.res h.leSite X.A
  have hd := k.label.mono le_rfl (corner_inc e s)
  rw [P.act_res _ hd]
  refine ⟨(X.split P a).ι ≫ P.res h.leSite X.A ≫ P.act (b X e k s) k.d, ?_⟩
  -- turn d acts as d on trimmed star
  have ht := X.label a.val.root_mem a.val.root_mem
  have ht' := ht.mono le_rfl h.le.1
  have hd' := hd.mono le_rfl h.le.1
  rw [IdemSplit.π_ι_assoc, projector, P.act_res_assoc h.leSite ht,
    P.act_comp _ ht' hd']
  congr 1
  refine P.act_ext _ (ht'.zip hd' (· ≫ ·)) hd' fun x hx => ?_
  rw [show a.val.face = _ from corner_face e s]
  exact k.lives s.val (e.disjoint.mono_right s.property) x (h.kept hx)

variable (hp : Subdivision (P.plain X.A))
include hp

lemma back : ∃ r, q X P e k.t ≫ r = u X P e k ≫ p X P e := by
  refine descNat _ _ (fun s => ?_) (fun s => ?_)
  · obtain ⟨j,hj,_⟩ := P.trim (trim X e k s) X.A hp
    change Epi (P.res (trim X e k s).leSite X.A)
    have : Epi (j ≫ P.res (trim X e k s).leSite X.A) := by rw [hj]; infer_instance
    exact epi_of_epi j _
  · let a := e.stars.obj s
    have h := trim X e k s
    change ∃ r, P.res h.leSite X.A ≫ r = P.act a k.d ≫ (X.split P a).π
    obtain ⟨j,_,hj⟩ := P.trim h X.A hp
    let d := fun x => k.d x ≫ X.turn a.val.face a.val.root a.val.root x
    refine ⟨(P.act (b X e k s) d ≫ j) ≫ (X.split P a).π, ?_⟩
    have hd := k.label.mono le_rfl (corner_inc e s)
    have ht := X.label a.val.root_mem a.val.root_mem
    rw [← Category.assoc, hj d (hd.zip ht (· ≫ ·))]
    · dsimp only [d]
      rw [← P.act_comp _ hd ht, Category.assoc, ← projector, IdemSplit.e_π]
    · intro x _
      dsimp only [d]
      rw [show a.val.face = _ from corner_face e s]
      exact k.dies s.val (e.disjoint.mono_right s.property) x

lemma factor :
    ∃ (i : sector X P e ⟶ plain X P (trimInsertion e k.t)), ∃ r,
      p X P e ≫ i ≫ r = u X P e k ≫ p X P e := by
  obtain ⟨i,hi⟩ := out X P e k
  obtain ⟨r,hr⟩ := back X P e k hp
  exact ⟨i,r, by rw [← Category.assoc, hi, Category.assoc, hr, ← Category.assoc, u_idem]⟩

end Shard

variable {I : Type*} [Fintype I]
  (k : I → X.Shard e.base.face e.base.root)
  (hk : ∀ x, ∑ i, (k i).d x = X.turn e.base.face e.base.root e.base.root x)

include hk

lemma span (hp : Subdivision (P.plain X.A)) :
    ∃ (u : ∀ i, sector X P e ⟶ plain X P (trimInsertion e (k i).t))
      (v : ∀ i, plain X P (trimInsertion e (k i).t) ⟶ sector X P e),
      ∑ i, u i ≫ v i = 𝟙 _ := by
  choose u v huv using fun i => Shard.factor X P e (k i) hp
  refine ⟨u,v,?_⟩
  have := (p X P e).epi_of_epi_app
  rw [← cancel_epi (p X P e), Preadditive.comp_sum]
  simp only [huv, ← Preadditive.sum_comp, Category.comp_id]
  ext s
  rw [NatTrans.comp_app, NatTrans.app_sum]
  let a := e.stars.obj s
  change (∑ i, P.act a (k i).d) ≫ (X.split P a).π = (X.split P a).π
  rw [← P.act_sum _ (fun i _ => (k i).label.mono le_rfl (corner_inc e s)), P.act_eq _ hk]
  have h := (X.label e.base.root_mem e.base.root_mem).mono le_rfl (corner_inc e s)
  have ha := X.label a.val.root_mem a.val.root_mem
  rw [← cancel_mono (X.split P a).ι, Category.assoc, IdemSplit.π_ι, projector,
    P.act_comp _ h ha]
  exact P.act_eq _ (X.comp (corner_inc e s) e.base.root_mem e.base.root_mem a.val.root_mem)

public theorem exactAt_of_shards (m : ℤ) (hp : Subdivision (P.plain X.A))
    (h : ∀ i, ((cubeFr J).cochain
      ((trimInsertion e (k i).t).diagram (P.plain X.A))).ExactAt m) :
    ((cubeFr J).cochain (e.diagram (X.system P))).ExactAt m := by
  obtain ⟨u,v,huv⟩ := span X P e k hk hp
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  let F := (cubeFr J).cochainFunctor ⋙ HomologicalComplex.homologyFunctor C _ m
  change 𝟙 (F.obj (sector X P e)) = 0
  rw [← F.map_id, ← huv, F.map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have z : IsZero (F.obj (plain X P (trimInsertion e (k i).t))) :=
    (h i).isZero_homology
  rw [F.map_comp, z.eq_of_tgt (F.map (u i)) 0, zero_comp]

end BSD.P3.Raw.Transport

end
end OAI.NumberTheory.BirchSwinnertonDyer
