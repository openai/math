module

public import OAI.NumberTheory.Langlands.AG.GD.Refuge
public import OAI.NumberTheory.Langlands.AG.GD.PositiveAmpleAPI.PositiveAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.GD.WeakRestrict
import OAI.NumberTheory.Langlands.AG.EQCDescent
import OAI.NumberTheory.Langlands.AG.PicEquivalence
import OAI.LinearAlgebra.Langlands.PointedCone.IntegralCone

/-!
# Change of refuge polarization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open LinearAlgebra.Langlands

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k]
  {X Y : Space k} {G : GD X} {H : GD Y}

lemma weak_discrete_of_ample {L : ELine (discrete X)} (ha : Ample L.val) :
    EPicR.cls L ∈ (discrete X).weak := by
  rw [mem_weak_iff]
  intro x
  obtain ⟨n,s,hn,hx,-⟩ := ha.cover x
  rw [← ((discrete X).weakAt x).smul_mem_iff (show (0:ℝ)<n by exact_mod_cast hn)]
  rw [Int.cast_smul_eq_zsmul, EPicR.cls, ← map_zsmul, ← ELine.cls_pow]
  refine weakAt_of_section (L.pow n) s ?_ hx
  rintro _ _ _ a ⟨rfl,rfl⟩
  exact (L.pow n).sheaf.act_id _

lemma positive_discrete_of_ample [AmpleAPI] {L : ELine (discrete X)} (ha : Ample L.val) :
    EPicR.cls L ∈ (discrete X).positive := by
  refine PointedCone.mem_algInterior_of_integral ?_
  intro a; induction a using EPic.inductionOn with
  | cls M =>
    obtain ⟨n,hn,h⟩ := ((Filter.eventually_gt_atTop (0:ℤ)).and (ha.eventually_line M.val)).exists
    refine ⟨n, by exact_mod_cast hn, ?_⟩
    have e := weak_discrete_of_ample (L := M.mul (L.pow n)) h
    rw [EPicR.cls,ELine.cls_mul, ELine.cls_pow, map_add,map_zsmul] at e
    rw [Int.cast_smul_eq_zsmul,add_comm]
    exact e

lemma Roof.desc_polar (r : Roof G H) (L : ELine H) :
    ∃ M : ELine G, Nonempty ((M.pull r.forget).sheaf ≅ (L.pull r.map).sheaf) := by
  have : (EQC.pull r.forget).IsEquivalence := (ff_restrict ..).pull_isEquivalence r.cover
  exact ELine.exists_descEquiv r.forget _

lemma Roof.transfer_positive {r : Roof G H} (hr : ZarSurj r.src)
    {l m : EPicR H} {l' m' : EPicR G}
    (el : linePull r.forget l' = linePull r.map l)
    (em : linePull r.forget m' = linePull r.map m)
    (hl : l' ∈ G.positive) (hm : m ∈ H.positive) :
    m' ∈ G.positive := by
  obtain ⟨c,pos,h⟩ := hm (-l)
  rw [← G.positive.smul_mem_iff pos, show c • m' = l' + (c • m' + -l') by abel]
  refine PointedCone.add_mem_algInterior hl ((weak_restrict_iff hr).mp ?_)
  change linePull r.forget _ ∈ _
  rw [map_add,map_smul,map_neg,el,em,← map_neg,← map_smul,← map_add]
  exact weak_pull _ h

private lemma feed {r : Roof G H} {L : ELine H} {M : ELine G}
    (h : Nonempty ((M.pull r.forget).sheaf ≅ (L.pull r.map).sheaf)) :
    linePull r.forget (EPicR.cls M) = linePull r.map (EPicR.cls L) := by
  change EPicR.pull _ _ = EPicR.pull _ _
  rw [EPicR.pull_cls,EPicR.pull_cls]
  unfold EPicR.cls
  exact congrArg _ ((ELine.cls_eq_iff ..).mpr h)

lemma Refuge.Polar.positive [AmpleAPI] [PositiveAmpleAPI]
    {f : X ⟶ Y} {a : Map G H f} {s : Refuge a} {L N : ELine H}
    (h : s.Polar L) (hp : EPicR.cls N ∈ H.positive) :
    s.Polar N := by
  obtain ⟨M,ha,e⟩ := h
  obtain ⟨P,p⟩ := s.r.desc_polar N
  refine ⟨P, PositiveAmpleAPI.ample s.pqp s.proper _ ?_,p⟩
  exact Roof.transfer_positive s.zar (feed e) (feed p) (positive_discrete_of_ample ha) hp

end OAI.NumberTheory.Langlands.AG.GD
