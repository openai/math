module

public import OAI.NumberTheory.EllipticRank.LEX.Issue

/-! Reading right-hand passengers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

open Config
variable {α : Type}

namespace Roster
variable {z : Ctx E.flow} (r : E.Roster z)

lemma iso0 : r.chart.reel.Iso (Kit.rig z 0) r.symEq r.labEq := r.iso 0

lemma inv_vec : r.vec ∘ r.chart.emb ∘ ⇑r.symEq.symm = id := by
  rw [← Function.comp_assoc,r.vec_emb,Equiv.self_comp_symm]

lemma fare : (Kit.rig z 0).e * (E.D / E.Z) = ∑ i ∈ r.roots, i.e := by
  rw [← (Chart.roots_rate _), ← r.iso0.e (Kit.rig_ready z).roll]
end Roster

namespace Chart

lemma manifest_eq (c : E.Chart) (u X) :
    c.manifestAt u X =
      pull c.emb (shift (-(E.D*u)) (manifest E.S E.K (X.dil E.D))) := by
  rw [manifestAt,Test.pull_shift,manifest_pull,manifest_shift]

variable [DecidableEq E.Spot] {c : E.Chart} {z : Ctx E.flow}
variable (r : E.Roster z) (g : Disjoint c r.chart)
include g

lemma right_iso :
    ∃ e L, (c.reel.prod (Kit.rig z 0)).Iso (reel (c ∪ r.chart)) e L ∧
      c.read ∘ emb (c ∪ r.chart) ∘ ⇑e = Prod.fst ∧
      r.vec ∘ emb (c ∪ r.chart) ∘ ⇑e = Prod.snd := by
  obtain ⟨_,i⟩ := Chart.join_iso g
  refine ⟨_,_, ((Reel.Iso.refl _).prod r.iso0.symm).trans i, ?_, ?_⟩

  · exact funext fun x => congrFun (join_fst g) _
  · funext x
    let y := (x.1, r.symEq.symm x.2)
    let ω := emb (c ∪ r.chart) ((join g).send y)
    have k : r.chart.read ω = r.symEq.symm x.2 := congrFun (join_snd g) y
    change r.vec ω = _
    rw [← r.uses_vec.emb ω,k]
    exact congrFun r.inv_vec x.2

lemma right_price {X} (u) (h : Scoped c X) {f : E.Ω → α} (a : Uses c f)
    (T : Exact (α × z.Ω)) :
    q (c ∪ r.chart) none u
      (tap r.vec + (X + T.pull (fun ω => (f ω,r.vec ω)))) =
    (c.reel.prod (Kit.rig z 0)).price .cold
      (send (-(E.D*u)) Prod.snd +
       (pull Prod.fst (c.manifestAt u X) +
       pull (Prod.map (f ∘ c.emb) id)
        (shift (-(E.D*u)) (manifest _ _ (T.dil E.D))))) / E.Z := by
  obtain ⟨e,_,i,l,k⟩ := right_iso r g
  let ω := emb (c ∪ r.chart) ∘ ⇑e
  have pair :
      ((fun ω => (f ω,r.vec ω)) ∘ emb (c ∪ r.chart)) ∘ ⇑e = Prod.map (f ∘ c.emb) id := by
    funext x
    have ll : c.read (ω x) = x.1 := congrFun l x
    exact Prod.ext ((a.emb (ω x)).symm.trans (congrArg (f ∘ c.emb) ll)) (congrFun k x)

  have left : pull e (manifestAt (c ∪ r.chart) u X) = pull Prod.fst (c.manifestAt u X) := by
    conv_lhs => rw [← h.emb,manifest_from,pull_pull,Function.comp_assoc,l,
      Test.pull_dil,manifest_pull,← pull_shift]
    rw [manifest_eq]
  rw [cold,← i.price (reel_ready _).roll _ (show (manifestAt _ _ _).Good from
      good_manifest _ _ _),
    manifest_add,manifest_add,map_add,map_add,left,manifest_tap,pull_send,
    Function.comp_assoc,k,mul_zero,zero_add,manifest_from,pull_pull,pair]

end Chart

namespace Trace
variable {τ : E.Trace} {c : E.Chart} {z : Ctx E.flow}
variable [DecidableEq E.Spot]

lemma fare_offset (r : E.Roster z) (l : Disjoint τ.roots r.roots) (g : Disjoint c r.chart)
    (s : Clock) :
    (τ.enlarge r.roots).offset (c ∪ r.chart) s * E.Z =
      τ.back s * (Kit.rig z 0).e + τ.offset c s * E.Z := by
  classical
  have rt (w v) : r.chart.tax w v = w * ∑ i ∈ r.roots, i.e := by
    rw [Chart.tax,Roster.chart,Chart.roots,Finset.sum_map,Finset.mul_sum]
    rfl
  have ut (w v) : Chart.tax (c ∪ r.chart) w v = c.tax w v + w * ∑ i ∈ r.roots, i.e := by
    rw [← rt w v]
    exact Finset.sum_union g
  rw [offset,offset,fee,fee,ut,roots_enlarge,rows_enlarge,Finset.sum_union l,← r.fare,
    back,origin]
  show ((c.tax (τ.w s) (τ.z s) + τ.w s * _) + (τ.w s * _ + _)) * _ = _
  have := E.Z_pos.ne'
  field_simp
  ring

lemma prolog_union (r : E.Roster z) (g : Disjoint c r.chart) (s : Clock) :
    τ.prolog c s ≤ (τ.enlarge r.roots).prolog (c ∪ r.chart) s := by
  apply Test.add_le.mpr
  constructor
  · refine le_trans ?_ Test.fst_le
    rw [Chart.lead,Chart.lead, Finset.sum_union g]
    exact Test.fst_le
  · exact Test.snd_le

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
