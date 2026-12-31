module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.WireSys.Crystal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Fold

import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
# Clear and near flights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open FundamentalCurve WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]
  {I : Type} {U : UFrame I}

namespace Fold
variable (τ : Fold T J) (L : T.Lock) [T.ProductLaws]

section
variable [T.SecantLaws] [RankQuotients.{0}]
  {z : I → J → T.Z}

lemma clear_land (hz : T.Escapes z U.f) : Crystal U (fun i => τ.land (z i)) := by
  obtain ⟨Q, ⟨r⟩⟩ := (bdd_of_spec U (fun i => τ.land (z i))).exists_ul
  obtain ⟨e,he,_⟩ := hz.secant r
  have eq : (r.liftSpec (fun i => τ.land (z i))) = e.spec := by
    refine Spec.ext_of_attain_top _ _ (T.generated J) ?_
    change (⨆ j : J, (T.axis j).range) ≤ (r.liftSpec _).eqLocus e
    refine iSup_le fun j _ _ h => ?_
    obtain ⟨p,rfl⟩ := h
    change r.cls (fun i => (τ.land _).sp (T.axis j p)) = e (T.axis j p)
    simp_rw [land_axis]
    exact (he j p).symm
  intro X p q
  rw [← e.dist_app p q, ← e.spec_sp, ← e.spec_sp, ← eq]
  exact r.tendsto_dist _ _

lemma clear_fly (hz : T.Escapes z U.f) : Crystal U (fun i => τ.fly L (z i)) :=
  Crystal.pre (τ.clear_land hz) (L.prodSub J).incl

end


section

variable {z z' : I → J → T.Z} {X : B.R.N} {l : Filter I}
  (near : Tendsto (fun i => z i * (z' i)⁻¹) l (𝓝 1))
include near

lemma near_act (p : (T.prod J).pred X) :
    Tendsto (fun i => dist (T.act (z i) p) (T.act (z' i) p)) l (𝓝 0) := by
  have cont := (T.continuous_act p).tendsto 1
  rw [T.act_one] at cont
  have c : Tendsto (fun i => T.act (z i * (z' i)⁻¹) p) l (𝓝 p) := cont.comp near
  rw [← dist_self p]
  refine (c.dist (tendsto_const_nhds (x := p))).congr' (Eventually.of_forall fun i => ?_)
  rw [← (T.act (z' i)).dist_app, ← T.act_mul, inv_mul_cancel_right]

lemma near_lock (p : (L.prod J).pred X) :
    Tendsto (fun i => dist (L.act (z i) p) (L.act (z' i) p)) l (𝓝 0) :=
  near_act near ((L.prodSub J).incl p)

lemma near_land (p : (T.prod J).pred X) :
    Tendsto (fun i => dist ((τ.land (z i)).sp p) ((τ.land (z' i)).sp p)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (near_act near p) (fun _ => dist_nonneg) (fun _ => τ.cut.dist_sp_le ..)

lemma near_fly (p : (L.prod J).pred X) :
    Tendsto (fun i => dist ((τ.fly L (z i)).sp p) ((τ.fly L (z' i)).sp p)) l (𝓝 0) :=
  τ.near_land near ((L.prodSub J).incl p)

end
end Fold

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
