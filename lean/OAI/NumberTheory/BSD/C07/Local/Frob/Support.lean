module
public import OAI.NumberTheory.BSD.C07.Local.Frob.Point
public import OAI.NumberTheory.BSD.C07.Local.Residue.Defs
public import OAI.NumberTheory.BSD.Central.Arith.Here
import OAI.NumberTheory.BSD.Central.Arith.Split
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# Support of the residue point

If an evaluation selects a world, projection to each of its sectors
is a residue isomorphism. Indeed residue kills local objects of
evaluated weight zero.
-/

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.AC.Place.Residue

variable {A : AC} [A.Tensor] {v : A.Place} {ω : v.Eval}


open Filter

private theorem negligible (r : v.Residue ω) {X : A.C.Obj}
    (hx : v.IsLocal X) (h : ω.slice.wt X = 0) :
    Subsingleton (r.P.F.obj X) := by
  apply vol_eq_zero.mp
  refine tendsto_nhds_unique (r.tendsto_vol X)
    (tendsto_const_nhds.congr' (.of_forall fun n => ?_))
  have hz : ω.slice.wt ((v.red (tick n)).obj X) = 0 :=
    le_antisymm
      ((ω.slice.wt_le_of_surjective hx _ (v.proj_surjective _ _)).trans_eq h)
      (ω.slice.wt_nonneg (v.isLocal_red ..))
  simp only [hz, zero_div]

private theorem bijective (r : v.Residue ω) {X Y : A.C.Obj}
    (hx : v.IsLocal X) {f : X ⟶ₒ Y} (hf : Surjective f)
    (h : ω.slice.wt f.ker.sub = 0) : Bijective (r.P.F.map f) := by
  have hs := r.P.F.map_rexact ⟨f.lexact_ker.exact, hf⟩
  refine ⟨Hom.ker_eq_bot.mp ?_, hs.surjective⟩
  rw [← hs.exact.range, Hom.range_bot_iff]
  ext x
  rw [(negligible r (hx.sub _) h).elim x 0, map_zero, map_zero]

private theorem bijective_sector (r : v.Residue ω) {x : A.BarePlace}
    (hx : v.Each x) {t : ℝ} (ht : 0 < t) (B : A.Bundle)
    (h : ω.slice.wt (v.down x t B.obj).ker.sub = 0) :
    Bijective (r.P.F.map (x.proj t B.obj)) := by
  rw [← hx.down_comp_proj, AddFun.map_comp]
  refine (bijective r (v.isLocal_red ..) (hx.down_surjective _ _) h).comp ?_
  exact ⟨(r.rel_proj ht B).map_injective_iff.mpr injective_id,
    (r.rel_proj ht B).map_surjective_iff.mpr surjective_id⟩

variable {S : ArithSys} {p : Nat.Primes} {ω : (S.place p).Eval} {e : ℂ ≃+* Cp p}

public theorem supported_of_negligible (r : (S.place p).Residue ω)
    (h : ∀ (F : Amb) [NumberField F] (t) (X : S.A.C.Obj),
      ω.slice.wt ((S.place p).down (S.spot ((World.fin e).spot F)) t X).ker.sub = 0) :
    C07.Frob.Supported S r.P e :=
  fun _ _ _ ht B => bijective_sector r (S.branch _).each ht B (h ..)

public theorem supported (r : (S.place p).Residue ω) (h : S.WorldOver p ω e) :
    C07.Frob.Supported S r.P e := by
  apply supported_of_negligible
  intro F _ t X
  exact h.wt_ker_down (((World.fin e).spot F).region_le_rat le_top)
    ((Spot.mem_region ..).mpr (fun _ => rfl)) t X

end OAI.NumberTheory.BSD.AC.Place.Residue
