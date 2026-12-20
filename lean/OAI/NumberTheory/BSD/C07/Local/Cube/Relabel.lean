module

public import OAI.NumberTheory.BSD.C07.Local.Frob.Point
public import OAI.NumberTheory.BSD.C07.Local.Align.API
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
import OAI.NumberTheory.BSD.Central.Arith.Selector
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.AG.Metric.DyadFrob
import OAI.NumberTheory.ShaFiniteness.Twist.Grid
import OAI.NumberTheory.ShaFiniteness.Twist.Fixer

/-!
# Vertical packet transport via Frobenius relabeling

When working at a residue point supported at a chosen world, one
can use the Frobenius permutation from that world. Verified one
label at a time using finite sectors.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC.Place.Residue

open RankCircuits RankCircuits.EC ShaFiniteness Stage Obj OrderDual BSD.C07.Frob

variable {S : ArithSys} {E : Geo}
    {x : RDiag S.A (goodPrimes E)} {p : goodPrimes E}
    {ω : ((S.goodEnv E).place p).Eval} (r : ((S.goodEnv E).place p).Residue ω)

private theorem selected (ξ : S.A.BarePlace)
    (br : ((S.goodEnv E).place p).Branch ξ)
    (t : ℝ) (J : S.A.Bundle)
    (h : Function.Injective (r.P.F.map (ξ.proj t J.obj))) :
    r.P.F.map (ξ.sel (((S.goodEnv E).place p).R t J)) = (r.P.F.obj _).id := by
  let v := (S.goodEnv E).place p
  rw [← br.each.down_comp_proj, AddFun.map_comp] at h
  have he : Function.Injective (r.P.F.map (v.down ξ t J.obj)) := by
    intro a b he
    obtain ⟨a,rfl⟩ := r.P.F.map_surjective (v.proj_surjective _ _) a
    obtain ⟨b,rfl⟩ := r.P.F.map_surjective (v.proj_surjective _ _) b
    rw [h he]
  apply (Hom.cancel_left he).mp
  rw [← AddFun.map_comp, br.down_sel, Hom.comp_id]

variable [SlotAPI]

theorem step_packet (hx : x.Pre (S.goodEnv E))
    {a : ℝ} {y : (B : Box) → (w : ℝ) → Dyad → ℝ → (x.slot B w).Cutᵒᵈ}
    (hy : PacketLawOne (S.goodEnv E) (S.relabel E) x a y)
    {e : Pad p.val} (hs : Supported S r.P e)
    (B : Box) (w : ℝ) (g : Dyad) (d : ℝ) :
    (r.step hx B w).hom.map (r.P.spec _ (ofDual (y B w (dyadFrob E e g) d))) =
      r.P.spec _ (ofDual (y (B.shift (logp p)) w g d)) := by
  obtain ⟨n,hn⟩ := g.exists_mem_grid
  let F := gridField E (2^n)
  let s : Spot F (some p.val) := (World.fin e).spot F
  let ξ := (S.spot s).toBarePlace
  apply r.step_pkt hx hy (ξ := ξ)
  · apply S.frobTest_spot (v := s)
    intro e' h
    rw [zpow_one]
    exact dyadFrob_congr p.2 (K := F) (fun z => h z) (grid_defined E _ hn)
  · intro t ht J
    exact selected r ξ (S.branch s) t J (hs F t ht J).injective

end OAI.NumberTheory.BSD.AC.Place.Residue
