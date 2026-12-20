module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Task
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Fire
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Spectator
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Outer
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Bridge
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Unary rotation
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

private theorem single [UPTheory] [Laws] [Eul.GramTheory]
    {T : Tower} {r : Recipe} {N G : Sheet} [T.Laws]
    [N.Tensor] [N.Linear KB] [N.Ab] [N.Length] [N.Rectangle] [N.Biexact]
    [N.Compatible KB] [N.ProductLength] [N.Ranked]
    [G.Tensor] [G.Linear KB] [G.Ab] [G.Length] [G.Rectangle] [G.Biexact]
    [G.Compatible KB] [G.ProductLength] [G.Ranked]
    (η : N.Map G) [η.Total] [η.PP] [η.Linear KB] [η.Sym] [η.StrictMul] [η.LengthPreserving]
    {g : Gear T N r} (hg : g.Valid) {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ R : Remote η u T r g.U, Single η u (g.Y.push η) g.e.q R := by
  have get (v : Voter T N r) :
      ∃ K : Pen T (UP u (fun _ => N)), K.supp = v.pen.supp ∧ K.dom = v.pen.dom ∧
        (∀ d, K.obj d = (UP.diag u N).ob (v.pen.obj d * g.U)) ∧
        (v.Valid → g.Fire v.pen K) := by
    by_cases hv : v.Valid
    · obtain ⟨K,hk,e⟩ := hg.exists_fire hu hv.toFine hv.supp hv.dom
      exact ⟨K,hk.supp,hk.dom,e,fun _ => hk⟩
    · exact ⟨(v.pen.tensR g.U).push (UP.diag u N), rfl, rfl, fun _ => rfl,
        fun h => (hv h).elim⟩
  choose K hs hd ho hk using get
  let R : Remote η u T r g.U := {
    g v := (K v).push (UP.map u (fun _ => η))
    supp := hs
    dom := hd
    obj v d := by
      rw [push_obj, ho]
      exact UP.map_ob _ (.const ..)
    lift v d d' s := ⟨(K v).map d d' s, by rw [← ho, ← ho]; wt, rfl⟩ }
  have hg' := hg.push η
  have k {v} (hv : Voter.Valid v) :
      (g.push η).Fire (v.pen.push η) (R.g v) := (hk v hv).push η
  refine ⟨R, fun hv => (k hv).new,
    fun hv hw f => (k hv).natural (k hw) hg' f, fun hv hc => ?_⟩
  exact (k hv).accepts hg' hu hc.stage hc.flat
    (fun hm => (hc.axes hm).2.2.1 rfl) (fun hm => (hc.axes hm).2.2.2 rfl)

public theorem unaryTheory [UPTheory] [Laws] [Eul.GramTheory]
    [Coh.NSatTheory] [Coh.ReturnTheory.{0}]
    [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}] :
    UnaryTheory where
  universal := by
    intro T _ W _ _ _ _ _ _ Y hy r
    let := Coh.NSatTheory.sat W
    obtain ⟨U,hU,hg⟩ := exists_gears hy r (fun x hx => FullScale.has_scale x hx.le)
    let u : Ultrafilter ℕ := Ultrafilter.of atTop
    have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have : FreeUl u := FreeUl.of_nat hu
    have h : (Y.push W.νη).Valid := hy.toValid.pushT W.νη
    obtain ⟨_,hl⟩ := exists_portal u h r U
    refine ⟨U, hl.rebase hu h ((W.νη.rk_ob (W.νη.dom_all U)).trans hU) ?_⟩
    intro j i
    obtain ⟨g,v,e,t,q⟩ := hg _ (r.norm_q j i)
    rw [← t, ← e, ← q]
    exact single W.νη v hu

end OAI.NumberTheory.BSD.RADCOM.Rot
