module
public import OAI.NumberTheory.EllipticRank.HX.Fares
public import OAI.NumberTheory.EllipticRank.Dense.Rig

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

/-- Padding the slot to standard port width. -/
@[internal] def cuff (c : Quote) := (z.ports:ℝˢ) - c.s.mu

end Params

namespace Plates
variable (z : Plates true) [z.G.Small Quota]

/-- Source of the specialization probe, including padding. -/
abbrev Load (c : Quote) :=
  ((z.V c.x).pow Quota ×ₕ z.V c.y) ×ₕ z.V (z.cuff c)

abbrev closeUp (c : Quote) := z.linkUp c.s.mu (z.cuff c) z.ports
abbrev issueCols (c : Quote) (f : z.Cart) := z.emitCols c.s c.x c.y f

@[legal] lemma legal_load : Legal z.Load := by unfold Load; legal

end Plates

namespace Marquee
variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}
variable [Pages z] [z.G.Small Quota]
variable (m)

/-- Specialization residual + identity on padding, packed into a standard array of unit
sections. -/
def tube (c : Quote) (f : z.Cart) : z.Load c ⟶ₕ (z.V 1).pow z.Ports :=
  m.unsay.comp ((z.closeUp c).comp ((z.issueCols c f).prod (Hom.id _)))

@[legal] lemma legal_tube : Legal m.tube := by unfold tube; legal

variable {c : Quote}

omit [Pages z] [z.G.Small Quota] in
include m in
lemma cuff_width (h : z.Client c) : z.Width (z.cuff c) := by
  unfold Params.cuff; trop [m.stage,h.live.offstage.ports,h.live.mu]

omit [z.G.Small Quota] in
include m in
lemma close_bij (h : z.Client c) : (z.closeUp c).Bijective :=
  z.bij_linkUp h.live.mu (m.cuff_width h) m.stage (by unfold Params.cuff; trop)

lemma tube_surj (h : z.Client c) (f) : (m.tube c f).Surjective := by
  intro σ v
  have p := h.live.mu.pass (h.wide m.roomy).2.width (by trop [h.live.lt,(h.wide m.roomy).2])
  obtain ⟨a,e⟩ := (m.close_bij h).2 (z.parcel _ v)
  refine ⟨El.pair (El.pair 0 (z.vx _ _ 1 a.fst)) a.snd,?_⟩
  rw [tube,Hom.comp_apply,Hom.comp_apply]
  simp only [Hom.prod_apply, Plates.issueCols, Plates.emitCols, Hom.copair_apply,El.fst_pair,
    El.snd_pair, Hom.apply_zero, zero_add, Hom.id_apply]
  rw [← Hom.comp_apply (g := z.ev ..),z.ev_vx h.live p,z.ev_self h.live,z.ver_one h.live,
    Hom.comp_id, Hom.id_apply,El.eta,e,unsay,Hom.inv_apply]

omit [z.G.Small Quota] in
lemma packed : m.unsay.preimage (U.pow z.Ports) = m.reach U z.ports := by
  rw [← m.parcel_image U m.stage]
  ext a; rw [Hom.mem_preimage,Hom.mem_image]; constructor
  · intro h; exact ⟨_,h,Hom.apply_inv ..⟩
  · rintro ⟨b,h,rfl⟩; rwa [unsay,Hom.inv_apply]

omit [z.G.Small Quota] in
lemma reach_ht (level : z.height U.zone = 0) (x) :
    z.height (m.reach U x).zone = 0 :=
  z.Q.ht_isWeight.sup_zero
    (z.Q.ht_isWeight.inf_zero (m.height_spread U level) (z.ht_v x)) z.ht_den

variable {m}
/-- Preimage under probe = mask × cuff cut. -/
lemma pocket (h : z.Client c) (full : m.Full U) (f) :
    (m.tube c f).preimage (U.pow z.Ports) =
      (z.maskCols c.s c.x c.y f (m.reach U c.s.mu)).prod (m.reach U (z.cuff c)) := by
  have e := full.splice h.live.mu (m.cuff_width h) m.stage (by unfold Params.cuff; trop)
  rw [tube,Hom.preimage_comp,m.packed,Hom.preimage_comp,← e,
    (m.close_bij h).1.preimage_image]
  ext; simp [Plates.maskCols,Plates.issueCols]

/-- Height cost characterized via probe (padding costs nothing). -/
lemma probe_eq (h : z.Client c) (full : m.Full U) (level : z.height U.zone = 0) (f) :
    z.height ((m.tube c f).preimage (U.pow z.Ports)).zone =
      z.costCart c f (m.spread U).zone := by
  rw [pocket h full]
  exact (z.Q.ht_isWeight.prod ..).trans
    ((congrArg (_ + ·) (m.reach_ht level _)).trans (add_zero _))

omit [Pages z] [z.G.Small Quota] in
lemma spread_bot (m : Marquee z) : m.spread ⊥ = ⊥ := by
  rw [spread,Sub.pow,Sub.pi_bot,Hom.image_bot]

lemma probe_zero (m : Marquee z) (h : z.Client c) (f) :
    z.height (m.tube c f).ker.zone = z.costCart c f ⊥ := by
  have full : m.Full ⊥ := by
    intro A; unfold Paddle.Stores; rw [spread_bot,Hom.image_bot]
  have q := probe_eq h full z.ht_den f
  rw [spread_bot,Sub.pow,Sub.pi_bot] at q
  exact q

end Marquee
end OAI.NumberTheory.RankCircuits.Square
