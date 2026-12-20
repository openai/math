module
public import OAI.NumberTheory.EllipticRank.Oscillator.Outrigger
public import OAI.NumberTheory.RankCircuits.Lens.Stability
public import OAI.NumberTheory.EllipticRank.Rebase.Reed

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square Igneous NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Square.Station

-- As Rebase.Reed.
theorem reed_of_fine (z : Station) {U} (u : z.FineCut U) {s} (hs : z.Live s) :
    Reed s (z.res s) z.rad (fun t => z.restrict U t.mu) (z.mass U) where
  mod := by trop
  radial ht := z.rad_on (hs.mono ht.le)
  comm ht := z.res_rad hs ht.le
  surj ht := z.res_surj hs ht.le
  rank ht := by
    rw [z.rad_rank_mass hs ht.cell,ht.muOn]
    exact (z.dim_V_mass (hs.mono ht.le).mu).symm
  preserves ht := by
    have e := z.res_ev hs ht.le hs.mu
    rw [z.ev_self hs,Hom.comp_id] at e
    rw [e]; exact u.ev (hs.mono ht.le) hs.mu
  dim ht := u.dim_restrict (hs.mono ht.le).mu

end Square.Station

namespace Archive

variable (z : Archive) [z.main.C.FullStock] {s : Slot} (a : s.Good z.main.u)
    (F : z.craft a) (h : z.Afloat a F)
include h

theorem preserved (f : (z.main.X s).End)
    (comm : ∀ A, z.main.Cheap A → f.comp (z.main.ver s A) = (z.main.ver s A).comp f)
    (first : ∀ U, z.main.FineCut U →
      f.image (z.main.restrict U s.mu) ≤ z.main.restrict U s.mu) :
    f.image (z.armada _ F) ≤ z.armada _ F := by
  refine (z.win a F).route (z.win a F) f (fun _ => ⟨fun _ => f,by legal⟩)
    (by legal) (fun i _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun i => ?_) (fun i => ?_)
  · rw [z.mask_is_ver]
    exact comm _ (by unfold Params.Cheap Params.price; rw [NF.price_panelMask]; trop)
  · rw [z.lane_is_ver]
    exact comm _ (by unfold Params.Cheap Params.price; rw [NF.price_pm]; trop)
  · let j := z.mouth (z.marina.send i)
    change f.image (F.val.val j) ≤ F.val.val j
    obtain ⟨_,u,e⟩ := h j
    rw [← e]; exact first _ u

/-- Paving before swap, from restrictions of fine cuts: stability. -/
theorem steady {g} (m : g ≤ z.main.d) :
    z.main.Stable s g (z.armada _ F) where
  split x := .of_le (z.preserved a F h _
    (fun _ c => z.main.rad_ver (by trop) c x)
    (fun _ u => (z.main.reed_of_fine u (by trop)).stable x))
  scalar b c :=
    let t : z.main.Cheap (z.main.scalar b) := by trop
    .of_le (z.preserved a F h _
      (fun _ v => (z.main.ver_scalar_comm (by trop) t v).symm)
      (fun _ u => u.br (by trop) ((z.main.cheapB_vert _).mpr t)))

end Archive
end OAI.NumberTheory.RankCircuits
