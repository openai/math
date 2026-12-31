module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Rigid
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Round
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Tiny

/-!
# Frame compactness
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Lor
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable [GeoAPI] [GeoConvergenceAPI] [NormalAPI] [PathTheory] [ConnectAPI]
public theorem frames : Frames where
  device c r := by
    refine ⟨c.device, by norm_num [Cell.device], Tiny.tiny r, ?_⟩
    intro u z y inC flat goods w p win ctr
    obtain ⟨W,s⟩ := Gallery.get r win
    obtain ⟨b,v,h0,e,select⟩ := Round.select (by exact le_rfl) goods
    obtain ⟨m,P,U,t⟩ := Tube.get s (b := b)
      ⟨v.mono fun _ h => h.2, ctr.congr' (v.mono fun _ h => by rw [← h.1])⟩
    let h i := (b i).read c.device ∘ (z i).f
    have near := t.reg.isOpen.eventually_mem t.mem
    obtain ⟨I,i,B,bn,use'⟩ := mem_prod_iff.mp
      (flat.self_of_nhds.1.and (e.and (h0.eventually near)))
    obtain ⟨V,sV,op,yV⟩ := mem_nhds_iff.mp bn
    have ev : ∀ᶠ i in u, (z i).h.ConEmb (ofSlice (frameMetric c b i)) V U (h i) ∧
        (z i).h.GoodOn V := by
      filter_upwards [i,inC,t.iso,t.left,t.valid] with i hi iz iso left vi
      have f x (hx : x ∈ V) := @use' (i,x) ⟨hi,sV hx⟩
      have sub := fun x hx => (f x hx).1
      refine ⟨(iso.conEmb.inverse left).comp ?_, iz.1.mono sub⟩
      exact (iz.2.mono (W' := (b i).emit c.device '' U) op sub (fun x hx => ⟨_, (f x hx).2.2, (f x hx).2.1⟩)).rescale
        (fun _ _ => ⟨_, inv_pos.mpr (pow_pos vi.positive 2), rfl⟩)
    have near' := op.eventually_mem yV
    obtain ⟨H,hy,lim,inj⟩ := select (fun i x => (jacmat ((b i).emit c.device) (h i x))⁻¹)
      (by filter_upwards [tendsto_fst.eventually ev, tendsto_snd.eventually near']
            with q g x using g.1.iso.map_nhds x)
      (by
        let L := u ×ˢ 𝓝 (y,y)
        have f : Tendsto _ L (u ×ˢ 𝓝 y) :=
          tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
        have g : Tendsto _ L (u ×ˢ 𝓝 y) :=
          tendsto_fst.prodMk ((continuous_snd.tendsto _).comp tendsto_snd)
        have a := h0.comp f
        have b := h0.comp g
        filter_upwards [t.log_map s tendsto_fst a b,
          t.log_error t.mem tendsto_fst a b (ε := 1/2) (by norm_num),
          f.eventually e, g.eventually e, a.eventually near, tendsto_fst.eventually t.iso]
          with q l err eq1 eq2 x iso
        dsimp [h] at l err eq1 eq2 ⊢
        rw [eq1, eq2] at l
        rw [l, mulVec_mulVec, nonsing_inv_mul _ (by exact (iso.det _ x).isUnit), one_mulVec]
        simpa only [one_div, inv_mul_eq_div, dist_eq_norm] using err)
    refine ⟨⟨b,H,m,P⟩, ?_, lim, ?_, hy,
      Rigid.limit (H := H) t.toRegion (hy.symm ▸ t.mem) (op.mem_nhds yV) ev
        (flat.mono fun _ h => h.2) lim inj, ?_,
      t.proj.mono (fun _ h => h.of_le (by decide)), t.zero, t.mink, t.small s H⟩
    · filter_upwards [v, t.origin] with i h g using ⟨h.1,h.2,g.1.trans h.1,g.2⟩
    · filter_upwards [e, tendsto_fst.eventually ev, tendsto_snd.eventually near']
        with q eq g x using ⟨eq, cdAt_flat_iff.mp (g.1.iso.cdAt_one x)⟩
    · exact near.mono (fun _ hx => ⟨(t.tends hx).of_le (by decide), t.slice hx⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
