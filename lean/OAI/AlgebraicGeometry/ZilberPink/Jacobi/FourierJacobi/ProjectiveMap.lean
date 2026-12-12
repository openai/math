module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Coordinates
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModel
import OAI.AlgebraicGeometry.ZilberPink.AG.CPProjection
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModelBasic

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

variable [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] (F : Forms c.venue)

variable [QForm (S.Base s KS)]
namespace FourierModel
variable {c F} (a : c.FourierModel F)

open _root_.AlgebraicGeometry.PSpace

lemma zi : ZI (univ : Set a.V) := by
  rw [← imm_val.zi_image_iff,image_univ,Subtype.range_val]
  simpa using (DomainLaws.zi J s KJ).inter a.vopen (by simpa using a.vne)

lemma glaze (x : a.H) (hx : Wide (a.u x)) :
    ∃ y, LaurentControl a.u (a.u x) a.point y := by
  have := rim_ne a.u x
  have q := (F.qmorph.comp qmorph_snd).prodMk
    (qmorph_fst (X:=F.ι → ℂ))
  exact Jacobi.glaze hx a.wax (zlc_rep.zk.preimage q.morph) (defined_rep.preimage q)
    (fun _ _ hv _ hw => F.injective (Rep.unique hv hw))
    (rim_iff.mpr (.of_forall a.rep))

open scoped SNCModel
variable (C : SNCModel c.venue)

abbrev g := C.u ∘ a.point

lemma pool [QForm C.T] (h : QMorph C.u) :
    ∃ (d : a.H), ∃ z, Pool a.u d (a.g C) z := by
  obtain ⟨x,hx⟩ := exists_wide a.zi
  obtain ⟨d,rfl⟩ := a.surj x
  obtain ⟨y,t⟩ := a.glaze d hx
  exact ⟨d,LaurentControl.pool (y:=C.u y) ⟨t.law.map h,
    fun _ q => t.read _ (q.comp_qmorph h)⟩⟩

lemma g_arc {x : a.H} {z} (h : (x.val,z) ∈ c.tube) :
    a.g C (x,e z) = C.p (c.arc x z) := by
  obtain ⟨k,hk⟩ := e_fiber (e_slit false (e_ne z))
  have hg := c.level.I_mem (c.n_int_mem k)
  change C.u (c.venue.p (c.arc x (slitLog false (e z)))) = _
  rw [hk,(c.arc_add (c.n_int_mem k) h).2]
  exact congrArg C.u (c.venue.p_smul (g:=⟨_,B.Gamma_moves KB hg⟩) hg _)

lemma convert_high (x : a.H) {p : C.T × ℂ → Prop}
    (h : ∀ᶠ w in tip x, p (a.g C w,w.2)) :
    ∀ᶠ w in 𝓝 x.val ×ˢ high, p (C.p (c.arc w.1 w.2),e w.2) := by
  have m : map Subtype.val (𝓝 x) = 𝓝 x.val :=
    (a.hOpen.isOpenEmbedding_subtypeVal.map_nhds_eq _)
  rw [← m]
  have e1 := (tendsto_fst.prodMk (high_e.comp tendsto_snd)).eventually h
  obtain ⟨t,k⟩ := c.dom.tube_high x
  rw [← map_id (f:=high),prod_map_map_eq,eventually_map]
  filter_upwards [e1,tendsto_fst.eventually (continuous_subtype_val.continuousAt.eventually k),
    tendsto_snd.eventually (high_gt t)] with w hw kw zw
  simp only [id_eq]
  rwa [← a.g_arc C (kw _ zw)]

end FourierModel
end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
