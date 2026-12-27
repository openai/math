module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ETaleAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.LogAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module Band
open scoped TensorProduct BSD.ModuleTop

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
  (c : Coord V)

open Box CRep

def noise (z : V.Z1) (b : c.Full (core p)) (g : Gp p) : c.Full (core p) :=
  c.embed _ (c.b.equivFun (z g)) + (c.diagL g b - b)

def Echo (z : V.Z1) (b : c.Full (core p)) (x : c.D (core p))
    (y : c.D (pt Band.c)) : Prop :=
  c.gap b = c.fullSub y ∧
    (∀ g ∈ H' p, c.noise z b g = 0) ∧
    c.noise z b (gamma p) = c.fullSub x

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

def loud (z : V.Z1) (b : c.Big R (core p)) (g : Gp p) : c.Big R (core p) :=
  c.bridgeIn R _ ((c.liftZ z).val (fun _ => g)) + (c.bigGal 0 g b - b)

variable (R) in
lemma loud_noise (z b g) :
    c.loud z (single p (R := R) b) g = single p (c.noise z b g) := by
  have he : (c.liftZ z).val (fun _ => g) =
      fun i => c.b.equivFun (z g) i • (1:R) :=
    funext fun i => (c.liftZ_apply z _ i).trans (Algebra.algebraMap_eq_smul_one _)
  rw [loud,he,bridge_simple,noise,map_add,map_sub,single_apply,bigGal_tmul,tw_zero,mul_one]
  rfl

lemma echo_box (z : V.Z1) (u : (c.cube (1:R) 0).Z) :
    c.etEquiv 0 (by simp) ((c.cube (1:R) 0).q1 u) = c.etLift R (H1.mk z) ↔
      ∃ b, c.bridgeGap R b = c.includeD R u.val.2 ∧
        (∀ g ∈ H' p, c.loud z b g = 0) ∧
        c.loud z b (gamma p) = c.includeD R u.val.1 := by
  rw [etEquiv_apply,et_access,etLift_mk]
  exact c.comparison_read ..

lemma echo_out (z b x y) (h : c.Echo z b x y) (u : (c.cube (1:R) 0).Z)
    (hx : u.val.1 = single p x) (hy : u.val.2 = single p y) :
    c.etEquiv 0 (by simp) ((c.cube (1:R) 0).q1 u) = c.etLift R (H1.mk z) := by
  refine (c.echo_box ..).mpr ⟨single p b, ?_,?_,?_⟩
  · rw [hy,single_apply,single_apply,bridge_gap_tmul,includeD_tmul,h.1]
  · intro g hg; rw [loud_noise,h.2.1 _ hg,map_zero]
  · rw [loud_noise,h.2.2,hx,single_apply,single_apply,includeD_tmul]

open Function

lemma echo_cycle (z : V.Z1) :
    ∃ b x y, c.Echo z b x y ∧
      ∃ u : (c.cube (1:ℚ_[p]) 0).Z, u.val.1 = single p x ∧ u.val.2 = single p y := by
  obtain ⟨a,ha⟩ := (c.etEquiv 0 (by simp)).surjective (c.etLift ℚ_[p] (H1.mk z))
  obtain ⟨u,rfl⟩ := (c.cube (1:ℚ_[p]) 0).q1_surjective a
  obtain ⟨b,hy,hi,hx⟩ := (c.echo_box z u).mp ha
  obtain ⟨b,rfl⟩ := (single_bij p).2 b
  obtain ⟨x,ex⟩ := (single_bij p).2 u.val.1
  obtain ⟨y,ey⟩ := (single_bij p).2 u.val.2
  refine ⟨b,x,y,⟨(single_bij p).1 ?_,fun g hg => (single_bij p).1 ?_,
    (single_bij p).1 ?_⟩,u,ex.symm,ey.symm⟩
  · rw [← ey,single_apply,single_apply,bridge_gap_tmul,includeD_tmul] at hy
    exact hy
  · rw [← loud_noise,map_zero,hi _ hg]
  · rw [loud_noise,← ex,single_apply (p := p) (x := x), includeD_tmul] at hx
    exact hx

variable (R) in
lemma echo_in (z : V.Z1) :
    ∃ (u : (c.cube (1:R) 0).Z), ∃ b x y,
      c.etEquiv 0 (by simp) ((c.cube (1:R) 0).q1 u) = c.etLift R (H1.mk z) ∧
      u.val.1 = single p x ∧ c.Echo z b x y := by
  obtain ⟨b,x,y,h,u,hx,hy⟩ := c.echo_cycle z
  let σ := Algebra.ofId ℚ_[p] R
  have hσ : Continuous σ := continuous_algebraMap _ _
  let v := (c.cubeMap σ hσ (map_one _) (map_zero _)).z u
  have hv : v.val.1 = single p x := by
    change Box.coeff σ hσ u.val.1 = _
    rw [hx,single_apply,coeff_tmul,map_one]; rfl
  refine ⟨v,b,x,y,c.echo_out _ _ _ _ h v hv ?_,hv,h⟩
  change Box.coeff σ hσ u.val.2 = _
  rw [hy,single_apply,coeff_tmul,map_one]; rfl

section

omit [IsModuleTopology ℚ_[p] V]

def pView : c.Full (core p) →ₗ[ℚ_[p]] Periods p V :=
  c.view.comp c.regl.toLinearMap

lemma pView_fil (x) : c.pView x ∈ Periods.fil p V 0 := (c.regl_range _).mpr ⟨_,rfl⟩
lemma pView_inj : Injective c.pView := c.view_inj.comp c.regl_inj

lemma pView_full (x) : c.pView (c.fullSub x) = c.vD (c.inD x) := rfl

lemma pView_embed (x) : c.pView (c.embed _ (c.b.equivFun x)) = Periods.pure p V x := by
  apply c.row.injective
  funext i
  rw [pView, LinearMap.comp_apply,row_view,row_apply,Periods.pure_apply]
  change B.see p (B.put p (c.b.coord i x • 1)) = _
  rw [B.see_put,map_smul,map_one]
  exact (Algebra.algebraMap_eq_smul_one _).symm

lemma pView_diag (g x) :
    c.pView (c.diagL g x) = Periods.gal (base p) V g (c.pView x) := by
  change c.view (c.regl (c.diag g x)) = _
  rw [regl_mer,view_mer]; rfl

lemma pView_noise (z b g) : c.pView (c.noise z b g) =
    Periods.pure p V (z g) + (Periods.gal (base p) V g (c.pView b) - c.pView b) := by
  rw [noise,map_add,pView_embed,map_sub,pView_diag]

lemma cris_fixed_clear (t : Periods p V)
    (hc : ∀ l, t l ∈ BDR.cris p) (hf : Periods.phi p V t = t) :
    ∃ m, c.view m = t ∧ c.hi m = c.low m := by
  have h (l) : BDR.phi (t l) = t l := by rw [← Periods.phi_apply,hf]
  choose m hm using fun i => B.see_preimage _ (hc (c.b.coord i))
  refine ⟨m,c.row.injective (funext fun i => ?_),funext fun i => ?_⟩
  · rw [row_view,row_apply,hm,h]
  · exact B.see_edge _ (hc (c.b.coord i)) (m i) (m i) (hm i).symm (by rw [hm,h,h])

lemma hi_regl (b) :
    c.hi (c.regl b) - c.low (c.regl b) = c.gap b := by
  funext i
  change B.R p (B.put p _) - B.L p (B.put p _) = B.turn p _ - B.left p _
  rw [B.L_put,B.R_put]

lemma vD_fixed (x) (g) (hg : g ∈ H' p) :
    Periods.gal (base p) V g (c.vD x) = c.vD x := by
  rw [← vD_gD]
  exact congrArg c.vD (Subtype.ext ((c.mem_ClearD _).mp x.property g hg))

end

/-- Compare lifts of the same negative principal part: BK crystalline
and horizontal; skein H'-fixed. Their difference delivers the cochain. -/
lemma echo_bk (z : V.Z1) (x : c.skein)
    (hx : bkExp (base p) V (Tangent.mk (base p) V (c.flag x)) = H1.mk z) :
    ∃ b, c.Echo z b (c.woven x) (c.long x - c.short x) := by
  have := c.finiteDimensional
  obtain ⟨t,hc,hf,ht⟩ := (bkExp_mk_eq_iff ..).mp hx
  obtain ⟨m,rfl,hm⟩ := c.cris_fixed_clear t hc.coeff hf
  obtain ⟨b,hb⟩ := (c.regl_range ((c.cloth x).val - m)).mp (by
    rw [map_sub]
    change c.vD (c.cloth x) - c.view m ∈ _
    simpa only [add_sub_add_right_eq_sub] using (Periods.fil p V 0).sub_mem (c.cloth_mem x) ht)
  have hv : c.pView b = c.vD (c.cloth x) - c.view m := by
    change c.view (c.regl b) = _
    rw [hb,map_sub]; rfl
  have he (g) : c.pView (c.noise z b g) =
      Periods.gal (base p) V g (c.vD (c.cloth x)) - c.vD (c.cloth x) := by
    rw [pView_noise,hv,map_sub,← hc.coboundary]
    abel
  refine ⟨b,?_,fun g hg => c.pView_inj ?_,c.pView_inj ?_⟩
  · change c.gap b = c.hi (c.cloth x) - c.low (c.cloth x)
    rw [← hi_regl,hb,map_sub,map_sub,hm,sub_sub_sub_cancel_right]
  · rw [he,vD_fixed _ _ _ hg,sub_self,map_zero]
  · rw [he,pView_full,woven_spec,map_sub,vD_gD]

variable (R) in
lemma et_exp_impl (x) :
    c.etEquiv (0 : R) (by simp) (c.exp 1 (1 ⊗ₜ x)) =
      c.etLift R (bkExp (base p) V (Tangent.mk (base p) V x)) := by
  obtain ⟨x,rfl⟩ := c.onto_flag x
  obtain ⟨z,hz⟩ := H1.mk_surjective (bkExp (base p) V (Tangent.mk (base p) V (c.flag x)))
  obtain ⟨b,hb⟩ := c.echo_bk z x hz.symm
  have h : (c.leadZ (1:R) (1 ⊗ₜ x)).val =
      (single p (c.woven x), single p (c.long x - c.short x)) := by
    change c.lead _ _ = _
    rw [lead_tmul,one_smul,map_sub]; rfl
  rw [← hz,exp_skein]
  exact c.echo_out z b _ _ hb _ (congrArg Prod.fst h) (congrArg Prod.snd h)

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
