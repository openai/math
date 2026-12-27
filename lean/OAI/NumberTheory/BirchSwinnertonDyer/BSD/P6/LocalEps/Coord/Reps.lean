module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.PairExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Band Module
open scoped TensorProduct Topology

namespace Coord

variable {V W : CRep ℚ_[p] (Gp p)} (c : Coord V) (d : Coord W)

open CategoryTheory

variable {X : CRep ℚ_[p] (Gp p)} (e : Coord X)
  (f : V ⟶ W) (g : W ⟶ X)

section

variable {A A' : Type} [AddCommGroup A] [Module ℚ_[p] A]
  [AddCommGroup A'] [Module ℚ_[p] A']

def link (f : V →ₗ[ℚ_[p]] W) : (c.ι → A) →ₗ[ℚ_[p]] (d.ι → A) where
  toFun x i := ∑ j, LinearMap.toMatrix c.b d.b f i j • x j
  map_add' _ _ := by ext; simp [smul_add,Finset.sum_add_distrib]
  map_smul' a _ := by ext; simp [smul_comm a,Finset.smul_sum]

lemma link_apply (f) (x : c.ι → A) (i) :
    c.link d f x i = ∑ j, LinearMap.toMatrix c.b d.b f i j • x j := rfl

lemma link_on (f) (u : A →ₗ[ℚ_[p]] A') (x) :
    c.link d f (fun i => u (x i)) = fun i => u (c.link d f x i) := by
  ext; simp [link_apply]

lemma link_id (x : c.ι → A) : c.link c LinearMap.id x = x := by
  ext; simp [link_apply, Matrix.one_apply]

lemma link_comp (f g) (x : c.ι → A) :
    c.link e (LinearMap.comp g f) x = d.link e g (c.link d f x) := by
  ext
  simp only [link_apply]
  rw [LinearMap.toMatrix_comp _ d.b]
  simp only [Matrix.mul_apply,Finset.sum_smul,mul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]

lemma link_sub (f g) (x : c.ι → A) : c.link d (f - g) x = c.link d f x - c.link d g x := by
  ext; simp [link_apply, sub_smul, Finset.sum_sub_distrib]

lemma link_zero (x : c.ι → A) : c.link d 0 x = 0 := by ext; simp [link_apply]

lemma row_map (f : V →ₗ[ℚ_[p]] W) (x : Periods p V) :
    d.row (Periods.map p f x) = c.link d f (c.row x) := by
  ext i
  rw [row_apply,Periods.map_apply,link_apply]
  have h : (d.b.coord i).comp f =
      ∑ j, LinearMap.toMatrix c.b d.b f i j • c.b.coord j := by
    apply c.b.ext; intro j
    simp [LinearMap.toMatrix_apply,Finsupp.single_apply]
  rw [h,map_sum]
  simp [row_apply]

end

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℚ_[p] A]

def arrow (f : V →ₗ[ℚ_[p]] W) : (c.ι → A) →L[ℚ_[p]] (d.ι → A) where
  toLinearMap := c.link d f
  cont := by
    refine continuous_pi fun i => ?_
    change Continuous fun x : c.ι → A => c.link d f x i
    simp only [link_apply]
    fun_prop

lemma arrow_emb {f : V →ₗ[ℚ_[p]] W} (hf : Function.Injective f) :
    Topology.IsEmbedding (c.arrow d (A:=A) f) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have h : (d.arrow c (A:=A) g) ∘ (c.arrow d f) = id :=
    funext fun x => by change d.link _ _ (c.link _ _ _) = x; rw [← link_comp,hg,link_id]
  exact .of_comp (by fun_prop) (d.arrow c g).continuous (by rw [h]; exact .id)

lemma arrow_surj {f : V →ₗ[ℚ_[p]] W} (hf : Function.Surjective f) :
    Function.Surjective (c.arrow d (A:=A) f) := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  intro y
  exact ⟨d.link c g y,by change c.link _ _ _ = y;rw [← link_comp,hg,link_id]⟩

lemma arrow_exact {f : V →ₗ[ℚ_[p]] W} {g : W →ₗ[ℚ_[p]] X}
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (c.arrow d (A:=A) f) (d.arrow e g) := by
  obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨r,hr⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  let u := LinearMap.id - r.comp g
  have hu : f.comp (l.comp u) = u := by
    apply LinearMap.ext; intro y
    obtain ⟨x,hx⟩ := (h (u y)).mp (by
      change g (y - r (g y)) = 0
      rw [map_sub,← LinearMap.comp_apply,hr,LinearMap.id_apply,sub_self])
    rw [LinearMap.comp_apply, LinearMap.comp_apply,← hx,
      ← LinearMap.comp_apply l,hl,LinearMap.id_apply]
  intro y
  change d.link e g y = 0 ↔ ∃ x, c.link d f x = y
  constructor
  · intro hy
    refine ⟨d.link c (l.comp u) y,?_⟩
    rw [← link_comp,hu, link_sub, link_id, link_comp d e, hy,map_zero,sub_zero]
  · rintro ⟨x,rfl⟩
    have hfg : g.comp f = 0 := LinearMap.ext fun x => (h _).mpr ⟨x,rfl⟩
    rw [← link_comp,hfg,link_zero]
end

def wovenPatch : Patch c d where
  dr := Periods.map p f.hom
  raw := c.arrow d f.hom
  lip := c.arrow d f.hom
  gal z y := (Periods.gal_map (base p) V W z f.hom (f.comm z) y).symm
  plate x := by
    apply d.row.injective
    rw [row_map c d,show c.row (c.view x) = _ from funext (c.row_view x)]
    rw [show c.link d f.hom (fun i => B.see p (x i)) = _
      from c.link_on d f.hom (B.see p).toLinearMap x]
    exact funext (d.row_view _)
  low x := c.link_on d f.hom (B.L p).toLinearMap x

lemma link_diag {J : Band} (g : Gp p) (x : c.ι → B p J) :
    c.link d f.hom (c.diag g x) = d.diag g (c.link d f.hom x) := by
  let t := (MulSemiringAction.toAlgHom ℚ_[p] (B p J) g).toLinearMap
  have h : f.hom.comp (V.ρ g) = (W.ρ g).comp f.hom := LinearMap.ext (f.comm g)
  change c.link d _ (c.link c (V.ρ g) fun i => t (x i)) =
    d.link d (W.ρ g) (fun i => t _)
  rw [← link_comp,h, link_comp c d, link_on]

def course (J : Band) : c.D J →L[ℚ_[p]] d.D J :=
  ((c.arrow d f.hom).comp (c.D J).subtypeL).codRestrict _ fun x g hg => by
    change d.diag g (c.link d f.hom x.val) = _
    rw [← link_diag,x.property g hg]; rfl

lemma woven_regular : (c.wovenPatch d f).Regular :=
  fun _ => Periods.map_mem_fil f.hom

lemma woven_bind :
    (c.wovenPatch d f).bind (c.woven_regular d f) = c.course d f (core p) := by
  apply ContinuousLinearMap.ext; intro x
  apply d.inD_inj
  rw [Patch.bind_spec]
  exact Subtype.ext (c.link_on d f.hom (B.put p).toLinearMap x.val)

variable (J : Band)

lemma course_id (x) : c.course c (𝟙 V) J x = x := Subtype.ext (c.link_id x.val)
lemma course_comp (x) : c.course e (f ≫ g) J x = d.course e g J (c.course d f J x) :=
  Subtype.ext (c.link_comp d e f.hom g.hom x.val)

open Function

lemma course_pair [IsModuleTopology ℚ_[p] V] [IsModuleTopology ℚ_[p] W]
    (hf : Injective f.hom) (h : Exact f.hom g.hom) (hg : Surjective g.hom) :
    PairExact (c.course d f J) (d.course e g J) := by
  have i := c.arrow_emb d (A:=B p J) hf
  have ex := c.arrow_exact d e (A:=B p J) hf h hg
  have z := ex.apply_apply_eq_zero
  refine ⟨fun _ _ t => Subtype.ext (i.injective (congrArg Subtype.val t)),fun y => ?_,fun t => ?_⟩
  · constructor
    · intro hy
      obtain ⟨x,hx⟩ := (ex y.val).mp (congrArg Subtype.val hy)
      refine ⟨⟨x,fun g he => i.injective ?_⟩,Subtype.ext hx⟩
      change c.link d f.hom x = y.val at hx
      change c.link d f.hom _ = c.link d f.hom _
      rw [link_diag,hx,y.property g he]
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (z x.val)
  · obtain ⟨y,hy⟩ := d.arrow_surj e hg t.val
    change d.link e g.hom y = t.val at hy
    obtain ⟨x,hx⟩ := Act.correct (c.diagAct J) (d.diagAct J) (c.diagSoft _ _)
      (c.arrow d f.hom).toLinearMap.toAddMonoidHom i (c.link_diag d f) y
      (fun a ha => (ex _).mp (by
        change d.link e g.hom (d.diag a y - y) = 0
        rw [map_sub,link_diag, hy,t.property a ha,sub_self]))
    refine ⟨⟨_,hx⟩,Subtype.ext ?_⟩
    change d.arrow e g.hom (y - c.arrow d f.hom x) = t.val
    rw [map_sub,z,sub_zero]
    exact hy

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]
  {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S]

def string : c.Beam d Unit :=
  (c.wovenPatch d f).beam (c.woven_regular d f)

lemma string_cover (a : R) : (c.string d f).Covers (fun _ => 1) a a :=
  Patch.beam_covers _ _ 1 (fun x => by
    rw [one_smul]
    exact Subtype.ext (c.link_on d f.hom (B.R p).toLinearMap x.val).symm) _ _ (one_smul ..)

def cord (a w : R) : Trio.Hom (c.cube a w) (d.cube a w) :=
  (c.string_cover d f a).ray w

def cordVert (w : R) :=
  (c.string d f).prism (fun _ => 1) w

lemma proj_cord (a w : R) (x) :
    d.proj a w ((c.cord d f a w).h1 x) = c.cordVert d f w (c.proj a w x) :=
  (c.string_cover d f a).proj ..

lemma cubeMap_cord (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {a a' w w'} (ha : σ a = a') (hw : σ w = w') :
    (d.cubeMap σ hσ ha hw).comp (c.cord d f a w) =
      (c.cord d f a' w').comp (c.cubeMap σ hσ ha hw) :=
  (c.string_cover d f a).natural σ hσ (fun _ => map_one σ) hw ha ha _

lemma cord_exp [IsModuleTopology ℚ_[p] V] [IsModuleTopology ℚ_[p] W] [CompleteSpace R]
    (a r : R) (x) :
    (c.cord d f a 0).h1 (c.exp a (r ⊗ₜ x)) = d.exp a (r ⊗ₜ DR.map (base p) f x) := by
  rw [cord,Beam.Covers.expRay,string,Patch.beam_shade]; rfl

variable (R) in
def rope := ⇑(Box.right p R (c.course d f J))

lemma cord0 (a w : R) :
    ⇑(c.cord d f a w).f0 = c.rope d f (core p) R := by
  change ⇑((c.string d f).north (fun _ => (1:R))) = _
  rw [string]
  rw [Patch.beam_north,woven_bind]
  rfl

lemma cord2 (a w : R) :
    ⇑(c.cord d f a w).f2 = c.rope d f tip R := by
  change ⇑((c.string d f).south (fun _ => (1:R))) = _
  rw [string]
  rw [Patch.beam_south]; rfl

lemma cord1 (a w : R) :
    ⇑(c.cord d f a w).f1 =
      Prod.map (c.rope d f (core p) R) (c.rope d f tip R) := by
  rw [← cord2 c d f a w,← cord0 c d f a w]
  rfl

lemma cord_ses [IsModuleTopology ℚ_[p] V] [IsModuleTopology ℚ_[p] W]
    (hf : Injective f.hom) (h : Exact f.hom g.hom) (hg : Surjective g.hom) (a w : R) :
    Trio.Ses (c.cord d f a w) (d.cord e g a w) := by
  have p (J) : PairExact (c.rope d f J R) (d.rope e g J R) :=
    PairExact.box R _ _ (c.course_pair d e f g J hf h hg)
  apply PairExact.ses
  · rw [cord0,cord0]; exact p _
  · rw [cord1,cord1]; exact (p _).prod (p _)
  · rw [cord2,cord2]; exact p _

lemma rope_id (x) : c.rope c (𝟙 V) J R x = x := by
  unfold rope
  induction x using Box.induction with
  | closed => exact isClosed_eq (by fun_prop) continuous_id
  | add _ _ i j => rw [map_add,i,j]
  | tmul => rw [Box.right_tmul,course_id]

lemma rope_comp (x) :
    c.rope e (f ≫ g) J R x = d.rope e g J R (c.rope d f J R x) := by
  unfold rope
  induction x using Box.induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ i j => rw [map_add,i,j,map_add,map_add]
  | tmul => rw [Box.right_tmul,course_comp c d,Box.right_tmul,Box.right_tmul]

lemma cord_id (a w : R) : c.cord c (𝟙 V) a w = Trio.id _ := by
  apply Trio.Map.ext <;> apply LinearMap.ext <;> intro x
  · rw [cord0,rope_id]; rfl
  · rw [cord1]
    exact Prod.ext (c.rope_id _ _) (c.rope_id _ _)
  · rw [cord2,rope_id]; rfl

lemma cord_comp (a w : R) :
    c.cord e (f ≫ g) a w = (d.cord e g a w).comp (c.cord d f a w) := by
  apply Trio.Map.ext <;> apply LinearMap.ext <;> intro x
  · rw [Trio.Map.comp_f0,cord0,cord0,cord0,rope_comp c d]
  · rw [Trio.Map.comp_f1,cord1,cord1,cord1]
    exact Prod.ext (c.rope_comp d ..) (c.rope_comp d ..)
  · rw [Trio.Map.comp_f2,cord2,cord2,cord2,rope_comp c d]

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
