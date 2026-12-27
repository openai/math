module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Repair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Band Module
open scoped TensorProduct Topology

namespace Coord
variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)


/-- A period with a meromorphic lift of its **negative** principal part. -/
def skein : Submodule ℚ_[p] (DR (base p) V × c.ClearD) where
  carrier := {y | c.vD y.2 + y.1.val ∈ Periods.fil p V 0}
  zero_mem' := by
    change c.vD 0 + 0 ∈ Periods.fil p V 0
    rw [map_zero,add_zero]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change c.vD (_ + _) + (x.1.val + y.1.val) ∈ Periods.fil p V 0
    rw [map_add,add_add_add_comm]
    exact Submodule.add_mem _ hx hy
  smul_mem' a x hx := by
    change c.vD (a • _) + a • x.1.val ∈ Periods.fil p V 0
    rw [map_smul,← smul_add]
    exact Submodule.smul_of_tower_mem _ _ hx

def flag : c.skein →ₗ[ℚ_[p]] DR (base p) V := (LinearMap.fst ..).comp c.skein.subtype
def cloth : c.skein →ₗ[ℚ_[p]] c.ClearD := (LinearMap.snd ..).comp c.skein.subtype

lemma cloth_mem (x) :
    c.vD (c.cloth x) + (c.flag x).val ∈ Periods.fil p V 0 := x.property

lemma onto_flag [IsModuleTopology ℚ_[p] V] : Function.Surjective c.flag := by
  intro d
  obtain ⟨x,hx⟩ := c.see_mod_D (-d.val) (fun g _ => by
    rw [map_neg,d.property.1 g,sub_self];exact Submodule.zero_mem _)
  rw [sub_neg_eq_add] at hx
  exact ⟨⟨(d,x),hx⟩,rfl⟩

lemma skein_ext {x y} (h : c.flag x = c.flag y) (h' : c.cloth x = c.cloth y) :
    x = y := Subtype.ext (Prod.ext h h')

def needle : c.D (core p) →ₗ[ℚ_[p]] c.skein :=
  ((0 : c.D (core p) →ₗ[ℚ_[p]] DR (base p) V).prod c.inD.toLinearMap).codRestrict _ fun x => by
    change c.vD (c.inD x) + 0 ∈ Periods.fil p V 0
    rw [add_zero, inD_range]
    exact ⟨_,rfl⟩

lemma exact_flag : Function.Exact c.needle c.flag := by
  intro x
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩;rfl⟩
  have t := c.cloth_mem x
  rw [h,D.val_zero,add_zero,inD_range] at t
  obtain ⟨z,hz⟩ := t
  exact ⟨z,c.skein_ext h.symm hz⟩

lemma twist_back (x : c.skein) :
    ∃ y, c.inD y = c.gD (gamma p) (c.cloth x) - c.cloth x := by
  have h := (Periods.fil p V 0).sub_mem (gal_fil (c.cloth_mem x) (gamma p)) (c.cloth_mem x)
  rw [map_add,(c.flag x).property.1 _, add_sub_add_right_eq_sub] at h
  rw [← inD_range,map_sub,vD_gD]
  exact h

def woven : c.skein →ₗ[ℚ_[p]] c.D (core p) where
  toFun x := (c.twist_back x).choose
  map_add' x y := c.inD_inj (by
    rw [(c.twist_back _).choose_spec, map_add,map_add,map_add,
      (c.twist_back _).choose_spec,(c.twist_back _).choose_spec]
    abel)
  map_smul' a x := c.inD_inj (by
    rw [(c.twist_back _).choose_spec,map_smul,map_smul,map_smul,
      (c.twist_back _).choose_spec,smul_sub]; rfl)

lemma woven_spec (x) : c.inD (c.woven x) = c.gD (gamma p) (c.cloth x) - c.cloth x :=
  (c.twist_back _).choose_spec

def short : c.skein →ₗ[ℚ_[p]] c.D tip := c.lD.toLinearMap.comp c.cloth
def long : c.skein →ₗ[ℚ_[p]] c.D tip := c.rD.toLinearMap.comp c.cloth

lemma res_woven (x) :
    c.res (core_lo p) (c.woven x) = c.gal (gamma p) (c.short x) - c.short x := by
  rw [← lD_inD,woven_spec,map_sub,lD_gD]; rfl
lemma phi_woven (x) :
    c.phi (core_hi p) (c.woven x) = c.gal (gamma p) (c.long x) - c.long x := by
  rw [← rD_inD,woven_spec,map_sub,rD_gD]; rfl

lemma woven_needle (x) : c.woven (c.needle x) = c.gal (gamma p) x - x :=
  c.inD_inj (by rw [woven_spec,map_sub,← gD_inD]; rfl)
lemma short_needle (x) : c.short (c.needle x) = c.res (core_lo p) x := c.lD_inD x
lemma long_needle (x) : c.long (c.needle x) = c.phi (core_hi p) x := c.rD_inD x

end Coord

namespace Box

variable (p) (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

def bulk : R ⊗[ℚ_[p]] E →ₗ[R] Box R E :=
  LinearMap.liftBaseChange _ (single p (R:=R)).toLinearMap

@[simp] lemma bulk_tmul (r) (x : E) : bulk p R (r ⊗ₜ x) = tmul r x := by
  rw [bulk,LinearMap.liftBaseChange_tmul]; exact smul_single ..

lemma bulk_right {F : Type} [NormedAddCommGroup F] [NormedSpace ℚ_[p] F]
    (f : E →L[ℚ_[p]] F) (x : R ⊗[ℚ_[p]] E) :
    right p R f (bulk p R x) = bulk p R (f.toLinearMap.baseChange R x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]

end Box

namespace Coord
variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

def lead (a : R) : R ⊗[ℚ_[p]] c.skein →ₗ[R] (c.cube a 0).X1 :=
  ((Box.bulk p R).comp (c.woven.baseChange R)).prod <|
    a • (Box.bulk p R).comp (c.long.baseChange R) -
      (Box.bulk p R).comp (c.short.baseChange R)

lemma lead_apply (a : R) (x) : c.lead a x =
    (Box.bulk p R (c.woven.baseChange R x),
      a • Box.bulk p R (c.long.baseChange R x) - Box.bulk p R (c.short.baseChange R x)) := rfl

lemma lead_tmul (a r : R) (x) : c.lead a (r ⊗ₜ x) =
    (Box.tmul r (c.woven x), a • Box.tmul r (c.long x) - Box.tmul r (c.short x)) := by
  rw [lead_apply]
  simp

private lemma tmul_sub {E R : Type} [NormedAddCommGroup R] [NormedAddCommGroup E]
    (r : R) (x y : E) : Box.tmul r (x-y) = Box.tmul r x - Box.tmul r y := by
  rw [eq_sub_iff_add_eq, ← Box.tmul_add,sub_add_cancel]

lemma lead_cycle (a : R) (x) : (c.cube a 0).d1 (c.lead a x) = 0 := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
  | tmul r x =>
    rw [cube_d1,lead_tmul]
    dsimp only
    rw [map_sub,map_smul,u_apply,v_apply,v_apply,Box.right_tmul,Box.right_tmul,
      Box.right_tmul,Box.right_tmul,res_woven,phi_woven,tmul_sub,tmul_sub,
      add_zero,one_smul,one_smul,sub_self]

lemma lead_needle (a : R) (x : R ⊗[ℚ_[p]] c.D (core p)) :
    c.lead a (c.needle.baseChange R x) = (c.cube a 0).d0 (Box.bulk p R x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul,lead_tmul,Box.bulk_tmul,cube_d0,
      woven_needle,long_needle,short_needle,v_apply,u_apply,tmul_sub,
      add_zero,one_smul,Box.right_tmul,Box.right_tmul,Box.right_tmul]

def leadZ (a : R) : R ⊗[ℚ_[p]] c.skein →ₗ[R] (c.cube a 0).Z :=
  (c.lead a).codRestrict _ (c.lead_cycle a)

variable [IsModuleTopology ℚ_[p] V]

lemma flag_split : ∃ f : DR (base p) V →ₗ[ℚ_[p]] c.skein, c.flag.comp f = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr c.onto_flag)

omit [IsUltrametricDist R] in
lemma flag_back (x : R ⊗[ℚ_[p]] DR (base p) V) :
    c.flag.baseChange R ((c.flag_split.choose.baseChange R) x) = x := by
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,c.flag_split.choose_spec,
    LinearMap.baseChange_id,LinearMap.id_apply]

@[no_expose]
def ignite (a : R) : R ⊗[ℚ_[p]] DR (base p) V →ₗ[R] (c.cube a 0).H1 :=
  ((c.cube a 0).q1.comp (c.leadZ a)).comp (c.flag_split.choose.baseChange R)

omit [IsModuleTopology ℚ_[p] V] in
lemma leadZ_needle (a : R) (z) :
    (c.cube a 0).q1 (c.leadZ a (c.needle.baseChange R z)) = 0 := by
  rw [Trio.q1_eq_zero]
  refine ⟨Box.bulk p R z,?_⟩
  rw [← lead_needle]
  rfl

lemma ignite_flag (a : R) (x) :
    c.ignite a (c.flag.baseChange R x) = (c.cube a 0).q1 (c.leadZ a x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]
  | tmul r x =>
    rw [ignite,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    obtain ⟨b,hb⟩ : ∃ b, c.flag_split.choose (c.flag x) = b + x := by
      obtain ⟨b,hb⟩ := add_right_surjective x (c.flag_split.choose (c.flag x))
      exact ⟨b,hb.symm⟩
    obtain ⟨z,hz⟩ := (c.exact_flag b).mp (by
      apply add_right_cancel (b := c.flag x)
      rw [zero_add,← map_add,← hb,← LinearMap.comp_apply,
        c.flag_split.choose_spec,LinearMap.id_apply])
    rw [hb,← hz,TensorProduct.tmul_add,
      ← LinearMap.baseChange_tmul,map_add,map_add,leadZ_needle,zero_add]

lemma ignite_tmul (a r : R) (x) :
    c.ignite a (r ⊗ₜ c.flag x) = (c.cube a 0).q1 (c.leadZ a (r ⊗ₜ x)) := by
  rw [← ignite_flag,LinearMap.baseChange_tmul]

lemma ignite_zero_of_mem_fil (a : R) (r : R) {x} (hx : x ∈ DR.fil (base p) V 0) :
    c.ignite a (r ⊗ₜ x) = 0 := by
  let y : c.skein := ⟨(x,0),by
    change c.vD 0 + x.val ∈ Periods.fil p V 0
    rw [map_zero,zero_add]
    exact hx⟩
  have hv : c.cloth y = 0 := rfl
  have hs : c.short y = 0 := show c.lD (c.cloth y) = 0 by rw [hv,map_zero]
  have hl : c.long y = 0 := show c.rD (c.cloth y) = 0 by rw [hv,map_zero]
  have hw : c.woven y = 0 := c.inD_inj (by rw [woven_spec,hv,map_zero,map_zero,sub_self])
  rw [show x = c.flag y from rfl,ignite_tmul]
  suffices c.leadZ a (r ⊗ₜ y) = 0 by rw [this,map_zero]
  apply Subtype.ext
  change c.lead _ _ = 0
  rw [lead_tmul,hs,hl,hw,Box.tmul_zero,Box.tmul_zero,smul_zero,sub_self]
  rfl

lemma cubeMap_ignite
    {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S]
    (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {a a'} (ha : σ a = a') (r : R) (x) :
    (c.cubeMap σ hσ ha (map_zero σ)).h1 (c.ignite a (r ⊗ₜ x)) =
      c.ignite a' (σ r ⊗ₜ x) := by
  obtain ⟨y,rfl⟩ := c.onto_flag x
  rw [ignite_tmul,ignite_tmul,Trio.Map.h1_q1]
  apply congrArg
  apply Subtype.ext
  change (c.cubeMap σ hσ ha (map_zero σ)).f1 (c.lead a _) = c.lead _ _
  rw [cubeMap_f1,lead_tmul,lead_tmul]
  dsimp only
  rw [Box.coeff_tmul,map_sub,Box.coeff_smul,Box.coeff_tmul,Box.coeff_tmul,ha]

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
