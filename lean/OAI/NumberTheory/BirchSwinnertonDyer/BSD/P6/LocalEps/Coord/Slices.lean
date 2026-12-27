module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Skein
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.BoxFrame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Band Module
open scoped TensorProduct Topology

namespace Coord
variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

section Tensor

variable {K R M N : Type*} [Field K] [CommRing R] [Algebra K R]
  [Module.Finite K R]
  [AddCommMonoid M] [Module K M]
  [AddCommMonoid N] [Module K N]

def chop : (R ⊗[K] M) ≃ₗ[K] Dual K R →ₗ[K] M :=
  ((Module.evalEquiv K R).rTensor M).trans (dualTensorHomEquiv ..)

lemma chop_tmul (r : R) (m : M) (i : Dual K R) :
    chop (r ⊗ₜ m) i = i r • m := by
  simp [chop]

lemma chop_ext {x y : R ⊗[K] M} (h : ∀ i, chop x i = chop y i) :
    x = y := chop.injective (LinearMap.ext h)

lemma chop_change (f : M →ₗ[K] N) (x : R ⊗[K] M) (i : Dual K R) :
    chop (f.baseChange R x) i = f (chop x i) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul => simp [chop_tmul]
  | add _ _ a b => simp only [map_add, LinearMap.add_apply,a,b]

def turnDual (a : R) (i : Dual K R) := i.comp (LinearMap.mulLeft K a)

omit [Module.Finite K R] in
lemma turnDual_cancel (a : Rˣ) (i : Dual K R) :
    turnDual (a: R) (turnDual (a⁻¹: Rˣ) i) = i := by
  ext r
  simp [turnDual]

lemma chop_smul (a : R) (x : R ⊗[K] M) (i : Dual K R) :
    chop (a • x) i = chop x (turnDual a i) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul => rw [TensorProduct.smul_tmul',chop_tmul,chop_tmul];rfl
  | add _ _ u v => simp only [smul_add,map_add, LinearMap.add_apply,u,v]


omit [Module.Finite K R] in
lemma onto_turnDual (a : Rˣ) : Function.Surjective (turnDual (K:=K) (a: R)) :=
  fun i => ⟨_,turnDual_cancel a i⟩

lemma chop_test (a : Rˣ) (x y : R ⊗[K] M) :
    (a:R) • x = y ↔ ∀ i, chop x i = chop y (turnDual (a⁻¹ : Rˣ) i) := by
  refine ⟨by rintro rfl i; rw [chop_smul,turnDual_cancel],fun h => chop_ext fun i => ?_⟩
  obtain ⟨j,rfl⟩ := onto_turnDual a⁻¹ i
  rw [chop_smul,turnDual_cancel]
  exact h _

lemma chop_zero (x : R ⊗[K] M) : x = 0 ↔ ∀ i, chop x i = 0 :=
  ⟨by rintro rfl i;simp, fun h => chop_ext fun i => by rw [h,map_zero]; rfl⟩

lemma sew {J : Type*} [AddCommMonoid J] [Module K J]
    (f : M →ₗ[K] N) (hf : Function.Injective f) (x : J →ₗ[K] N)
    (hx : ∀ i, ∃ y, f y = x i) : ∃ y : J →ₗ[K] M, ∀ i, f (y i) = x i := by
  choose g hg using hx
  exact ⟨{ toFun := g
           map_add' := fun i j => hf (by rw [hg,map_add,map_add,hg,hg])
           map_smul' := fun a i => hf (by rw [hg,map_smul,map_smul,hg]; rfl) }, hg⟩

end Tensor

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [Module.Finite ℚ_[p] R]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

def bcut (x : Box R E) : Dual ℚ_[p] R →ₗ[ℚ_[p]] E where
  toFun i := Box.probe p i.toContinuousLinearMap x
  map_add' i j := by
    induction x using Box.induction with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | tmul => simp [add_smul]
    | add _ _ u v => rw [map_add,u,v,map_add,map_add,add_add_add_comm]
  map_smul' a i := by
    rw [RingHom.id_apply]
    induction x using Box.induction with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | tmul => simp [mul_smul]
    | add _ _ u v => rw [map_add,u,v,map_add,smul_add]

lemma cut_bulk (x : R ⊗[ℚ_[p]] E) : bcut (Box.bulk p R x) = chop x := by
  ext i
  change Box.probe _ _ _ = _
  induction x using _root_.TensorProduct.inductionOn with
  | tmul => simp [chop_tmul]
  | add _ _ a b => simp only [map_add,a,b,LinearMap.add_apply]

variable (p R E) in
lemma bulk_bijective : Function.Bijective (Box.bulk p R (E:=E)) := by
  refine ⟨fun x y h => chop.injective (by rw [← cut_bulk,h,cut_bulk]),fun z => ?_⟩
  obtain ⟨x,h⟩ := chop.surjective (bcut (p:=p) z)
  refine ⟨x,Box.ext_probe p fun i => ?_⟩
  rw [← cut_bulk] at h
  exact LinearMap.congr_fun h i.toLinearMap

/-! ## Frobenius fixed families -/

def Glints {J : Type*} (a : J → J) (x : J → c.ClearD) : Prop :=
  (∀ i, c.gD (gamma p) (x i) = x i) ∧ ∀ i, c.rD (x i) = c.lD (x (a i))

lemma lead_zero (a : Rˣ) (x) :
    c.lead (a:R) x = 0 ↔
      c.Glints (turnDual (a⁻¹.val)) (fun i => c.cloth (chop x i)) := by
  rw [lead_apply]
  change ((_,_) = ((0,0) : Box R _ × Box R _)) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero,← map_smul, (bulk_bijective ..).injective.eq_iff,
    (bulk_bijective ..).injective.eq_iff' (map_zero _), chop_zero,chop_test]
  rw [Glints]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · rw [chop_change,← c.inD_inj.eq_iff,woven_spec,map_zero,sub_eq_zero]
  · rw [chop_change,chop_change]
    rfl

lemma vD_entry (x : c.ClearD) (i) :
    c.vD x (c.b.coord i) = B.see p (x.val i) := by
  rw [← row_apply]; exact c.row_view ..

variable {J : Type*} [AddCommGroup J] [Module ℚ_[p] J]

lemma glints_cris [IsModuleTopology ℚ_[p] V] [Module.Finite ℚ_[p] J]
    {a : J → J} (x : J →ₗ[ℚ_[p]] c.ClearD) (hx : c.Glints a x) :
    ∃ y : J →ₗ[ℚ_[p]] Cris (base p) V, (∀ i, Cris.phi (base p) V (y i) = y (a i)) ∧
      ∀ i, c.vD (x i) = (y i).val := by
  have hd (i : J) (j : c.ι) :
      c.vD (x i) (c.b.coord j) ∈ BDR.cris p ∧
      BDR.phi (c.vD (x i) (c.b.coord j)) = c.vD (x (a i)) (c.b.coord j) := by
    rw [vD_entry,vD_entry]
    let f : J →ₗ[ℚ_[p]] B.Mer p :=
      (LinearMap.proj j).comp (c.ClearD.subtype.comp x)
    exact B.see_finite f a (fun k => congrArg (fun z : c.D tip => z.val j) (hx.2 k)) i
  have hm (i) : c.vD (x i) ∈ Cris.space (base p) V := by
    refine ⟨fun g => ?_,(Periods.coord_mem_iff c.b (BDR.cris p).toSubmodule _).mp (fun j => (hd i j).1)⟩
    rw [← vD_gD,c.gamma_all _ (hx.1 i)]
  let y : J →ₗ[ℚ_[p]] Cris (base p) V :=
    { toFun := fun i => ⟨_,hm i⟩
      map_add' := fun i j => D.ext (map_add (c.vD.comp x) i j)
      map_smul' := fun b i => D.ext (map_smul (c.vD.comp x) b i) }
  exact ⟨y,fun i => D.ext (Periods.ext_coord c.b (fun j => (hd i j).2)),fun _ => rfl⟩

lemma vD_phi (z : Cris (base p) V) :
    ∃ x, c.vD x = (Cris.phi (base p) V z).val := by
  let u := Cris.phi (base p) V z
  choose x hx using fun i => B.see_preimage _ (z.property.2 (c.b.coord i))
  have e : c.view x = u.val := Periods.ext_coord c.b fun i => by
    rw [← row_apply,row_view,hx]
    rfl
  have xm : x ∈ c.ClearD := by
    rw [mem_ClearD]
    intro g _
    apply c.view_inj
    rw [view_mer,e,u.property.1]
  exact ⟨⟨x,xm⟩,e⟩

lemma rD_phi (z : Cris (base p) V) (x y : c.ClearD)
    (hx : c.vD x = (Cris.phi (base p) V z).val)
    (hy : c.vD y = Periods.phi p V (c.vD x)) :
    c.rD x = c.lD y := by
  apply Subtype.ext
  funext i
  exact B.see_edge _ (z.property.2 (c.b.coord i)) (x.val i) (y.val i)
    (by rw [← vD_entry,hx];rfl)
    (by rw [← vD_entry,← vD_entry,hy];rfl)

lemma cris_glints {a : J → J} (ha : Function.Surjective a)
    (y : J →ₗ[ℚ_[p]] Cris (base p) V) (hy : ∀ i, Cris.phi (base p) V (y i) = y (a i)) :
    ∃ x : J →ₗ[ℚ_[p]] c.ClearD, c.Glints a x ∧ ∀ i, c.vD (x i) = (y i).val := by
  let f := ((D.incl .cris (base p) V).restrictScalars ℚ_[p]).comp y
  obtain ⟨x,hx⟩ := sew c.vD c.vD_inj f (by
    intro i
    obtain ⟨j,rfl⟩ := ha i
    change ∃ t, c.vD t = (y (a j)).val
    rw [← hy]
    exact c.vD_phi _)
  change ∀ i, c.vD (x i) = (y i).val at hx
  refine ⟨x,⟨fun i => c.vD_inj ?_,fun i => ?_⟩,hx⟩
  · rw [vD_gD,hx,(y i).property.1]
  · obtain ⟨j,rfl⟩ := ha i
    exact c.rD_phi (y j) _ _ (by rw [hy,hx]) (by rw [hx,hx,← hy (a j)]; rfl)

variable (V) in
abbrev Star (a : R) :=
  LinearMap.ker (1 - a • (Cris.phi (base p) V).baseChange R)

omit [IsUltrametricDist R] in
lemma mem_star (a : Rˣ) (y) : y ∈ Star V (a:R) ↔
    ∀ i, Cris.phi (base p) V (chop y i) = chop y (turnDual a⁻¹.val i) := by
  change y - _ = 0 ↔ _
  rw [sub_eq_zero,eq_comm,LinearMap.smul_apply,chop_test]
  simp only [chop_change]

omit [IsUltrametricDist R] in
lemma star_of_glints [IsModuleTopology ℚ_[p] V] (a : Rˣ)
    (x : Dual ℚ_[p] R →ₗ[ℚ_[p]] c.ClearD)
    (hx : c.Glints (turnDual a⁻¹.val) x) :
    ∃ y : Star V (a:R), ∀ i, c.vD (x i) = (chop y.val i).val := by
  obtain ⟨y,hy,h⟩ := c.glints_cris x hx
  obtain ⟨z,rfl⟩ := chop.surjective y
  exact ⟨⟨z,(mem_star ..).mpr hy⟩,h⟩

omit [IsUltrametricDist R] in
lemma glints_of_star (a : Rˣ) (y : Star V (a:R)) :
    ∃ x : Dual ℚ_[p] R →ₗ[ℚ_[p]] c.ClearD,
      c.Glints (turnDual a⁻¹.val) x ∧ ∀ i, c.vD (x i) = (chop y.val i).val :=
  c.cris_glints (onto_turnDual a⁻¹) (chop y.val) ((mem_star ..).mp y.property)

/-! ## The exponential kernel -/

variable [IsModuleTopology ℚ_[p] V]

lemma zero_ignite (a : R) (d) :
    c.ignite a d = 0 ↔ ∃ x, c.lead a x = 0 ∧ c.flag.baseChange R x = d := by
  constructor
  case mpr =>
    rintro ⟨x,hx,rfl⟩
    have : c.leadZ a x = 0 := Subtype.ext hx
    rw [ignite_flag,this,map_zero]
  intro h
  let x := c.flag_split.choose.baseChange R d
  rw [← c.flag_back d,ignite_flag,Trio.q1_eq_zero] at h
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,rfl⟩ := (bulk_bijective p R _).surjective u
  change (c.cube a 0).d0 _ = c.lead a x at hu
  have hf : c.flag.baseChange R (c.needle.baseChange R b) = 0 := by
    rw [chop_zero]
    intro i
    rw [chop_change,chop_change]
    rfl
  refine ⟨x - c.needle.baseChange R b,?_,?_⟩
  · rw [map_sub,lead_needle,hu,sub_self]
  · rw [map_sub,hf,sub_zero]
    exact c.flag_back _

variable (V) in
def dusk : Cris (base p) V →ₗ[ℚ_[p]] DR (base p) V :=
  -((Cris.toDR (base p) V).restrictScalars ℚ_[p])

omit [IsModuleTopology ℚ_[p] V] in
lemma val_dusk (x : Cris (base p) V) :
    (dusk V x).val = -x.val := rfl

omit [IsModuleTopology ℚ_[p] V] in
lemma dusk_inj : Function.Injective (dusk V) := by
  intro _ _ h
  have t := congrArg D.val h
  rw [val_dusk,val_dusk,neg_inj] at t
  exact D.ext t

lemma ignite_star (a : Rˣ) (y : Star V (a:R)) :
    c.ignite (a:R) ((dusk V).baseChange R y.val) = 0 := by
  obtain ⟨b,hb,h⟩ := c.glints_of_star a y
  let m := (((dusk V).comp (chop y.val)).prod b).codRestrict c.skein (fun i => by
    change c.vD (b i) + (dusk V _).val ∈ Periods.fil p V 0
    rw [h,val_dusk,add_neg_cancel]
    exact Submodule.zero_mem _)
  obtain ⟨x,hx⟩ := chop.surjective m
  rw [zero_ignite]
  refine ⟨x,?_,chop_ext fun i => ?_⟩
  · rw [lead_zero,hx]
    exact hb
  · rw [chop_change,chop_change,hx]
    rfl

lemma range_star (h : DR.fil (base p) V 0 = ⊥) (a : Rˣ)
    (d) (hd : c.ignite (a:R) d = 0) :
    ∃ y : Star V (a:R), (dusk V).baseChange R y.val = d := by
  obtain ⟨x,hx,rfl⟩ := (c.zero_ignite ..).mp hd
  rw [lead_zero] at hx
  obtain ⟨y,hy⟩ := c.star_of_glints a (c.cloth.comp (chop x)) hx
  simp only [LinearMap.comp_apply] at hy
  refine ⟨y,chop_ext fun i => ?_⟩
  rw [chop_change,chop_change,eq_comm,← sub_eq_zero,
    ← Submodule.mem_bot (R:=(base p)),← h,DR.mem_fil,D.val_sub,val_dusk,
    sub_neg_eq_add,← hy, add_comm]
  exact c.cloth_mem _

lemma ker_ignite (h : DR.fil (base p) V 0 = ⊥) (a : R) (ha : IsUnit a) :
    Nonempty (LinearMap.ker (c.ignite a) ≃ₗ[R] Star V a) := by
  obtain ⟨a,rfl⟩ := ha
  let f : Star V (a:R) →ₗ[R] LinearMap.ker (c.ignite (a:R)) :=
    (((dusk V).baseChange R).comp (Star V a.val).subtype).codRestrict _ (c.ignite_star a)
  refine ⟨(LinearEquiv.ofBijective f ⟨?_,?_⟩).symm⟩
  · intro x y e
    refine Subtype.ext (chop_ext fun i => dusk_inj ?_)
    rw [← chop_change,← chop_change]
    have t : (dusk V).baseChange R x.val = (dusk V).baseChange R y.val :=
      congrArg Subtype.val e
    rw [t]
  · intro d
    obtain ⟨x,hx⟩ := c.range_star h a d.val d.property
    exact ⟨x,Subtype.ext hx⟩

/-! ## Degree zero -/

variable (p R E) in
def unbulk : Box R E ≃ₗ[R] R ⊗[ℚ_[p]] E :=
  (LinearEquiv.ofBijective _ (bulk_bijective p R E)).symm

omit [IsModuleTopology ℚ_[p] V] in
lemma d0_zero (a : Rˣ) (x) :
    (c.cube a.val 0).d0 x = 0 ↔ c.Glints (turnDual a⁻¹.val)
      (fun i => c.inD (chop (unbulk p R _ x) i)) := by
  have h := c.lead_needle a.val (unbulk p R _ x)
  rw [show Box.bulk p R (unbulk p R _ x) = x from (unbulk p R _).symm_apply_apply x] at h
  rw [← h,lead_zero]
  simp_rw [chop_change]
  rfl

def pairs (a : R) (x : (c.cube a 0).H0) (y : Star V a) : Prop :=
  ∀ i, c.vD (c.inD (chop (unbulk p R _ x.val) i)) = (chop y.val i).val

lemma pairs_total (a : Rˣ) (x) : ∃ y, c.pairs a.val x y :=
  c.star_of_glints a (c.inD.toLinearMap.comp (chop (unbulk p R _ x.val)))
    ((c.d0_zero ..).mp x.property)

omit [IsModuleTopology ℚ_[p] V] in
lemma pairs_onto (h : DR.fil (base p) V 0 = ⊤) (a : Rˣ) (y) :
    ∃ x, c.pairs a.val x y := by
  obtain ⟨b,hb,e⟩ := c.glints_of_star a y
  obtain ⟨d,hd⟩ := sew c.inD.toLinearMap c.inD_inj b (fun i => by
    rw [show ⇑c.inD.toLinearMap = ⇑c.inD from rfl,← c.inD_range,e]
    have t : Cris.toDR (base p) V (chop y.val i) ∈ DR.fil (base p) V 0 := by
      rw [h]
      trivial
    exact t)
  change ∀ i, c.inD (d i) = b i at hd
  obtain ⟨u,rfl⟩ := chop.surjective d
  obtain ⟨x,rfl⟩ := (unbulk p R _).surjective u
  have hx : (c.cube a.val 0).d0 x = 0 := by
    rw [d0_zero]
    simp_rw [hd]
    exact hb
  exact ⟨⟨x,hx⟩,fun i => by change c.vD (c.inD (chop (unbulk p R _ x) i)) = _; rw [hd,e]⟩

def light (a : Rˣ) (x) := (c.pairs_total a x).choose

lemma light_spec (a : Rˣ) (x) : c.pairs a.val x (c.light a x) := (c.pairs_total a x).choose_spec

lemma light_inj (a : Rˣ) : Function.Injective (c.light a) := by
  intro x y e
  refine Subtype.ext ((unbulk p R _).injective (chop_ext fun i => c.inD_inj (c.vD_inj ?_)))
  rw [light_spec,light_spec,e]

def firstLight (a : Rˣ) : (c.cube a.val 0).H0 →ₗ[R] Star V a.val where
  toFun := c.light a
  map_add' x y := Subtype.ext (chop_ext fun i => D.ext (by
    rw [← light_spec]
    change c.vD (c.inD (chop (unbulk p R _ (x.val + y.val)) i)) =
      (chop ((c.light a x).val + (c.light a y).val) i).val
    rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,light_spec,light_spec,
      map_add,LinearMap.add_apply,D.val_add]))
  map_smul' r x := Subtype.ext (chop_ext fun i => D.ext (by
    rw [← light_spec]
    change c.vD (c.inD (chop (unbulk p R _ (r • x.val)) i)) =
      (chop (r • (c.light a x).val) i).val
    rw [map_smul,chop_smul,chop_smul,light_spec]))

lemma h0_subsingleton_impl (a : R) (ha : IsUnit a)
    (h : Subsingleton (Star V a)) : Subsingleton (c.cube a 0).H0 := by
  obtain ⟨a,rfl⟩ := ha
  exact ⟨fun _ _ => c.light_inj a (h.allEq ..)⟩

lemma h0_nonpos_impl (h : DR.fil (base p) V 0 = ⊤) (a : R) (ha : IsUnit a) :
    Nonempty ((c.cube a 0).H0 ≃ₗ[R] Star V a) := by
  obtain ⟨a,rfl⟩ := ha
  refine ⟨LinearEquiv.ofBijective (c.firstLight a) ⟨c.light_inj a,fun y => ?_⟩⟩
  obtain ⟨x,hx⟩ := c.pairs_onto h a y
  exact ⟨x,Subtype.ext (chop_ext fun i => D.ext (((c.light_spec a x) i).symm.trans (hx i)))⟩

lemma h0_positive_impl (h : DR.fil (base p) V 0 = ⊥) (a : R) (ha : IsUnit a) :
    Subsingleton (c.cube a 0).H0 := by
  obtain ⟨a,rfl⟩ := ha
  have z (x) : c.light a x = 0 := by
    refine Subtype.ext ((chop_zero _).mpr fun i => ?_)
    have t : Cris.toDR (base p) V (chop (c.light a x).val i) ∈ DR.fil (base p) V 0 := by
      change (chop (c.light a x).val i).val ∈ Periods.fil p V 0
      rw [← light_spec,inD_range]
      exact ⟨_,rfl⟩
    rw [h,Submodule.mem_bot] at t
    have s := congrArg D.val t
    exact D.ext s
  exact ⟨fun x y => c.light_inj a (by rw [z,z])⟩

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
