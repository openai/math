module

public import OAI.NumberTheory.Langlands.MGL.Concrete
public import OAI.NumberTheory.Langlands.MGL.Level
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.MGL.BasicMap
import OAI.NumberTheory.Langlands.MaxK

/-!
# Small injective tubes

For offsets near the identity, the chart of offset and level coordinates
is injective. This is by discreteness of rational points, injectivity at
one place, and compactness of level. Here we also record a general no-loop
lemma: changes of degree zero trivial at any place act freely.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Cal

open Langlands

open Langlands.MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "T" => Multiplicative ℝ

lemma degree_compact {J : Type} [Group J] [TopologicalSpace J]
    (i : J →* G) (hi : Continuous i) {K : Subgroup J} (k : IsCompact (K : Set J))
    {x} (hx : x ∈ K) : logDet (i x) = 1 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp k
  exact logDet_eq_one.mpr (hom_eq_one_of_compactSpace
    (detNorm.comp (i.comp K.subtype)) (fun _ => detNorm_pos _)
    (continuous_detNorm.comp (hi.comp continuous_subtype_val)) ⟨x,hx⟩)

lemma degree_level {b : Subgroup (MGL n (Adele F))} (hb : LevelOK b) {x} (hx : x ∈ b) : logDet x = 1 :=
  degree_compact (MonoidHom.id _) continuous_id hb.compact hx

lemma level_arch {b : Subgroup (MGL n (Adele F))} (hb : LevelOK b) {x} (hx : x ∈ b) : arch x = 1 :=
  mem_finGL_iff_arch.mp (hb.le hx)

lemma degree_offset (h : Offset n F) : logDet (Offset.adel h) = 1 :=
  h.property

lemma arch_adel (h : Offset n F) : arch (Offset.adel h) = h.val :=
  arch_ofArch _

private lemma rat_eq_of_eval (v : Place F) {γ : MGL n F}
    (h : eval v (rat γ) = 1) : γ = 1 := by
  rw [eval_rat] at h
  exact MGL.map_injective _ (algebraMap F v.Comp).injective (by rw [h,map_one])

private lemma rat_eq_of_arch {γ : MGL n F} (h : arch (rat γ) = 1) : γ = 1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  exact rat_eq_of_eval v.toPlace (congrFun h v)

variable [NeZero n]

private lemma match_rat {x y : G} (deg : logDet x = logDet y)
    (h : toAuto x = toAuto y) : ∃ γ : MGL n F, x * y⁻¹ = rat γ := by
  obtain ⟨γ,t,e⟩ := toAuto_eq.mp h
  rw [← e,map_mul,map_mul,logDet_rat,one_mul,logDet_split] at deg
  have t1 : t = 1 := mul_right_cancel (deg.trans (one_mul _).symm)
  exact ⟨γ,by rw [← e,t1,map_one,mul_one,mul_inv_cancel_right]⟩

lemma free_eval (v : Place F) (d : AutoSpace n F) (x : G)
    (deg : logDet x = 1) (hv : eval v x = 1) (h : x⁻¹ • d = d) : x = 1 := by
  obtain ⟨g,rfl⟩ := toAuto_surjective d
  rw [← toAuto_mul] at h
  obtain ⟨γ,e⟩ := match_rat (by rw [map_mul,deg,mul_one]) h
  have := rat_eq_of_eval (γ := γ) v (by rw [← e,map_mul,map_mul,map_inv,hv,
    mul_one,mul_inv_cancel])
  rw [this,map_one,mul_inv_eq_one] at e
  exact mul_left_cancel (e.trans (mul_one _).symm)

lemma free_arch (d : AutoSpace n F) (x : G) (deg : logDet x = 1)
    (ha : arch x = 1) : x⁻¹ • d = d → x = 1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  exact free_eval v.toPlace d x deg (congrFun ha v)

lemma tube_small (b : Subgroup (MGL n (Adele F))) (ok : LevelOK b) (d : AutoSpace n F) :
    ∃ U ∈ 𝓝 (1 : Offset n F), InjOn (Offset.tube d) (U ×ˢ b) := by
  obtain ⟨g,rfl⟩ := toAuto_surjective d
  let bad : Set G := rat '' {γ | γ ≠ 1}
  have closed : IsClosed bad := by
    let : TopologicalSpace F := ⊥
    let : DiscreteTopology F := ⟨rfl⟩
    exact (isClosedEmbedding_rat n F).isClosedMap _ (isClosed_discrete _)
  let f := fun h k => g * (Offset.adel h * k)
  let diff := fun z : (Offset n F × Offset n F) × G × G =>
    f z.1.1 z.2.1 * (f z.1.2 z.2.2)⁻¹
  have cont : Continuous diff := by unfold diff f; fun_prop
  let K : Set G := b
  have sub : {(1,1)} ×ˢ (K ×ˢ K) ⊆ diff ⁻¹' badᶜ := by
    rintro ⟨z,x,y⟩ ⟨hz,hx,hy⟩ ⟨γ,ne,e⟩
    change z = (1,1) at hz
    subst z
    apply ne
    apply rat_eq_of_arch
    change rat γ = f 1 x * (f 1 y)⁻¹ at e
    rw [e]
    simp [f,level_arch ok hx,level_arch ok hy]
  have k := ok.compact
  obtain ⟨V,W,o,_,one,kw,avoid⟩ := generalized_tube_lemma isCompact_singleton (k.prod k)
    (closed.isOpen_compl.preimage cont) sub
  obtain ⟨A,ha,B,hb,ab⟩ := mem_nhds_prod_iff.mp (o.mem_nhds (one rfl))
  refine ⟨A ∩ B,inter_mem ha hb,?_⟩
  rintro ⟨u,x⟩ ⟨hu,hx⟩ ⟨v,y⟩ ⟨hv,hy⟩ eq
  have proj : toAuto (f u x) = toAuto (f v y) := by
    unfold f
    rw [toAuto_mul,toAuto_mul]
    exact eq
  change x ∈ b at hx
  change y ∈ b at hy
  have deg : logDet (f u x) = logDet (f v y) := by
    simp [f,degree_offset,degree_level ok hx,degree_level ok hy]
  obtain ⟨γ,e⟩ := match_rat deg proj
  have γ1 : γ = 1 := by
    by_contra ne
    exact @avoid ((u,v),x,y) ⟨ab ⟨hu.1,hv.2⟩, kw ⟨hx,hy⟩⟩ ⟨γ,ne,e.symm⟩
  rw [γ1,map_one,mul_inv_eq_one] at e
  have q : Offset.adel u * x = Offset.adel v * y := mul_left_cancel e
  have uv : u = v := Subtype.ext (by
    simpa [arch_adel,level_arch ok hx,level_arch ok hy] using congrArg arch q)
  rw [uv] at q
  exact Prod.ext uv (mul_left_cancel q)

end OAI.NumberTheory.Langlands.Plaque.Cal

namespace OAI.NumberTheory.Langlands.MGL

lemma levelOK_levelK {n : ℕ} {F : Type} [Field F] [NumberField F] {b : ℕ} (hb : b ≠ 0) :
    LevelOK (levelK n F b) where
  le := levelK_le_finGL _
  compact := isCompact_levelK ..
  isOpen := isOpen_finLevel n F hb

lemma insertPrime_free {n : ℕ} {F : Type} [Field F] [NumberField F]
    (p : Nat.Primes) (x : AtPrime n F p) (d : AutoSpace n F)
    (h : (insertPrime x)⁻¹ • d = d) : x = 1 := by
  obtain ⟨g,rfl⟩ := toAuto_surjective d
  rw [← toAuto_mul] at h
  obtain ⟨γ,t,e⟩ := toAuto_eq.mp h
  have a (v : FinPlace F) :
      eval v.toPlace (rat γ) * eval v.toPlace g =
      eval v.toPlace g * factorsPrime x v.toPlace := by
    simpa only [map_mul,eval_split_finite,mul_one,eval_insertPrime] using
      congrArg (eval v.toPlace) e
  obtain ⟨q,hq⟩ := exists_ne p
  obtain ⟨v,hv⟩ := FinPlace.p_surjective (K := F) q
  have g1 : γ = 1 := Plaque.Cal.rat_eq_of_eval v.toPlace (by
    specialize a v
    rw [factorsPrime,dite_eq_right (hv ▸ hq),mul_one] at a
    exact mul_right_cancel (a.trans (one_mul _).symm))
  funext w
  specialize a w.val
  rw [factorsPrime,dite_eq_left w.property,g1,map_one,map_one,one_mul] at a
  exact mul_left_cancel (a.symm.trans (mul_one _).symm)

end OAI.NumberTheory.Langlands.MGL
