module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilDeg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Console

/-!
# The cochain construction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open ExtQ
open scoped Classical
namespace Console
variable {G : Mesh} {m : ℤ} {b : Beat m} {Z P : Cord G} {S : Console b Z}
variable {v w : G.V}

lemma Moves.V_val {f} (h : S.Moves v f) (x y) :
    S.c v x (f (S.V v y)) = ∑ z, S.c v z (f (S.e v)) * S.p v x y z := by
  unfold V
  rw [h.comm]
  conv_lhs => rw [h.spanned (S.e v)]
  simp only [comb,map_sum,map_smul,smul_eq_mul,p]

namespace Sound

variable {μ : Dimple P} {s : Hue P} {f : Act P Z} (h : S.Sound μ s f)

abbrev η : Score b P := fun x =>
  ⟨fun v => S.c v x ∘ₗ f v (S.e v), fun g => (h.tone g).choose x⟩

abbrev edge (g : G.E v w) (x) := (h.η x).ari g

lemma silent (g : G.E v w) (x) :
    S.LC x w (S.loose g (h.edge g)) = 0 :=
  S.hush (h.tone g).choose_spec.1 x

lemma geo (v p) :
    f v (S.e v) p = ∑ x, (h.η x).geo v p • S.V v x :=
  (h.moves v p).spanned _

lemma geo_val (v x y p) :
    S.c v x (f v (S.V v y) p) =
      ∑ z, (h.η z).geo v p * S.p v x y z :=
  (h.moves v p).V_val x y

lemma gC_emb (v x p) :
    (h.η x).gC v (emb ℂ p) = (h.η x).geo v p :=
  row_emb ..

lemma geoC (v p) :
    ext₂ ℂ (f v) (S.eC v) p = ∑ x, (h.η x).gC v p • S.VC v x := by
  induction p using induction_emb with
  | emb p =>
    rw [eC,ext₂_emb,h.geo]
    simp only [map_sum,map_smul,gC_emb,VC,Rat.cast_smul_eq_qsmul]
  | add x y hx hy =>
    simp only [map_add,hx,hy,add_smul,Finset.sum_add_distrib]
  | smul a x hx =>
    simp only [map_smul,hx,Finset.smul_sum,smul_eq_mul,mul_smul]

lemma base_val (v x p) :
    S.cC v x (ext₂ ℂ (f v) (S.eC v) p) = (h.η x).gC v p := by
  rw [h.geoC]
  simp only [map_sum,map_smul,coordsVC]
  simp

lemma geoC_val (v x y p) :
    S.cC v x (ext₂ ℂ (f v) (S.VC v y) p) =
      ∑ z, (h.η z).gC v p * S.p v x y z := by
  induction p using induction_emb with
  | emb p =>
    rw [VC,ext₂_emb,cC,row_emb,h.geo_val]
    simp only [gC_emb,Rat.cast_sum,Rat.cast_mul]
  | add x y hx hy =>
    simp only [map_add,hx,hy,add_mul,Finset.sum_add_distrib]
  | smul a x hx =>
    simp only [map_smul,hx,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma lhs (x) (g : G.E v w) (p) :
    S.cC w x (ext₂ ℂ (f w) (Z.fly g (S.eC v)) (P.fly g p)) =
      (h.η x).gC w (P.fly g p) +
      (∑ y, ∑ z, S.p w x y z * ((h.η z).gC w (P.fly g p) * h.edge g y)) +
      if x = b.star then s g p else 0 := by
  have endpt : ext₂ ℂ (f w) (S.loose g (h.edge g)) (P.fly g p) = _ :=
    (h.tone g).choose_spec.2 p
  rw [S.fly_e g (h.edge g)]
  simp only [comb,map_add,map_sum,map_smul,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,endpt,h.base_val,h.geoC_val,coordsVC,smul_eq_mul]
  congr 1
  · simp only [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp

lemma rhs (x) (g : G.E v w) (p) :
    S.cC w x (Z.fly g (ext₂ ℂ (f v) (S.eC v) p)) =
      χ g (b.wt x) * (h.η x).gC v p +
      ∑ y, ∑ z, S.p w x y z * (h.edge g z * (χ g (b.wt y) * (h.η y).gC v p)) := by
  rw [h.geoC]
  simp only [map_sum,map_smul,fly_VC_val (h.silent g),smul_eq_mul,mul_add,Finset.sum_add_distrib]
  congr 1
  · simp; exact mul_comm _ _
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

include h in
theorem audible (sep : ∀ v, ∃ g : G.E v v, Injective (χ g)) : Audible b μ s := by
  have pure (v x y z) : S.p v x y z = b.q x y z := by
    obtain ⟨g,hg⟩ := sep v
    exact S.pure hg (h.silent g) x y z
  refine ⟨h.η, fun x => ⟨?_,?_⟩⟩
  · intro v p r
    change S.c v x (f v (S.e v) (μ v p r)) = _
    rw [h.assoc,h.geo]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h.geo_val,
      pure,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · intro v w g p
    have e := congrArg (S.cC w x) (h.pair.comm g (S.eC v) p)
    rw [h.lhs,h.rhs] at e
    simp only [pure,edge] at e
    simp only [diff11,mul11,mul_sub,Finset.sum_sub_distrib]
    rw [eq_sub_iff_add_eq,sub_add_eq_add_sub,sub_add_eq_add_sub,
      add_right_comm ((h.η x).gC w _),e]
    abel

end Sound

open Common

lemma Moves.short {f} (h : S.Moves v f) (x y) (l : b.wt x ≤ b.wt y) :
    S.c v x (f (S.V v y)) = 0 := by
  rw [h.V_val]
  refine Finset.sum_eq_zero fun z _ => ?_
  have : S.p v x y z = 0 := by
    by_contra hp
    have := S.slope hp
    have := b.pos z
    omega
  rw [this,mul_zero]

theorem nilIndex {I : Type} (f : I → Module.End ℚ (Z v))
    (h : ∀ i, S.Moves v (f i - LinearMap.id)) :
    NilIndex (fun i => (f i).toAddMonoidHom) (m.toNat+1) := by
  suffices ∀ n : ℕ, ∀ z, z = comb (S.V v) (fun x => S.c v x z) →
      (∀ x, b.wt x + n ≤ m → S.c v x z = 0) →
      NilDeg (fun i => (f i).toAddMonoidHom) n z by
    refine fun z i => this _ _ ((h i).spanned z) ?_
    intro x l
    have := b.pos x
    omega
  intro n
  induction n with
  | zero =>
    intro z span hi
    rw [nilDeg_zero,span]
    refine Finset.sum_eq_zero fun x _ => ?_
    beta_reduce
    rw [hi,zero_smul]
    by_cases e : x = b.star
    · rw [e,b.top]; omega
    · have := b.bound x e
      omega
  | succ n ih =>
    intro z span hi i
    refine ih ((f i - LinearMap.id : Module.End ℚ (Z v)) z) ((h i).spanned z) ?_
    intro x hx
    rw [span]
    simp only [comb,map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases l : b.wt x ≤ b.wt y
    · rw [(h i).short _ _ l,mul_zero]
    · rw [hi,zero_mul]
      omega

end Console
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
