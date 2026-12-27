module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Proof.Prime
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv
import Mathlib.Algebra.Field.ZMod


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter Topology Count
open scoped ENNReal

namespace CountCat.Proof

section Progressions

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def prog (m : ℕ) (v : G) (i : ZMod m) : G :=
  i.val • v

private theorem defect_prog (m : ℕ) [NeZero m] (v : G) :
    (Set.range (defect (prog m v))).ncard ≤ 2 := by
  let w (e : Fin 2) := -((e.val * m) • v)
  have hw : (Set.range w).ncard ≤ 2 := by
    simpa using (Set.ncard_image_le (f:=w) Set.finite_univ)
  apply le_trans (Set.ncard_le_ncard _ (Set.finite_range w)) hw
  rintro _ ⟨⟨i,j⟩,rfl⟩
  obtain ⟨e,he⟩ := carry i j
  use e
  dsimp only [defect,prog,w]
  rw [← add_smul,← he,add_smul]
  abel

variable {p : ℕ} [Fact p.Prime]

theorem nsmul_inj {n : ℕ} (hn : 0 < n) (hp : n < p) :
    Function.Injective (fun x : ZMod p => n • x) := by
  intro x y h
  dsimp only at h
  rw [nsmul_eq_mul,nsmul_eq_mul] at h
  exact mul_left_cancel₀
    (mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn hp)) h

/-- Avoid an arbitrary obstruction set with positive differences. -/
private theorem avoid (S : Set (ZMod p)) (hS : S.Nonempty) :
    ∃ (m : ℕ) (v : ZMod p), 0 < m ∧ m ≤ p ∧ p ≤ m * S.ncard ∧
      ∀ i j, i.val < j.val → prog m v j - prog m v i ∉ S := by
  let k := (p-1) / S.ncard
  have hp : 0 < p := (Fact.out (p:=p.Prime)).pos
  have hk : k < p := (Nat.div_le_self ..).trans_lt (by omega)
  have hex : ∃ v, ∀ d : Fin k, (d.val+1) • v ∉ S := by
    by_contra! h
    choose d hd using h
    let r v : Fin k × S := (d v,⟨_,hd v⟩)
    have hi : Function.Injective r := by
      intro x y e
      have e1 : d x = d y := congrArg Prod.fst e
      have e2 := congrArg (fun z => z.2.val) e
      dsimp only [r] at e2
      rw [e1] at e2
      exact nsmul_inj (Nat.succ_pos (d y).val) (by omega) e2
    have hc := Nat.card_le_card_of_injective r hi
    rw [card_zmod,Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq] at hc
    have := hc.trans (Nat.div_mul_le_self ..)
    omega
  obtain ⟨v,hv⟩ := hex
  refine ⟨k+1,v,Nat.succ_pos _,hk,?_,?_⟩
  · rw [mul_comm]
    have h : p-1 < S.ncard * (k+1) :=
      Nat.lt_mul_div_succ _ ((Set.ncard_pos S.toFinite).mpr hS)
    omega
  · intro i j h
    have hj := ZMod.val_lt j
    let d : Fin k := ⟨j.val - i.val - 1, by omega⟩
    have e : j.val = d.val+1+i.val := by dsimp [d]; omega
    rw [prog,prog,e,add_smul,add_sub_cancel_right]
    exact hv d

/-- Preimage bound from coding a small-output input together with a
section representative by their sum, the output, and an additive defect. -/
private theorem preimage [Finite G] (f : G → H)
    (S : Set G) (hs : ∀ u ∈ S, -f u ∈ Set.range (defect f)) :
    S.ncard * (Set.range f).ncard ≤
      Nat.card G * ((Set.range (defect f)).ncard * (Set.range (defect f)).ncard) := by
  let D := Set.range (defect f)
  have : Finite D := (Set.finite_range _).to_subtype
  choose j hj using fun y : Set.range f => y.property
  let r (z : S × Set.range f) : G × D × D :=
    (z.1.val + j z.2,⟨_,hs _ z.1.property⟩,
      ⟨defect f (z.1.val,j z.2),⟨_,rfl⟩⟩)
  have eq (z : S × Set.range f) :
      f (r z).1 + (r z).2.1.val - (r z).2.2.val = z.2.val := by
    dsimp only [r,defect]
    rw [hj]; abel
  have hi : Function.Injective r := by
    intro z w e
    have e2 : z.2 = w.2 := Subtype.ext (by rw [← eq,← eq,e])
    have e1 := congrArg Prod.fst e
    dsimp only [r] at e1
    rw [e2] at e1
    exact Prod.ext (Subtype.ext (add_right_cancel e1)) e2
  simpa only [Nat.card_prod,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective r hi

private theorem extract_finite (f : ZMod p → G) :
    ∃ (m : ℕ) (v : ZMod p), 0 < m ∧ m ≤ p ∧
      (Set.range f).ncard ≤
        m * ((Set.range (defect f)).ncard * (Set.range (defect f)).ncard) ∧
      Function.Injective (f ∘ prog m v) := by
  let S := {u | - f u ∈ Set.range (defect f)}
  have mem {x y} (e : f x = f y) : y-x ∈ S := by
    refine ⟨(y-x,x),?_⟩
    dsimp only [defect]
    rw [sub_add_cancel,e]
    abel
  have hS : S.Nonempty := ⟨_,mem (rfl : f 0 = _)⟩
  obtain ⟨m,v,hm,hle,hp,hv⟩ := avoid S hS
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,v,hm,hle,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ ((Set.ncard_pos S.toFinite).mpr hS)
    apply (preimage f S (fun _ h => h)).trans
    rw [card_zmod, ← mul_assoc _ m,mul_comm _ m]
    exact Nat.mul_le_mul_right _ hp
  · intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (hv _ _ h (mem e)).elim
    · exact ZMod.val_injective _ h
    · exact (hv _ _ h (mem e.symm)).elim

private theorem extend_finite [Finite G] (f : G → ZMod p) (hi : Function.Injective f) :
    ∃ (m : ℕ) (v : ZMod p), 0 < m ∧ m ≤ p ∧
      p ≤ m * (Nat.card G * (Set.range (defect f)).ncard) ∧
      Function.Injective (fun z : G × ZMod m => f z.1 + prog m v z.2) := by
  let φ (z : G × Set.range (defect f)) := f z.1 + z.2.val
  let S := Set.range φ
  have mem x y : f x - f y ∈ S := by
    refine ⟨(x-y,⟨defect f (x-y,y),⟨_,rfl⟩⟩),?_⟩
    dsimp only [φ,defect]
    rw [sub_add_cancel]
    abel
  obtain ⟨m,v,hm,hle,hp,hv⟩ := avoid S ⟨_,mem 0 0⟩
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,v,hm,hle,?_,?_⟩
  · apply hp.trans
    apply Nat.mul_le_mul_left
    simpa [S,Nat.card_coe_set_eq] using Set.ncard_image_le (f:=φ) Set.finite_univ
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    have eq : prog m v j - prog m v i = f x - f y := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm]
      exact e.symm
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (hv _ _ h (by rw [eq]; exact mem ..)).elim
    · obtain rfl := ZMod.val_injective _ h
      exact Prod.ext (hi (add_right_cancel e)) rfl
    · exact (hv _ _ h (by rw [← neg_sub,eq,neg_sub]; exact mem ..)).elim

end Progressions

section Columns

variable {σ : Scale} {X Y : CountCat σ}

private theorem prog_arrow (p : Orders σ) (X : CountCat σ) (v : ∀ n, X n) :
    ∃ t : p.obj ⟶ X, Rep t (fun n => prog (p n) (v n)) := by
  apply almostAdd_iff.mp
  exact le_antisymm
    ((rate_mono (Eventually.of_forall fun n => defect_prog (p n) (v n))).trans
      (rate_const σ 2).le) zero_le

private def Embedded (u : X ⟶ Y) : Prop :=
  ∃ f, Rep u f ∧ ∀ n, Function.Injective (f n)

private theorem extract (p : Orders σ) (hp : ∀ n, (p n).Prime) (u : p.obj ⟶ Y) :
    ∃ (Z : CountCat σ) (t : Z ⟶ p.obj),
      mass u ≤ mass (t ≫ u) ∧ Embedded (t ≫ u) := by
  obtain ⟨f,hf⟩ := exists_rep u
  have : ∀ n, Fact (p n).Prime := fun n => ⟨hp n⟩
  choose m v hm hle hr hi using fun n => extract_finite (f n)
  let q : Orders σ :=
    ⟨m,hm,ne_top_of_le_ne_top p.bounded (rate_mono (Eventually.of_forall hle))⟩
  obtain ⟨t,ht⟩ := prog_arrow q p.obj v
  refine ⟨q.obj,t,?_,_,ht.comp hf,hi⟩
  rw [mass_rep hf,mass_of_inj (ht.comp hf) hi,q.weight_obj]
  let D n := (Set.range (defect (f n))).ncard
  have hD : rate σ D = 0 := hf.almostAdd
  apply (rate_mono (Eventually.of_forall hr)).trans
  apply (rate_mul_le σ m _).trans
  apply (add_le_add le_rfl (rate_mul_le σ D D)).trans
  rw [hD,zero_add,add_zero]

private theorem extend (p : Orders σ) (hp : ∀ n, (p n).Prime) (u : X ⟶ p.obj)
    (hu : Embedded u) :
    ∃ r, u ≫ r = 𝟙 X := by
  obtain ⟨f,hf,hi⟩ := hu
  have : ∀ n, Fact (p n).Prime := fun n => ⟨hp n⟩
  choose m v hm hle hr he using fun n => extend_finite (f n) (hi n)
  let q : Orders σ :=
    ⟨m,hm,ne_top_of_le_ne_top p.bounded (rate_mono (Eventually.of_forall hle))⟩
  obtain ⟨t,ht⟩ := prog_arrow q p.obj v
  let Z := q.obj
  let b := X.prodBicone Z
  let w := b.fst ≫ u + b.snd ≫ t
  have hw : IsIso w := by
    apply iso_of_inj (((prodFst_rep X Z).comp hf).add ((prodSnd_rep X Z).comp ht)) he
    rw [p.weight_obj,weight_prod,add_comm]
    change rate σ p ≤ q.obj.weight + X.weight
    rw [q.weight_obj]
    apply (rate_mono (Eventually.of_forall hr)).trans
    apply (rate_mul_le σ m _).trans
    apply add_le_add le_rfl
    let D n := (Set.range (defect (f n))).ncard
    have hD : rate σ D = 0 := hf.almostAdd
    apply (rate_mul_le σ _ D).trans
    rw [hD,add_zero]
    exact le_rfl
  have e : b.inl ≫ w = u := by simp [w,Preadditive.comp_add]
  exact ⟨inv w ≫ b.fst, by rw [← e]; simp⟩

private theorem factor_prime
    (p q : Orders σ) (hp : ∀ n, (p n).Prime) (hq : ∀ n, (q n).Prime)
    (u : p.obj ⟶ q.obj) :
    ∃ (Z : CountCat σ) (a : p.obj ⟶ Z) (b : Z ⟶ q.obj),
      a ≫ b = u ∧ IsSplitEpi a ∧ IsSplitMono b := by
  obtain ⟨Z,t,hm,ht⟩ := extract p hp u
  obtain ⟨r,hr⟩ := extend q hq _ ht
  refine ⟨Z,u ≫ r,t ≫ u,?_,.mk' ⟨t,by rw [← Category.assoc,hr]⟩,.mk' ⟨r,hr⟩⟩
  apply hom_ext
  intro I x
  obtain ⟨z,e⟩ := span_column u t hm I x
  rw [app_comp,app_comp I u r, ← e, ← app_comp I _ r,hr,app_id]

/-- Every arrow factors as split epi then split mono. -/
theorem factor (u : X ⟶ Y) :
    ∃ (Z : CountCat σ) (a : X ⟶ Z) (b : Z ⟶ Y),
      a ≫ b = u ∧ IsSplitEpi a ∧ IsSplitMono b := by
  obtain ⟨p,hp,-,e⟩ := exists_prime X 0
  obtain ⟨q,hq,-,g⟩ := exists_prime Y 0
  obtain ⟨e⟩ := e
  obtain ⟨g⟩ := g
  obtain ⟨Z,a,b,h,ha,hb⟩ := factor_prime p q hp hq (e.inv ≫ u ≫ g.hom)
  refine ⟨Z,e.hom ≫ a,b ≫ g.inv,?_,inferInstance,inferInstance⟩
  rw [Category.assoc,← Category.assoc a,h]; simp

end Columns

section Laws

variable {σ : Scale} {X Y : CountCat σ}

open BSD.SharedCat

lemma zero_weight : IsZero X ↔ X.weight = 0 := by
  rw [IsZero.iff_id_eq_zero, ← mass_id]
  constructor
  · intro h; rw [h,mass_zero]
  · intro h
    exact hom_ext_universal (Reduced.charge_eq_zero.mp h)

private lemma products (σ : Scale) : HasFiniteProducts (CountCat σ) := by
  let p : Orders σ :=
    ⟨fun _ => 1,fun _ => Nat.one_pos,by rw [rate_const]; exact ENNReal.zero_ne_top⟩
  have : HasZeroObject (CountCat σ) :=
    ⟨p.obj,zero_weight.mpr (p.weight_obj.trans (rate_const σ 1))⟩
  have : HasBinaryBiproducts (CountCat σ) :=
    ⟨fun _ _ => .mk ⟨_,prodBiconeIsBilimit ..⟩⟩
  exact hasFiniteProducts_of_has_binary_and_terminal

private lemma ginv (u : X ⟶ Y) : HasGInv u := by
  obtain ⟨_,_,_,rfl,_,_⟩ := factor u
  exact HasGInv.comp_of_split ..

theorem split (u : X ⟶ Y) : ∃ g, u ≫ g ≫ u = u := ginv u

private lemma idem (σ : Scale) : IsIdempotentComplete (CountCat σ) := by
  constructor
  intro X u h
  obtain ⟨Y,e,i,rfl,_,_⟩ := factor u
  refine ⟨Y,i,e,?_,rfl⟩
  rw [← cancel_mono i,Category.id_comp,← cancel_epi e,Category.assoc i,
    ← Category.assoc e,h]

theorem abelian_laws (σ : Scale) :
    HasFiniteProducts (CountCat σ) ∧ HasKernels (CountCat σ) ∧ HasCokernels (CountCat σ) ∧
    IsNormalMonoCategory (CountCat σ) ∧ IsNormalEpiCategory (CountCat σ) := by
  have := idem σ
  have hk : HasKernels (CountCat σ) := ⟨fun u => (ginv u).hasKernel⟩
  have hc : HasCokernels (CountCat σ) := ⟨fun u => (ginv u).hasCokernel⟩
  refine ⟨products σ,hk,hc,⟨?_⟩,⟨?_⟩⟩
  · intro X Y u h
    have he : AbsKernel u (cokernel.π u) :=
      ⟨(ginv u).cokernel.toAbsExact,h⟩
    exact ⟨_,_,_,he.isLimit⟩
  · intro X Y u h
    have he : AbsCokernel (kernel.ι u) u :=
      ⟨(ginv u).kernel.toAbsExact,h⟩
    exact ⟨_,_,_,he.isColimit⟩

theorem linear_rat (σ : Scale) : Nonempty (Linear ℚ (CountCat σ)) := by
  refine ⟨ratLinear ?_⟩
  intro n hn X
  obtain ⟨p,hp,hlt,⟨e⟩⟩ := exists_prime X n
  have : ∀ k, Fact (p k).Prime := fun k => ⟨hp k⟩
  have : IsIso (n • 𝟙 p.obj) :=
    iso_of_inj (Rep.id.nsmul n) (fun k => nsmul_inj (Nat.pos_of_ne_zero hn) (hlt k)) le_rfl
  have h : n • 𝟙 X = e.hom ≫ (n • 𝟙 p.obj) ≫ e.inv := by simp
  rw [h]
  infer_instance

end Laws

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Proof
