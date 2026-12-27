module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil.Field
import Mathlib.RingTheory.Trace.Basic

/-! Rate comparison along a finite field extension. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Ordinary

open Filter Module
open scoped ENNReal

variable {K : FieldOfWork} {E : P2.Level}

section Algebra


structure Chart (K : FieldOfWork) (E : P2.Level) where
  le : K.K ≤ E.toIntermediateField
  d : ℕ
  pos : 0 < d
  deg : degree (work E) = degree K * d
  b : Fin d → E
  proj : Fin d → Qbar → Qbar
  mem (j x) : x ∈ E.toIntermediateField → proj j x ∈ K.K
  combine (x) : x ∈ E.toIntermediateField → ∑ j, (b j : Qbar) * proj j x = x
  split (x : Fin d → Qbar) (h : ∀ j, x j ∈ K.K) (j) :
    proj j (∑ i, (b i : Qbar) * x i) = x j
  expansion (j) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → E) (g : ι → Gal(Qbar/ℚ)),
      (∀ i x, x ∈ K.K → g i x = x) ∧
      ∀ x, proj j x = ∑ i, (c i : Qbar) * g i x

private lemma chart_aux (R T : Type) [Field R] [Field T] [NumberField R] [NumberField T]
    [IsGalois ℚ T] [Algebra R T] [Algebra R Qbar] [Algebra T Qbar] [IsScalarTower R T Qbar] :
    ∃ (d : ℕ) (b : Fin d → T) (proj : Fin d → Qbar → Qbar),
      0 < d ∧ degree T = degree R * d ∧
      (∀ x : T, ∀ j, proj j (algebraMap T Qbar x) ∈ Set.range (algebraMap R Qbar)) ∧
      (∀ x : T, ∑ j, algebraMap T Qbar (b j) * proj j (algebraMap T Qbar x) = algebraMap T Qbar x) ∧
      (∀ x : Fin d → R, ∀ j,
        proj j (∑ i, algebraMap T Qbar (b i) * algebraMap R Qbar (x i)) =
          algebraMap R Qbar (x j)) ∧
      ∀ j, ∃ (ι : Type) (_ : Fintype ι) (c : ι → T) (g : ι → Gal(Qbar/ℚ)),
        (∀ i x, g i (algebraMap R Qbar x) = algebraMap R Qbar x) ∧
        ∀ x, proj j x = ∑ i, algebraMap T Qbar (c i) * g i x := by
  have : IsGalois R T := IsGalois.tower_top_of_isGalois ℚ R T
  let b := Module.finBasis R T
  have : IsGalois R Qbar := IsGalois.tower_top_of_isGalois ℚ R Qbar
  let g (σ : Gal(T/R)) := (σ.liftNormal Qbar).restrictScalars ℚ
  let c j (σ : Gal(T/R)) := σ (b j)
  let proj j (x : Qbar) := ∑ σ, algebraMap T Qbar (c j σ) * g σ x
  have e (j) (x : T) :
      proj j (algebraMap T Qbar x) = algebraMap R Qbar (b.traceDual.equivFun x j) := by
    rw [IsScalarTower.algebraMap_apply R T Qbar,Basis.equivFun_apply,
      Basis.traceDual_repr_apply,Algebra.traceForm_apply,
      mul_comm x,trace_eq_sum_automorphisms,map_sum]
    simp only [proj,c,g,AlgEquiv.restrictScalars_apply,AlgEquiv.liftNormal_commutes,map_mul]
  have f (x : Fin (finrank R T) → R) :
      algebraMap T Qbar (b.traceDual.equivFun.symm x) =
        ∑ j, algebraMap T Qbar (b.traceDual j) * algebraMap R Qbar (x j) := by
    simp only [Basis.equivFun_symm_apply,map_sum,Algebra.smul_def,map_mul,
      IsScalarTower.algebraMap_apply R T Qbar,mul_comm]
  exact ⟨_,b.traceDual,proj,Module.finrank_pos,(Module.finrank_mul_finrank ℚ R T).symm,
    by simp only [e,Set.mem_range_self,implies_true],
    by simp only [e,← f,LinearEquiv.symm_apply_apply,implies_true],
    by simp only [← f,e,LinearEquiv.apply_symm_apply,implies_true],
    fun j => ⟨_,inferInstance,c j,g,fun σ => (σ.liftNormal Qbar).commutes,fun _ => rfl⟩⟩

lemma chart (he : K.K ≤ E.toIntermediateField) : Nonempty (Chart K E) := by
  let := (IntermediateField.inclusion he).toRingHom.toAlgebra
  have : IsScalarTower K E Qbar := .of_algebraMap_eq (fun _ => rfl)
  obtain ⟨d,b,proj,hp,hd,hm,hc,hs,h⟩ := chart_aux K E
  refine ⟨⟨he,d,hp,hd,b,proj,?_,fun x hx => hc ⟨x,hx⟩,
    fun x hx => hs (fun j => ⟨_,hx j⟩), ?_⟩⟩
  · intro j x hx
    obtain ⟨y,e⟩ := hm ⟨x,hx⟩ j
    exact (show (y : Qbar) = proj j x from e) ▸ y.prop
  · intro j
    obtain ⟨ι,_,c,g,h,h'⟩ := h j
    exact ⟨ι,inferInstance,c,g,fun i x hx => h i ⟨x,hx⟩,h'⟩

end Algebra

variable {I D : Type} {s : I → Slot} {G : Bases s} {p : Pole}
  {L : ℕ → Type} {c : D → Condition s} {u : P2.Factorial}

namespace Chart
variable (B : Chart K E)

lemma proj_add (j) (x y) : B.proj j (x+y) = B.proj j x + B.proj j y := by
  obtain ⟨ι,_,c,g,-,h⟩ := B.expansion j
  simp only [h,map_add,mul_add,Finset.sum_add_distrib]

def part (j : Fin B.d) : Lists G L →+ Lists G L where
  toFun a n i m := B.proj j (a n i m)
  map_zero' := by
    ext
    exact (by simpa using B.proj_add j 0 0 : B.proj j 0 = 0)
  map_add' _ _ := by ext; exact B.proj_add ..

abbrev Many (L : ℕ → Type) (n) := Fin B.d → L n

def pack : Lists G L →+ Lists G (B.Many L) where
  toFun a n i m := ∑ j, (B.b j : Qbar) * a n (i j) m
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]

variable [∀ n, Fintype (L n)]

omit [∀ n, Fintype (L n)] in
private lemma upper {W : Type} [Finite W] (a : Lists G L) (n)
    (f : W → Frame s G n → Qbar)
    (h : ∀ i, ∃ x, f x = a n i) : count a n ≤ Nat.card W :=
  calc
    _ ≤ (Set.range f).ncard := Set.ncard_le_ncard (by rintro _ ⟨i,rfl⟩; exact h i)
    _ ≤ Nat.card W := by
      rw [← Set.image_univ,← Set.ncard_univ]
      exact Set.ncard_image_le Set.finite_univ

lemma count_pack_le (a : Lists G L) (n) : count (B.pack a) n ≤ count a n ^ B.d := by
  have : Nat.card (Fin B.d → Set.range (a n)) = count a n ^ B.d := by
    rw [Nat.card_pi]
    simp [count]
  rw [← this]
  exact upper _ _ (fun x m => ∑ j, (B.b j : Qbar) * (x j).val m)
    fun i => ⟨fun j => ⟨_,Set.mem_range_self (i j)⟩,rfl⟩


lemma le_count_pack (a : Lists G L) (n) (h : ∀ i m, a n i m ∈ K.K) :
    count a n ^ B.d ≤ count (B.pack a) n := by
  let f (x : Fin B.d → Set.range (a n)) m := ∑ j, (B.b j : Qbar) * (x j).val m
  have hf (x : Fin B.d → Set.range (a n)) (j m) :
      (x j).val m = B.proj j (f x m) := by
    refine (B.split (fun j => (x j).val m) (fun i => ?_) j).symm
    obtain ⟨k,hk⟩ := (x i).prop
    rw [← hk]
    exact h k m
  have : Function.Injective f := by
    intro x y e
    exact funext fun j => Subtype.ext (funext fun m => by rw [hf,hf,e])
  calc
    _ = (Set.range f).ncard := by
      rw [Set.ncard_range_of_injective this,Nat.card_pi]
      simp [count]
    _ ≤ _ := by
      refine Set.ncard_le_ncard ?_
      rintro _ ⟨x,rfl⟩
      choose i hi using fun j => (x j).prop
      exact ⟨i, funext fun m => Finset.sum_congr (Eq.refl Finset.univ) fun j _ =>
        congrArg ((B.b j : Qbar) * ·) (congrFun (hi j) m)⟩

lemma le_count_parts (a : Lists G L) (n) (h : ∀ i m, a n i m ∈ E.toIntermediateField) :
    ∃ j, count a n ≤ count (B.part j a) n ^ B.d := by
  have : Nonempty (Fin B.d) := ⟨⟨0,B.pos⟩⟩
  obtain ⟨j,-,hj⟩ := Finset.exists_max_image _ (fun j => count (B.part j a) n) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  calc
    _ ≤ Nat.card (∀ j, Set.range (B.part j a n)) :=
      upper _ _ (fun x m => ∑ j, (B.b j : Qbar) * (x j).val m) fun i =>
        ⟨fun _ => ⟨_,Set.mem_range_self i⟩, funext fun m => B.combine _ (h i m)⟩
    _ ≤ ∏ _k : Fin B.d, count (B.part j a) n := by
      simp only [Nat.card_pi, Nat.card_coe_set_eq]
      exact _root_.Finset.prod_le_prod hj
    _ = _ := by simp

lemma vanish_sum {P : Pencil} {G : P.Splitting} {x : P.Point} {r d}
    {ι : Type} [Fintype ι] (b : ι → Qbar) (a : ι → G.Mon d → Qbar)
    (h : ∀ j, P.Vanishes G x r (a j)) :
    P.Vanishes G x r (fun g => ∑ j, b j * a j g) := by
  rw [show (fun g => ∑ j, b j * a j g) = ∑ j, b j • a j by ext; simp]
  exact (Pencil.vanishing G x r d).sum_mem fun j _ => Submodule.smul_mem _ _ (h j)

lemma transfer_pack :
    Transfer K K (work E) u.u (B.pack (G := G) (L := L)) where
  neglig {a} h := by
    exact le_antisymm ((le_pow B.pos B.deg (.of_forall (B.count_pack_le a))).trans_eq h) bot_le
  bounded {p a} _ h :=
    bounded_combine (a := fun j n (i : B.Many L n) => a n (i j)) B.b fun j =>
      (h.extend (K := work E) B.le).reindex (L' := B.Many L) (fun _ i => i j)
  vanish {i x t a} _ h := by
    classical
    refine h.mono fun n hn k m => ?_
    exact vanish_sum (fun j => (B.b j : Qbar))
      (fun j g => a n (k j) (Function.update m i g)) (fun j => hn (k j) m)


lemma transfer_part (hg : ∀ i, (G i).Over K.K) (j) :
    Transfer K (work E) K u.u (B.part (G := G) (L := L) j) where
  neglig {a} h := by
    refine rate_zero B.pos B.deg h fun n => ?_
    unfold count
    rw [← Nat.card_coe_set_eq (Set.range (a n))]
    exact upper _ _ (fun x m => B.proj j (x.val m))
      (fun i => ⟨⟨_,Set.mem_range_self i⟩,rfl⟩)
  bounded {p a} hp h := by
    refine BoundedAt.field (F := work E) ?_ (h.1.mono fun n hn i m => B.mem j _ (hn i m))
    obtain ⟨ι,_,c,g,hg,he⟩ := B.expansion j
    change BoundedAt _ _ _ _ (fun n i m => B.proj j (a n i m))
    simp_rw [he]
    exact bounded_combine (a := fun i n k m => g i (a n k m)) c
      (fun i => h.galois hp _ (hg i))
  vanish {i x t a} hx h := by
    classical
    obtain ⟨ι,_,c,g,hσ,he⟩ := B.expansion j
    refine h.mono fun n hn k m => ?_
    change (s i).P.Vanishes _ _ _ (fun l => B.proj j (a n k (Function.update m i l)))
    simp_rw [he]
    exact vanish_sum _ (fun j l => g j (a n k (Function.update m i l)))
      fun j => Pencil.vanish_galois (hg i) hx (hn k m) (g j) (hσ j)


end Chart

lemma descend (he : K.K ≤ E.toIntermediateField)
    (hg : ∀ i, (G i).Over K.K) (hp : Over p K) (hc : ∀ i, Ready K (c i))
    {r} (h : IsGreatest (rates u.u (work E) G p c) r) :
    IsGreatest (rates u.u K G p c) r := by
  obtain ⟨B⟩ := chart he
  have upper : r ∈ upperBounds (rates u.u K G p c) := by
    rintro _ ⟨L,_,a,rfl,(ha : Good u.u K G p c a)⟩
    exact (pow_le B.pos B.deg (ha.1.1.mono fun n hn => B.le_count_pack a n hn)).trans
      (h.2 (B.transfer_pack.good hp hc ha).mem)
  refine ⟨?_,upper⟩
  obtain ⟨L,_,a,rfl,(ha : Good u.u (work E) G p c a)⟩ := h.1
  obtain ⟨j,hj⟩ : ∃ j, ∀ᶠ n in u.f, count a n ≤ count (B.part j a) n ^ B.d :=
    Ultrafilter.eventually_exists_iff.mp (ha.1.1.mono fun n hn => B.le_count_parts a n hn)
  have hp := ((B.transfer_part hg j).good hp hc ha).mem
  rwa [le_antisymm (le_pow B.pos B.deg hj) (upper hp)]

end Ordinary
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
