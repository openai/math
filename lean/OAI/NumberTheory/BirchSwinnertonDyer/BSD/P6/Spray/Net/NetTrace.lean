module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Net.NetCup
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles
import OAI.NumberTheory.BirchSwinnertonDyer.Covers

/-!
# Trace for Net: sum over fibers
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Plate

namespace Net

variable {X Y X' Y' X'' Y'' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace X''] [TopologicalSpace Y'']
variable {p : Y → X} {q : Y' → X'} {r : Y'' → X''} {f : X → X'} {g : Y → Y'}
variable {A B : Type} [CommRing A] [CommRing B]

/-- Fiber sum for a finite cover. -/
def spill (hf : IsFiniteCover f) (A : Type) [CommRing A] :
    (X → A) →ₗ[A] (X' → A) where
  toFun a y := ∑ᶠ x : f ⁻¹' {y}, a x
  map_add' a b := funext fun y => by
    let := (hf.finite y).fintype
    simp [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
  map_smul' a b := funext fun y => by
    let := (hf.finite y).fintype
    simp [finsum_eq_sum_of_fintype,Finset.mul_sum]

lemma spill_apply (hf : IsFiniteCover f) (a : X → A) (y) :
    spill hf A a y = ∑ᶠ x : f ⁻¹' {y}, a x := by rfl

lemma steady_spill (hf : IsFiniteCover f) (a : X → A) (ha : Steady a) :
    Steady (spill hf A a) := by
  rintro y z ⟨γ⟩
  rw [spill_apply,spill_apply]
  refine finsum_eq_of_bijective _ (hf.isCoveringMap.monodromy_bijective (.mk γ)) ?_
  exact fun x => ha ((hf.isCoveringMap.joined_iff x _).mpr ⟨_,rfl⟩)

lemma spill_pull (h : TopPB g p q f) (hp : IsFiniteCover p) (hq : IsFiniteCover q)
    (a : Y' → A) (x) :
    spill hp A (a ∘ g) x = spill hq A a (f x) := by
  rw [spill_apply, spill_apply]
  exact finsum_eq_of_bijective _ (h.fiber x).bijective (fun _ => rfl)

lemma spill_comp {j : X' → X''} (hf : IsFiniteCover f) (hj : IsFiniteCover j)
    (h : IsFiniteCover (j ∘ f)) (a : X → A) (z) :
    spill h A a z = spill hj A (spill hf A a) z := by
  let e : (Σ y : j ⁻¹' {z}, f ⁻¹' {y.val}) ≃ (j ∘ f) ⁻¹' {z} := {
    toFun u := ⟨u.2,(congrArg j u.2.prop).trans u.1.prop⟩
    invFun x := ⟨⟨f x,x.prop⟩,⟨x,rfl⟩⟩
    left_inv := by rintro ⟨⟨y,_⟩,⟨x,h⟩⟩; change f x = y at h; subst y; rfl
    right_inv _ := rfl
  }
  let := (hj.finite z).fintype
  let := (h.finite z).fintype
  let (y : X') := (hf.finite y).fintype
  simp only [spill_apply, finsum_eq_sum_of_fintype]
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl

lemma spill_coeff (hf : IsFiniteCover f) (a : X → A) (φ : A →+* B) (y) :
    spill hf B (φ ∘ a) y = φ (spill hf A a y) := by
  let := (hf.finite y).fintype
  simp [spill_apply,finsum_eq_sum_of_fintype,map_sum]

lemma tuple_cover (h : TopPB g p q f) (hf : IsFiniteCover f) (I : Type) :
    IsFiniteCover (h.box.map (I := I)) :=
  hf.pull (h.arrayed I).flip

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma delta_sum {n} (a : Tuple p n → A) :
    delta a =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (a ∘ fun t => t.sub i.succAbove) := by
  ext; simp [delta,Finset.sum_apply]

lemma delta_spill (h : TopPB g p q f) (hf : IsFiniteCover f)
    {n} (a : Tuple p n → A) :
    delta (spill (tuple_cover h hf _) A a) =
      spill (tuple_cover h hf _) A (delta a) := by
  rw [delta_sum,delta_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg _ (funext fun t => (spill_pull (h.arrayed_sub i.succAbove).flip _ _ a t).symm)


variable (h : TopPB g p q f) (hf : IsFiniteCover f)

/-- Trace from a Cartesian square of finite covers. Actually only need base map
to be finite cover. -/
def «trace» (h : TopPB g p q f) (hf : IsFiniteCover f) (A : Type) [CommRing A] :
    (Net p A).Hom (Net q A) :=
  transform (fun _ => (spill (tuple_cover h hf _) A).toAddMonoidHom)
    (fun _ _ => steady_spill (tuple_cover h hf _) _) (fun _ _ => delta_spill h hf _)

lemma val_trace_spill (c : Net p A) (n t) :
    val (Net.trace h hf A c) n t = spill (tuple_cover h hf _) A (val c n) t := by
  rw [Net.trace,val_transform]; rfl

lemma val_trace_tuple (c : Net p A) (n t) :
    val (Net.trace h hf A c) n t = ∑ᶠ u : h.box.map ⁻¹' {t}, val c n u := by
  rw [val_trace_spill, spill_apply]

lemma val_trace (c : Net p A) (n t) :
    val (Net.trace h hf A c) n t = ∑ᶠ x : f ⁻¹' {t.x}, val c n (h.sprig t x x.prop) := by
  rw [val_trace_tuple]
  refine finsum_eq_of_bijective _ ((h.arrayed _).flip.fiber t).bijective ?_
  rintro ⟨u,e⟩
  change h.box.map u = t at e
  subst t
  exact congrArg (val c n) (h.sprig_map u).symm


lemma linear_trace : (Net.trace h hf A).Linear A := by
  intro a c
  apply ext; intro n t
  let := (hf.finite t.x).fintype
  simp [val_trace,finsum_eq_sum_of_fintype,Finset.mul_sum]

lemma coeff_trace (φ : A →+* B) (c : Net p A) :
    coeff q φ (Net.trace h hf A c) = Net.trace h hf B (coeff p φ c) := by
  apply ext; intro n t
  let := (hf.finite t.x).fintype
  simp [val_trace,finsum_eq_sum_of_fintype,map_sum]

lemma trace_comp {f' : X' → X''} {g' : Y' → Y''}
    (h' : TopPB g' q r f') (hf' : IsFiniteCover f') (k : IsFiniteCover (f' ∘ f))
    (a : Net p A) :
    Net.trace (h.paste_horiz h') k A a = Net.trace h' hf' A (Net.trace h hf A a) := by
  apply ext; intro n t
  rw [val_trace_spill,val_trace_spill, funext (val_trace_spill h hf a n)]
  exact spill_comp (tuple_cover h hf _) (tuple_cover h' hf' _) (tuple_cover (h.paste_horiz h') k _) _ _


lemma trace_cup_left (a : Net p A) (b : Net q A) :
    cup q A (Net.trace h hf A a) b =
      Net.trace h hf A (cup p A a (pull h.box A b)) := by
  apply ext; intro n t
  rw [val_cup_sum,val_trace]
  simp only [val_cup_sum,val_trace,val_pull]
  let := (hf.finite t.x).fintype
  simp only [Arrayed.sub_x, finsum_eq_sum_of_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [TopPB.sub_sprig,TopPB.map_sprig]

lemma trace_cup_right (a : Net q A) (b : Net p A) :
    cup q A a (Net.trace h hf A b) =
      Net.trace h hf A (cup p A (pull h.box A a) b) := by
  apply ext; intro n t
  rw [val_cup_sum,val_trace]
  simp only [val_cup_sum,val_trace,val_pull]
  let := (hf.finite t.x).fintype
  simp only [Arrayed.sub_x, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [TopPB.sub_sprig,TopPB.map_sprig]

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {s : V → U}

/-- Pull-through, Cartesian square of squares. -/
lemma trace_pull {f' : X'' → U} {g' : Y'' → V}
    (h' : TopPB g' r s f') (hf' : IsFiniteCover f')
    (l : Boxed p r) (l' : Boxed q s)
    (sq : TopPB l.f f f' l'.f) (w : ∀ y, g' (l.g y) = l'.g (g y))
    (a : Net r A) :
    Net.trace h hf A (pull l A a) = pull l' A (Net.trace h' hf' A a) := by
  apply ext; intro n t
  rw [val_trace,val_pull,val_trace]
  refine finsum_eq_of_bijective _ (sq.fiber t.x).bijective ?_
  intro x
  rw [val_pull]
  apply congrArg (val a n)
  symm
  apply h'.sprig_eq
  · rfl
  intro i
  change g' (l.g _) = l'.g _
  rw [w,h.sprig_v]


lemma trace_dye (a : X → A) (ha : Steady a) :
    Net.trace h hf A (dye p a ha) = dye q (spill hf A a) (steady_spill hf a ha) := by
  apply ext_deg 0 ((Net.trace h hf _).graded (deg_dye ..)) (deg_dye ..)
  intro t
  simp [val_trace,spill_apply]

lemma trace_id (cp : Continuous p) (hi : IsFiniteCover (id : X → X)) (a : Net p A) :
    Net.trace (TopPB.refl cp) hi A a = a := by
  apply ext; intro n t
  let x : id ⁻¹' {t.x} := ⟨_,rfl⟩
  rw [val_trace, finsum_eq_single _ x]
  · rw [show (TopPB.refl cp).sprig t x x.prop = t from (TopPB.refl cp).sprig_map t]
  · exact fun y hy => (hy (Subtype.ext y.prop)).elim

end Net
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
