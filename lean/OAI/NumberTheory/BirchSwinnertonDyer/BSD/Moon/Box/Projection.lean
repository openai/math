module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.AC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# Testing cocartesianness against all twists
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section

namespace BSD.Moon.Box

open CategoryTheory Function

variable {X Y : Land} {p : Nat.Primes} {A A' C : Box X} {B : Box Y}

theorem CoreIso.comp {s : A ⟶ A'} {t : A' ⟶ C} (h : CoreIso p s) (k : CoreIso p t) :
    CoreIso p (s ≫ t) := by
  unfold CoreIso at *
  rw [whiskerLeft_comp]
  infer_instance

theorem CoreIso.of_isIso (s : A ⟶ A') [IsIso s] : CoreIso p s := by
  unfold CoreIso; infer_instance

theorem coreIso_leftUnitor : CoreIso p (leftUnitor p A) := by
  unfold CoreIso; infer_instance

section twist

variable (v : X.Inv p) (j : ℤ)

theorem twist_bijective' (a : Primary p A) :
    Bijective (whiskerLeft (B := A) (B' := C) p (Tate v j)) := by
  rw [← Function.Bijective.of_comp_iff _ (leftUnitor_universal (B := C) a)]
  have h :
      whiskerLeft p (Tate v j) ∘ post (A := A) (leftUnitor p C) =
      post (Tate v j ◁[p] leftUnitor p C) ∘ whiskerLeft p (Tate v j) := by
    ext; simp
  rw [h]
  exact (bij_post ..).comp (twist_bijective v j a (primary_tensor p _ _))

theorem twist_surj (a : Primary p A) :
    ∃ C, Primary p C ∧ ∃ s : twist v j C ⟶ A, Deg 0 s ∧ IsIso s := by
  have := isIso_untwist v (j + -j) (add_neg_cancel j) a
  exact ⟨_,primary_twist v (-j) A,
    twistAdd v j (-j) A ≫ untwist v _ A (add_neg_cancel j),
    (deg_twistAdd ..).compR (deg_untwist ..), inferInstance⟩

end twist

variable {f : Y ⟶ X} {e : B ⟶ pull f A} {k : ℤ}

private theorem cocart_of_cover (a : Primary p A) (b : Primary p B)
    (de : Deg k e)
    (h : ∀ T, ∃ C, Bijective (cocartMap (C := C) f e) ∧ ∃ s : C ⟶ T, CoreIso p s) :
    Cocart f e k := by
  refine ⟨de,fun T => ?_⟩
  obtain ⟨C,u,s,hs⟩ := h T
  rw [← Bijective.of_comp_iff _ (hs.post_bijective a)]
  have w : (fun t => e ≫ pb f t) ∘ post s =
      post (pb f s) ∘ cocartMap f e := by ext; simp
  rw [w]
  exact ((hs.pb f).post_bijective b).comp u

theorem cocart_of_primary (a : Primary p A) (b : Primary p B)
    (de : Deg k e)
    (h : ∀ C, Primary p C → Bijective (fun u : A ⟶ C => e ≫ pb f u)) :
    Cocart f e k :=
  cocart_of_cover a b de fun T =>
    ⟨_,h _ (primary_tensor p _ _), leftUnitor p T, coreIso_leftUnitor⟩

theorem cocart_of_twist (v : X.Inv p) (j : ℤ)
    (a : Primary p A) (b : Primary p B) (de : Deg k e)
    (h : ∀ C, Primary p C → Bijective (fun u : A ⟶ twist v j C => e ≫ pb f u)) :
    Cocart f e k := by
  refine cocart_of_cover a b de fun T => ?_
  obtain ⟨C,c,s,_,_⟩ := twist_surj v j (primary_tensor p (U p X) T)
  exact ⟨_,h C c,s ≫ leftUnitor p T, (CoreIso.of_isIso s).comp coreIso_leftUnitor⟩

private theorem bij_twist (v : X.Inv p) (j : ℤ)
    (a : Primary p A) (b : Primary p B) (C : Box X) :
    Bijective (fun u : A ⟶ C => e ≫ pb f u) ↔
      Bijective (fun u : twist v j A ⟶ twist v j C =>
        Tate (v.pull f) j ◁[p] e ≫ pb f u) := by
  rw [← Bijective.of_comp_iff' (twist_bijective' (v.pull f) j b)]
  refine Iff.trans ?_ (Bijective.of_comp_iff _ (twist_bijective' v j a))
  apply iff_of_eq
  congr 1
  ext
  erw [comp_apply, comp_apply, pb_whiskerLeft, whiskerLeft_comp]
  rfl

theorem cocart_twist_iff (v : X.Inv p) (j : ℤ)
    (a : Primary p A) (b : Primary p B) (de : Deg k e) :
    Cocart f (A := twist v j A) (Tate (v.pull f) j ◁[p] e) k ↔ Cocart f e k := by
  refine ⟨fun h => ⟨de, fun C => (bij_twist v j a b C).mpr (h.bij _)⟩, fun h =>
    cocart_of_twist v j (primary_twist v j A) (primary_twist (v.pull f) j B)
      (de.whiskerLeft p _) fun C _ => (bij_twist v j a b C).mp (h.bij C)⟩

end BSD.Moon.Box

end

/-!
# Cartesian arrows and primary objects
-/

public section

namespace BSD.Moon.Box

open CategoryTheory

variable {X Y : Land} {p : Nat.Primes} {A : Box X} {B : Box Y}
variable {f : Y ⟶ X} {k : ℤ}

theorem Cart.primary {e : pull f A ⟶ B} (h : Cart f e k) (b : Primary p B) :
    Primary p A := by
  obtain ⟨I,s,i,b,d,_⟩ := b.inj_rep
  let t := cartPush f I
  let c := (tensor_inj_cart t i).1
  have := c.isIso_lift (h.total₀ d)
  exact (t.rawPrimary b).primary.of_retract (IsIso.hom_inv_id (c.lift (e ≫ s)))

theorem Primary.R (f : Y ⟶ X) (b : Primary p B) : Primary p (R f B) :=
  (cartR f B).primary b

theorem Cocart.primary {e : B ⟶ pull f A} (h : Cocart f e k) (b : Primary p B) :
    Primary p A := by
  obtain ⟨s,hs⟩ := ((coreIso_leftUnitor.pb f).post_bijective b).2 e
  refine (primary_tensor p _ _).of_retract (s := h.desc s) (t := leftUnitor p A) ?_
  apply h.ext
  simpa using hs

theorem Cocart.twist (v : X.Inv p) (j : ℤ)
    {e : B ⟶ pull f A} (h : Cocart f e k) (b : Primary p B) :
    Cocart f (A := twist v j A) (Tate (v.pull f) j ◁[p] e) k :=
  (cocart_twist_iff v j (h.primary b) b h.deg).mpr h

variable {e : pull f A ⟶ B}

theorem cart_of_primary (a : Primary p A) (b : Primary p B)
    (de : Deg k e) (h : ∀ C, Primary p C →
      Function.Bijective (fun u : C ⟶ A => pb f u ≫ e)) :
    Cart f e k := by
  rw [cart_iff_adj de]
  refine CoreIso.isIso (CoreIso.mk fun C c => ?_) a (b.R f)
  have w : ⇑(post (A := C) (adj f e)) =
      adj f ∘ (fun u => pb f u ≫ e) := by ext; simp [adj_naturality_left]
  rw [w]
  exact (adj f).bijective.comp (h C c)

theorem Cart.core (p : Nat.Primes) (h : Cart f e k) :
    Cart f (A := U p X ⊙[p] A) (U p Y ◁[p] e) k := by
  refine cart_of_primary (primary_tensor p _ _) (primary_tensor p _ _)
    (h.deg.whiskerLeft p _) fun C c => ?_
  rw [← Function.Bijective.of_comp_iff' (leftUnitor_universal (c.pull f))]
  have w :
      post (leftUnitor p B) ∘ (fun u : C ⟶ _ => pb f u ≫ U p Y ◁[p] e) =
      cartMap f e ∘ post (leftUnitor p A) := by ext; simp [leftUnitor_natural]
  rw [w]
  exact (h.bij C).comp (leftUnitor_universal c)

variable (v : X.Inv p) (j : ℤ)

theorem cart_of_twist (a : Primary p A) (b : Primary p B)
    (de : Deg k e) (h : ∀ C, Primary p C →
      Function.Bijective (fun u : twist v j C ⟶ A => pb f u ≫ e)) :
    Cart f e k := by
  refine cart_of_primary a b de fun T t => ?_
  obtain ⟨C,c,s,_,_⟩ := twist_surj v j t
  rw [← Function.Bijective.of_comp_iff' (bij_pre (pb f s) _)]
  have w : pre (pb f s) ∘ (fun u : T ⟶ A => pb f u ≫ e) =
      cartMap f e ∘ pre s := by ext; simp
  rw [w]
  exact (h C c).comp (bij_pre ..)

private theorem t_bij {C} (c : Primary p C) :
    Function.Bijective (fun u : C ⟶ A => pb f u ≫ e) ↔
    Function.Bijective (fun u : twist v j C ⟶ twist v j A =>
      pb f u ≫ Tate (v.pull f) j ◁[p] e) := by
  rw [← Function.Bijective.of_comp_iff' (twist_bijective' (v.pull f) j (c.pull f))]
  refine Iff.trans ?_ (Function.Bijective.of_comp_iff _ (twist_bijective' v j c))
  apply iff_of_eq
  congr 1
  ext
  erw [Function.comp_apply, Function.comp_apply, pb_whiskerLeft, whiskerLeft_comp]
  rfl

theorem Cart.twist (h : Cart f e k) :
    Cart f (A := twist v j A) (Tate (v.pull f) j ◁[p] e) k :=
  cart_of_twist v j (primary_twist v j A) (primary_twist (v.pull f) j B)
    (h.deg.whiskerLeft p _) fun C c => (t_bij v j c).mp (h.bij C)

theorem cart_twist_iff (a : Primary p A) (b : Primary p B) (de : Deg k e) :
    Cart f (A := twist v j A) (Tate (v.pull f) j ◁[p] e) k ↔ Cart f e k :=
  ⟨fun h => cart_of_primary a b de fun _ c => (t_bij v j c).mpr (h.bij _),
    Cart.twist v j⟩

end BSD.Moon.Box

end

/-!
# Transfer of projection statements

Basic criteria for whiskering to preserve (co)cartesianness,
allowing change of representatives and base.
-/

public section

namespace BSD.Moon.Box

open CategoryTheory

variable {X Y : Land} {f : Y ⟶ X}
variable {A A' B B' : Box X} {C C' : Box Y} {p : Nat.Primes} {i j : ℤ}

namespace Cart

variable {e : pull f B ⟶ C} {d : pull f B' ⟶ C'}

theorem transfer (h : Cart f e i) (hd : Deg j d) (u : B' ⟶ B) (v : C' ⟶ C)
    [IsIso u] [IsIso v] (w : pb f u ≫ e = d ≫ v) : Cart f d j where
  deg := hd
  bij T := by
    rw [← Function.Bijective.of_comp_iff' (bij_post _ v)]
    have eq : post v ∘ (fun g : T ⟶ B' => pb f g ≫ d) =
        cartMap f e ∘ post u := by ext; simp [w]
    rw [eq]
    exact (h.bij T).comp (bij_post ..)

theorem transfer' (h : Cart f e i) (hd : Deg j d) (u : B ⟶ B') (v : C ⟶ C')
    [IsIso u] [IsIso v] (w : pb f u ≫ d = e ≫ v) : Cart f d j := by
  refine h.transfer hd (inv u) (inv v) ?_
  rw [pb_inv, ← cancel_epi (pb f u), IsIso.hom_inv_id_assoc,
    ← Category.assoc, w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem whisker_switch (he : Deg i e) :
    Cart f (A := A ⊙[p] B) (pull f A ◁[p] e) i ↔
    Cart f (A := B ⊙[p] A) (e ▷[p] pull f A) i := by
  have w : pb f (commutor p A B) ≫ e ▷[p] pull f A =
      pull f A ◁[p] e ≫ commutor p (pull f A) C := by
    erw [pb_commutor, commutor_natural_right]
  exact ⟨fun h => h.transfer' (he.whiskerRight p _) _ _ w,
    fun h => h.transfer (he.whiskerLeft p _) _ _ w⟩

theorem project_change {u : A ⟶ A'} [IsIso u] (he : Deg i e) (du : Deg 0 u) :
    Cart f (A := A ⊙[p] B) (pull f A ◁[p] e) i ↔
    Cart f (A := A' ⊙[p] B) (pull f A' ◁[p] e) i := by
  have w : pb f (u ▷[p] B) ≫ pull f A' ◁[p] e =
      pull f A ◁[p] e ≫ pb f u ▷[p] C := by
    erw [pb_whiskerRight,exchange_left (du.pb f)]
  exact ⟨fun h => h.transfer' (he.whiskerLeft p _) _ _ w,
    fun h => h.transfer (he.whiskerLeft p _) _ _ w⟩

theorem project_transfer (he : Cart f e i) (hd : Cart f d j)
    {v : C ⟶ C'} [IsIso v] (dv : Deg 0 v)
    (h : Cart f (A := A ⊙[p] B') (pull f A ◁[p] d) j) :
    Cart f (A := A ⊙[p] B) (pull f A ◁[p] e) i := by
  have := hd.isIso_lift (he.total₀ dv)
  refine h.transfer (he.deg.whiskerLeft p _)
    (A ◁[p] hd.lift (e ≫ v)) (pull f A ◁[p] v) ?_
  erw [pb_whiskerLeft, ← whiskerLeft_comp, lift_fac, whiskerLeft_comp]

end Cart

namespace Cocart

variable {e : C ⟶ pull f B} {d : C' ⟶ pull f B'}

theorem transfer (h : Cocart f e i) (hd : Deg j d) (u : B ⟶ B') (v : C ⟶ C')
    [IsIso u] [IsIso v] (w : e ≫ pb f u = v ≫ d) : Cocart f d j where
  deg := hd
  bij T := by
    rw [← Function.Bijective.of_comp_iff' (bij_pre v _)]
    have eq : pre v ∘ (fun g : B' ⟶ T => d ≫ pb f g) =
        cocartMap f e ∘ pre u := by ext; simp [← Category.assoc, w]
    rw [eq]
    exact (h.bij T).comp (bij_pre ..)

theorem transfer' (h : Cocart f e i) (hd : Deg j d) (u : B' ⟶ B) (v : C' ⟶ C)
    [IsIso u] [IsIso v] (w : d ≫ pb f u = v ≫ e) : Cocart f d j := by
  refine h.transfer hd (inv u) (inv v) ?_
  rw [pb_inv, ← cancel_epi v]
  simp [← Category.assoc, ← w]

theorem whisker_switch (he : Deg i e) :
    Cocart f (A := A ⊙[p] B) (pull f A ◁[p] e) i ↔
    Cocart f (A := B ⊙[p] A) (e ▷[p] pull f A) i := by
  have w : pull f A ◁[p] e ≫ pb f (commutor p A B) =
      commutor p (pull f A) C ≫ e ▷[p] pull f A := by
    erw [pb_commutor, commutor_natural_right]
  exact ⟨fun h => h.transfer (he.whiskerRight p _) _ _ w,
    fun h => h.transfer' (he.whiskerLeft p _) _ _ w⟩

end Cocart

variable (p)

theorem reindex_tensor {f' : Y ⟶ X} (h : f = f') (A B : Box X) :
    reindex h (A ⊙[p] B) = tensorHom p (reindex h A) (reindex h B) := by
  subst h; simp; rfl

variable {X' Y' : Land} {a : Y' ⟶ Y} {b : X' ⟶ X} {g : Y' ⟶ X'}
    {D : Box Y}
variable (h : a ≫ f = g ≫ b)

theorem shiftCart_tensorHom (d : pull f A ⟶ D) (e : pull f B ⟶ C) :
    shiftCart (A := A ⊙[p] B) h (tensorHom p d e) =
      tensorHom p (shiftCart h d) (shiftCart h e) := by
  erw [shiftCart_apply, reindex_tensor, pb_tensorHom (p := p) a d e,
    tensorHom_comp_left (deg_reindex ..)]
  rfl

theorem shiftCocart_tensorHom (d : D ⟶ pull f A) (e : C ⟶ pull f B) :
    shiftCocart (A := A ⊙[p] B) h (tensorHom p d e) =
      tensorHom p (shiftCocart h d) (shiftCocart h e) := by
  erw [shiftCocart_apply, reindex_tensor, pb_tensorHom (p := p) a d e]
  exact tensorHom_comp_right (pb a d) (reindex h A) (pb a e) (deg_reindex h B)

theorem shiftCart_whiskerLeft (A : Box X) (e : pull f B ⟶ C) :
    shiftCart (A := A ⊙[p] B) h (pull f A ◁[p] e) =
      pull g (pull b A) ◁[p] shiftCart h e ≫ reindex h.symm A ▷[p] pull a C := by
  erw [← id_tensorHom, shiftCart_tensorHom, shiftCart_apply, pb_id, Category.comp_id]
  rfl

end BSD.Moon.Box

end

/-!
# Fiberwise projection

Pass from raw projection on divisible/injective representatives
to derived projection over an algebraically closed point.
-/

public section

namespace BSD.Moon.Box

open CategoryTheory

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
variable {Y : Land} {f : Y ⟶ spec K} {C : Box Y}
variable (p : Nat.Primes) {A B : Box (spec K)}

private theorem project_raw {u : (pull f B).raw C}
    (h : RawCart f u) (i : C.Inj) (a : A.IsDivisible) :
    Cart f (A := A ⊙[p] B) (pull f A ◁[p] dcl u) := by
  have := isIso_fromRaw p a (tensor_inj_cart h i).2.divisible
  have := isIso_fromRaw p (a.pull f) i.divisible
  refine (tensor_inj_cart (h.ac_whiskerLeft p a) (i.boxdot_ac p f a)).1.transfer'
    (h.closed.deg_dcl.whiskerLeft p _) (fromRaw p A B) (fromRaw p (pull f A) C) ?_
  erw [pb_fromRaw,fromRaw_whiskerLeft h.closed.cyc]

variable {e : pull f B ⟶ C} {j : ℤ}

theorem Cart.project_ac (h : Cart f e j) (A : Box (spec K)) :
    Cart f (A := A ⊙[p] B) (pull f A ◁[p] e) j := by
  apply (Cart.project_change h.deg (deg_infIn A)).mpr
  let t := cartPush f C.resolve
  exact h.project_transfer (tensor_inj_cart t C.inj_resolve).1 C.deg_dcl_embed
    (project_raw p t C.inj_resolve A.divisible_inflate)

theorem Cart.project_ac_right (h : Cart f e j) (A : Box (spec K)) :
    Cart f (A := B ⊙[p] A) (e ▷[p] pull f A) j :=
  (Cart.whisker_switch h.deg).mp (h.project_ac p A)

end BSD.Moon.Box

end

/-!
# Projection formula under primary base change
-/

public section

namespace BSD.Moon.Box

open CategoryTheory

variable {X Y : Land} {p : Nat.Primes}
variable {f : Y ⟶ X} {B : Box X} {C : Box Y}
variable {e : pull f B ⟶ C} {k : ℤ}

theorem PBC.cart (b : PBC p f) (hf : Ft f) (c : Primary p C) (de : Deg k e)
    (h : ∀ x : X.Pt, ∀ {P : Land} {a : P ⟶ Y} {g}
      (sq : PB a g f x.asArrow), Cart g (shiftCart sq.w e) k) :
    Cart f e k := by
  rw [cart_iff_adj de]
  apply de.adj.iso_of_Hmap
  intro x
  obtain ⟨P,a,g,sq⟩ := hf.pb x.asArrow
  have := (b c sq).isIso
  have hs := (h x sq).isIso_adj
  rw [adj_shiftCart] at hs
  have := IsIso.of_isIso_comp_right (pb x.asArrow (adj f e)) (bcMap sq.w C)
  have u := bij_Hmap (pb x.asArrow (adj f e)) (center x.color)
  rw [Hmap_pb_apply] at u
  exact u

private theorem projection (h : Cart f e k) (hf : Ft f) (b : PBC p f)
    (c : Primary p C) (A : Box X) :
    Cart f (A := A ⊙[p] B) (pull f A ◁[p] e) k := by
  refine b.cart hf (primary_tensor p _ _) (h.deg.whiskerLeft p _) ?_
  intro x P a g sq
  rw [shiftCart_whiskerLeft p sq.w]
  exact ((h.bc_iff.mp (b c sq)).project_ac p _).total₀
    ((deg_reindex sq.w.symm A).whiskerRight p _)

/-- Projection formula. If a finite type map satisfies primary base change,
then left-whiskering a cartesian arrow by a downstairs box gives a cartesian arrow.
Neither box need be primary (the cotensor already extracts primary parts). -/
theorem Cart.project (h : Cart f e k) (hf : Ft f) (b : PBC p f) (A : Box X) :
    Cart f (A := A ⊙[p] B) (pull f A ◁[p] e) k := by
  refine (projection (h.core p) hf b (primary_tensor p _ _) A).transfer'
    (h.deg.whiskerLeft p _) (A ◁[p] leftUnitor p B) (pull f A ◁[p] leftUnitor p C) ?_
  erw [pb_whiskerLeft,pb_leftUnitor, ← whiskerLeft_comp,
    ← leftUnitor_natural, whiskerLeft_comp]

theorem Cart.project_right (h : Cart f e k) (hf : Ft f) (b : PBC p f) (A : Box X) :
    Cart f (A := B ⊙[p] A) (e ▷[p] pull f A) k :=
  (Cart.whisker_switch h.deg).mp (h.project hf b A)

end BSD.Moon.Box

end
end OAI.NumberTheory.BirchSwinnertonDyer
