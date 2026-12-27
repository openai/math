module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedPush

/-!
# Base change maps for derived pushforward

General commutative square (cartesian or not):

    W --a--> Y
    g        f
    |        |
    V --b--> X

Write `h : a ≫ f = g ≫ b`. `bcMap h B` is the natural map
`pull b (R f B) ⟶ R g (pull a B)`.

`shiftCart h` carries arrows `pull f A ⟶ B` over to the pulled
back objects. It preserves cartesianness if and only if `bcMap`
is invertible; condition `BC h B`. Likewise notation `shiftCocart`
in the opposite direction (but no general left adjoint).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y V W : Land} {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V}
  {A A' : Box X} {B B' : Box Y} {i : ℤ}
  (h : a ≫ f = g ≫ b)

/-! ## Shifting along a square -/

def shiftCart : (pull f A ⟶ B) →+ (pull g (pull b A) ⟶ pull a B) :=
  (pre (reindex h.symm A)).comp (pb a)

def shiftCocart : (B ⟶ pull f A) →+ (pull a B ⟶ pull g (pull b A)) :=
  (post (reindex h A)).comp (pb a)

@[reassoc] theorem shiftCart_apply (u : pull f A ⟶ B) :
    shiftCart h u = reindex h.symm A ≫ pb a u := rfl

@[reassoc] theorem shiftCocart_apply (u : B ⟶ pull f A) :
    shiftCocart h u = pb a u ≫ reindex h A := rfl

theorem Deg.shiftCart {u : pull f A ⟶ B} (du : Deg i u) : Deg i (shiftCart h u) :=
  (deg_reindex ..).compL (du.pb a)

theorem Deg.shiftCocart {u : B ⟶ pull f A} (du : Deg i u) : Deg i (shiftCocart h u) :=
  (du.pb a).compR (deg_reindex ..)

instance (u : pull f A ⟶ B) [IsIso u] : IsIso (shiftCart h u) := by
  rw [shiftCart_apply]
  infer_instance

instance (u : B ⟶ pull f A) [IsIso u] : IsIso (shiftCocart h u) := by
  rw [shiftCocart_apply]
  infer_instance

@[reassoc] theorem shiftCart_comp (u : pull f A ⟶ B) (v : B ⟶ B') :
    shiftCart h (u ≫ v) = shiftCart h u ≫ pb a v := by
  simp [shiftCart_apply]

@[reassoc] theorem shiftCart_pb (u : A ⟶ A') (v : pull f A' ⟶ B) :
    shiftCart h (pb f u ≫ v) = pb g (pb b u) ≫ shiftCart h v := by
  simp only [shiftCart_apply, pb_comp, pb_pb, pb_reindex_comm_assoc]

@[reassoc] theorem shiftCocart_comp (u : B ⟶ B') (v : B' ⟶ pull f A) :
    shiftCocart h (u ≫ v) = pb a u ≫ shiftCocart h v := by
  simp [shiftCocart_apply]

@[reassoc] theorem shiftCocart_pb (u : B ⟶ pull f A) (v : A ⟶ A') :
    shiftCocart h (u ≫ pb f v) = shiftCocart h u ≫ pb g (pb b v) := by
  simp only [shiftCocart_apply, pb_comp, pb_pb, Category.assoc, pb_reindex_comm]

theorem square_shiftCart {x : A ⟶ A'} {y : B ⟶ B'}
    {u : pull f A ⟶ B} {u' : pull f A' ⟶ B'} (w : pb f x ≫ u' = u ≫ y) :
    pb g (pb b x) ≫ shiftCart h u' = shiftCart h u ≫ pb a y := by
  rw [← shiftCart_pb, w, shiftCart_comp]

theorem square_shiftCocart {x : A ⟶ A'} {y : B ⟶ B'}
    {u : B ⟶ pull f A} {u' : B' ⟶ pull f A'} (w : u ≫ pb f x = y ≫ u') :
    shiftCocart h u ≫ pb g (pb b x) = pb a y ≫ shiftCocart h u' := by
  rw [← shiftCocart_pb, w, shiftCocart_comp]

@[reassoc] theorem shiftCart_shiftCocart (u : B ⟶ pull f A) (v : pull f A ⟶ B') :
    shiftCocart h u ≫ shiftCart h v = pb a (u ≫ v) := by
  simp [shiftCart_apply, shiftCocart_apply]

theorem shift_bij [IsIso a] :
    Function.Bijective (shiftCart (A:=A) (B:=B) h) :=
  (bij_pre ..).comp (pb_bijective ..)

/-! ## Base change map -/

def bcMap (B : Box Y) : pull b (R f B) ⟶ R g (pull a B) :=
  adj g (shiftCart h (rev f B))

@[simp] theorem deg_bcMap (B : Box Y) : Deg 0 (bcMap h B) :=
  ((deg_rev f B).shiftCart h).adj

@[reassoc] theorem bcMap_rev (B : Box Y) :
    pb g (bcMap h B) ≫ rev g _ = shiftCart h (rev f B) :=
  adj_fac ..

@[reassoc] theorem bcMap_nat (u : B ⟶ B') :
    pb b (rm f u) ≫ bcMap h B' = bcMap h B ≫ rm g (pb a u) :=
  (adj_square).mpr (square_shiftCart h (rev_nat f u))

@[reassoc] theorem adj_shiftCart (e : pull f A ⟶ B) :
    adj g (shiftCart h e) = pb b (adj f e) ≫ bcMap h B := by
  rw [adj_eq_iff, pb_comp, Category.assoc, bcMap_rev, ← shiftCart_pb, adj_fac]

/-- Invertibility of the base change map. See `Cart.bc_iff`. -/
def BC (B : Box Y) : Prop := IsIso (bcMap h B)

variable {h}

theorem BC.isIso (hc : BC h B) : IsIso (bcMap h B) := hc

theorem Cart.bc_iff {e : pull f A ⟶ B} (he : Cart f e i) :
    BC h B ↔ Cart g (shiftCart h e) i := by
  have := he.isIso_adj
  rw [cart_iff_adj (he.deg.shiftCart h), adj_shiftCart,
    isIso_comp_left_iff]
  rfl

theorem BC.cart (hc : BC h B) {e : pull f A ⟶ B} (he : Cart f e i) :
    Cart g (shiftCart h e) i :=
  he.bc_iff.mp hc

theorem bc_iff_rev : BC h B ↔ Cart g (shiftCart h (rev f B)) :=
  (cartR f B).bc_iff

theorem bc_iso_iff (u : B ⟶ B') [IsIso u] : BC h B ↔ BC h B' := by
  unfold BC
  rw [← isIso_comp_right_iff _ (rm g (pb a u)), ← bcMap_nat, isIso_comp_left_iff]

theorem BC.of_iso (hc : BC h B) (u : B ⟶ B') [IsIso u] : BC h B' :=
  (bc_iso_iff u).mp hc

theorem BC.retract (hc : BC h B') (u : B ⟶ B') (v : B' ⟶ B) (w : u ≫ v = 𝟙 _) :
    BC h B := by
  have := hc.isIso
  refine ⟨rm g (pb a u) ≫ inv (bcMap h B') ≫ pb b (rm f v), ?_, ?_⟩
  · rw [← bcMap_nat_assoc, IsIso.hom_inv_id_assoc, ← pb_comp, ← rm_comp, w]
    simp
  · rw [Category.assoc, Category.assoc, bcMap_nat, IsIso.inv_hom_id_assoc,
      ← rm_comp, ← pb_comp, w]
    simp

/-! ## Special squares -/

variable (h)

theorem bc_of_vert_iso [IsIso f] [IsIso g] (B : Box Y) : BC h B :=
  bc_iff_rev.mpr (cart_iso ((deg_rev f B).shiftCart h))

theorem bc_of_horiz_iso [IsIso a] [IsIso b] (B : Box Y) : BC h B := by
  rw [bc_iff_rev]
  refine ⟨(deg_rev f B).shiftCart h, ?_⟩
  intro S
  obtain ⟨C,rfl⟩ := (pull_bijective b).2 S
  have r : ((fun u : pull b C ⟶ pull b (R f B) => pb g u ≫ shiftCart h (rev f B)) ∘
      pb b) = shiftCart h ∘ cartMap f (rev f B) := by ext; simp [shiftCart_pb]
  apply ((pb_bijective C (R f B) b).of_comp_iff _).mp
  rw [r]
  exact (shift_bij h).comp ((cartR f B).bij_map C)

/-! ## Horizontal paste -/

section Horizontal

variable {h}

variable {V' W' : Land} {a' : W' ⟶ W} {g' : W' ⟶ V'} {b' : V' ⟶ V}
  (h' : a' ≫ g = g' ≫ b')

-- h' on the left, h on the right
theorem square_horiz (hh' : a' ≫ g = g' ≫ b') (hh : a ≫ f = g ≫ b) :
    (a' ≫ a) ≫ f = g' ≫ (b' ≫ b) := by
  rw [Category.assoc, hh, ← Category.assoc, hh', Category.assoc]

theorem shiftCart_horiz (h : a ≫ f = g ≫ b) (e : pull f A ⟶ B) :
    shiftCart (square_horiz h' h) e = shiftCart h' (shiftCart h e) := by
  erw [shiftCart_apply, shiftCart_apply, shiftCart_apply,
    pb_comp, pb_reindex a' h.symm A, reindex_pull, pb_pb a' a e,
    ← Category.assoc (reindex _ _) (reindex _ _), reindex_trans]

theorem shiftCocart_horiz (h : a ≫ f = g ≫ b) (e : B ⟶ pull f A) :
    shiftCocart (square_horiz h' h) e = shiftCocart h' (shiftCocart h e) := by
  erw [shiftCocart_apply, shiftCocart_apply, shiftCocart_apply,
    pb_comp, pb_reindex a' h A, reindex_pull, pb_pb a' a e,
    Category.assoc (pb (a' ≫ a) e), reindex_trans]

@[reassoc] theorem bcMap_horiz (h : a ≫ f = g ≫ b) (B : Box Y) :
    bcMap (square_horiz h' h) B = pb b' (bcMap h B) ≫ bcMap h' (pull a B) := by
  rw [bcMap, shiftCart_horiz h' h]
  exact adj_shiftCart h' (shiftCart h (rev f B))

theorem BC.horiz_iff (hc : BC h B) :
    BC (square_horiz h' h) B ↔ BC h' (pull a B) := by
  have := hc.isIso
  rw [BC, bcMap_horiz h' h, isIso_comp_left_iff]
  rfl

variable {h'}

theorem BC.paste_horiz (hc' : BC h' (pull a B)) (hc : BC h B) :
    BC (square_horiz h' h) B :=
  (hc.horiz_iff h').mpr hc'

end Horizontal

/-! ## Vertical paste -/

section Vertical

variable {U T : Land} {s : X ⟶ U} {t : V ⟶ T} {c : T ⟶ U}
  (k : b ≫ s = t ≫ c) {L : Box U}

theorem square_vert (hh : a ≫ f = g ≫ b) (kk : b ≫ s = t ≫ c) :
    a ≫ f ≫ s = (g ≫ t) ≫ c := by
  rw [← Category.assoc, hh, Category.assoc, kk, Category.assoc]

@[reassoc] theorem shiftCart_vert (d : pull s L ⟶ A) (e : pull f A ⟶ B) :
    shiftCart (square_vert h k) (pb f d ≫ e) =
      pb g (shiftCart k d) ≫ shiftCart h e := by
  simp only [shiftCart_apply, pb_comp, Category.assoc]
  erw [pb_pb a f d, pb_pb g b d,
    pb_reindex_comm_assoc h.symm d, reindex_pull, pb_reindex g k.symm L,
    ← Category.assoc (reindex _ _) (reindex _ _), reindex_trans]

@[reassoc] theorem shiftCocart_vert (e : B ⟶ pull f A) (d : A ⟶ pull s L) :
    shiftCocart (square_vert h k) (e ≫ pb f d) =
      shiftCocart h e ≫ pb g (shiftCocart k d) := by
  simp only [shiftCocart_apply, pb_comp, Category.assoc]
  erw [pb_pb a f d, pb_pb g b d,
    ← pb_reindex_comm_assoc h d, reindex_pull, pb_reindex g k L, reindex_trans]

@[reassoc] theorem bcMap_vert (B : Box Y) :
    pb c (rcomp f s B) ≫ bcMap (square_vert h k) B =
      bcMap k (R f B) ≫ rm t (bcMap h B) ≫ rcomp g t (pull a B) := by
  rw [rcomp, ← adj_shiftCart, shiftCart_vert, adj_comp,
    adj_naturality_left, adj_naturality_right, Category.assoc]
  rfl

variable {h}

/-- With base change along the top square `h`, in order to paste
vertically we need base change along the lower square `k` at
the pushforward `R f B` (up to any isomorphism). -/
theorem BC.vert_iff (hc : BC h B) :
    BC (square_vert h k) B ↔ BC k (R f B) := by
  have := hc.isIso
  rw [BC, ← isIso_comp_left_iff (pb c (rcomp f s B)),
    bcMap_vert h k, isIso_comp_right_iff]
  rfl

theorem BC.vert_cart_iff (hc : BC h B) {e : pull f A ⟶ B} (he : Cart f e i) :
    BC (square_vert h k) B ↔ BC k A := by
  have := he.isIso_adj
  rw [hc.vert_iff, ← bc_iso_iff (adj f e)]

variable {k}

theorem BC.paste_vert (hc : BC h B) (kc : BC k (R f B)) :
    BC (square_vert h k) B :=
  (hc.vert_iff k).mpr kc

theorem BC.paste_vert_cart (hc : BC h B) {e : pull f A ⟶ B}
    (he : Cart f e i) (kc : BC k A) :
    BC (square_vert h k) B :=
  (hc.vert_cart_iff k he).mpr kc

end Vertical

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
