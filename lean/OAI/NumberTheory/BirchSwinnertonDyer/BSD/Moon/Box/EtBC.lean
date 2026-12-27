module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange

/-!
# Étale base change

Derived left and right base change follow as in RawBC. The base
change map compatibilities for the left adjoint parallel those for
the right adjoint (`DerivedBaseChange.lean`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y V W : Land} {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V}
  {A : Box X} {B B' : Box Y} {i : ℤ}
  (h : a ≫ f = g ≫ b)

private theorem dcl_rebase_aux {f' : Y ⟶ X} (e : f = f') (A : Box X) :
    dcl (rebase e A) = reindex e A := by
  cases e; exact dcl_rid _

@[reassoc] theorem shiftCart_dcl {u : (pull f A).raw B}
    (cu : ((pull f A).raw B).Cycle u) :
    shiftCart h (dcl u) = dcl (shiftRawCart h u) := by
  rw [shiftCart_apply, pb_dcl _ cu, ← dcl_rebase_aux]
  exact (dcl_comp ((rp a).cycle cu) (closed_reqTo _).cyc).symm

@[reassoc] theorem shiftCocart_dcl {u : B.raw (pull f A)}
    (cu : (B.raw (pull f A)).Cycle u) :
    shiftCocart h (dcl u) = dcl (shiftRawCocart h u) := by
  rw [shiftCocart_apply, pb_dcl _ cu, ← dcl_rebase_aux]
  exact (dcl_comp (closed_reqTo _).cyc ((rp a).cycle cu)).symm

section

variable (hf : Et f) (hg : Et g)

def lbc (B : Box Y) : left hg (pull a B) ⟶ pull b (left hf B) :=
  ladj hg (shiftCocart h (lunit hf B))

@[simp] theorem deg_lbc (B : Box Y) : Deg 0 (lbc h hf hg B) :=
  ((deg_lunit hf B).shiftCocart h).ladj hg

@[reassoc] theorem lunit_lbc (B : Box Y) :
    lunit hg (pull a B) ≫ pb g (lbc h hf hg B) = shiftCocart h (lunit hf B) :=
  ladj_fac ..

@[simp] theorem dcl_bcLeft (B : Box Y) : dcl (bcLeft h hf hg B) = lbc h hf hg B := by
  rw [lbc, ← dcl_toLeft, shiftCocart_dcl _ (closed_toLeft hf B).cyc,
    ladj_dcl hg ((closed_toLeft hf B).shiftRawCocart h).cyc]
  rfl

@[reassoc] theorem lbc_nat (u : B ⟶ B') :
    lbc h hf hg B ≫ pb b (lm hf u) = lm hg (pb a u) ≫ lbc h hf hg B' :=
  (ladj_square hg).mpr (square_shiftCocart h (lunit_nat hf u))

@[reassoc] theorem ladj_shiftCocart (e : B ⟶ pull f A) :
    ladj hg (shiftCocart h e) = lbc h hf hg B ≫ pb b (ladj hf e) := by
  rw [ladj_eq_iff, pb_comp, lunit_lbc_assoc, ← shiftCocart_pb, ladj_fac]

end

theorem isIso_lbc (p : PB a g f b) (hf : Et f) (hg : Et g) (B : Box Y) :
    IsIso (lbc p.w hf hg B) := by
  rw [← dcl_bcLeft]
  exact ((closed_bcLeft ..).qi_of_bij (bij_bcLeft B p hf hg)).iso

theorem Cocart.bc {e : B ⟶ pull f A} (k : Cocart f e i)
    (p : PB a g f b) (hf : Et f) :
    Cocart g (shiftCocart p.w e) i := by
  have hg := hf.bc p
  rw [cocart_iff_ladj hg (k.deg.shiftCocart _), ladj_shiftCocart _ hf hg]
  have := isIso_lbc p hf hg B
  have := k.isIso_ladj hf
  infer_instance

@[reassoc] theorem cross_bc (u : pull f A ⟶ B) {C : Box V}
    (v : C ⟶ pull b A) :
    pb g v ≫ shiftCart h u =
      shiftCocart h.symm v ≫ pb a u :=
  (Category.assoc ..).symm

theorem Cart.bc_et {e : pull f A ⟶ B} (k : Cart f e i)
    (p : PB a g f b) (hb : Et b) :
    Cart g (shiftCart p.w e) i := by
  refine ⟨k.deg.shiftCart _, fun C ↦ ?_⟩
  refine (((cocartLeft hb C).bij A).of_comp_iff _).mp ?_
  rw [Function.comp_def]
  have w (t : left hb C ⟶ A) :
      pb g (lunit hb C ≫ pb b t) ≫ shiftCart p.w e =
        shiftCocart p.flip.w (lunit hb C) ≫ pb a (pb f t ≫ e) := by
    rw [cross_bc, shiftCocart_pb, pb_comp, Category.assoc]
  rw [funext w]
  exact (((cocartLeft hb C).bc p.flip hb).bij B).comp (k.bij _)

theorem bc_et (p : PB a g f b) (hb : Et b) (B : Box Y) : BC p.w B :=
  bc_iff_rev.mpr ((cartR f B).bc_et p hb)

/-! ## Pasting -/

section

variable {h} {V' W' : Land} {a' : W' ⟶ W} {g' : W' ⟶ V'} {b' : V' ⟶ V}

/-- Horizontal paste for the left base change map. As in `DerivedBaseChange.lean`. -/
@[reassoc] theorem lbc_horiz (h' : a' ≫ g = g' ≫ b') (h : a ≫ f = g ≫ b)
    (hf : Et f) (hg : Et g) (hg' : Et g') (B : Box Y) :
    lbc (square_horiz h' h) hf hg' B =
      lbc h' hg hg' (pull a B) ≫ pb b' (lbc h hf hg B) := by
  rw [lbc, shiftCocart_horiz h' h]
  exact ladj_shiftCocart h' hg hg' (shiftCocart h (lunit hf B))

end

variable {U T : Land} {s : X ⟶ U} {t : V ⟶ T} {c : T ⟶ U}

@[reassoc] theorem lbc_vert (k : b ≫ s = t ≫ c)
    (hf : Et f) (hs : Et s) (hg : Et g) (ht : Et t) (B : Box Y) :
    lbc (square_vert h k) (hf.comp hs) (hg.comp ht) B ≫ pb c (lcomp hf hs B) =
      lcomp hg ht (pull a B) ≫ lm ht (lbc h hf hg B) ≫ lbc k hs ht (left hf B) := by
  rw [lcomp, ← ladj_shiftCocart, shiftCocart_vert, ladj_comp,
    ladj_naturality_right, ladj_naturality_left]
  rfl

/-! ## Open immersion -/

theorem isIso_lunit_op (h : Op f) (B : Box Y) : IsIso (lunit h.et B) :=
  ((closed_toLeft h.et B).qi_of_bij (bij_toLeft _ h.injective B)).iso

theorem Cocart.isIso_op {e : B ⟶ pull f A} (k : Cocart f e i) (h : Op f) :
    IsIso e := by
  rw [← ladj_fac h.et e]
  have := k.isIso_ladj h.et
  have := isIso_lunit_op h B
  infer_instance

theorem Cart.isIso_op {e : pull f A ⟶ B} (k : Cart f e i) (h : Op f) :
    IsIso e := by
  refine isIso_iff_post.mpr (fun C ↦ ?_)
  have w : post e ∘ cocartMap f (lunit h.et C) = pre (lunit h.et C) ∘ cartMap f e := by
    ext; simp
  refine (((cocartLeft h.et C).bij_map A).of_comp_iff _).mp ?_
  rw [w]
  have := isIso_lunit_op h C
  exact (bij_pre ..).comp (k.bij_map _)

theorem isIso_rev_op (h : Op f) (B : Box Y) : IsIso (rev f B) :=
  (cartR f B).isIso_op h

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
