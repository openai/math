module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Robust
import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet

variable {C : Sheet} {W V : C.Ob}

namespace Intertwines

open Arr

/-- Pointwise intertwining of operators. -/
@[expose] def Rel (f : C.Arr) (a : W.End) (b : V.End) : Prop := f ⊚ a.arr = b.arr ⊚ f

variable {f : C.Arr}

namespace Rel

variable {x x' : W.End} {y y' : V.End}

theorem one (o : f :ₒ W ⟶ V) : Rel f (1 : W.End) (1 : V.End) :=
  (comp_id o.src).trans (id_comp o.tgt).symm

theorem zero (o : f :ₒ W ⟶ V) : Rel f (0 : W.End) (0 : V.End) := by
  simp [Rel, o.src, o.tgt]

theorem add (h : Rel f x y) (i : Rel f x' y') : Rel f (x+x') (y+y') := by
  simp only [Rel, Ob.Hom.arr_add]
  rw [comp_add f (x.par x'), add_comp (y.par y'), h, i]

theorem mul (h : Rel f x y) (i : Rel f x' y') : Rel f (x*x') (y*y') := by
  simp only [Rel, Ob.Hom.arr_mul]
  rw [← comp_assoc, h, comp_assoc, i, comp_assoc]

theorem mono (h : Rel f x y) (i : Rel f x' y)
    (o : f :ₒ W ⟶ V) (m : f.Mono) : x = x' :=
  Ob.Hom.ext <| m.cancel (by simp [o.src]) (by simp [o.src]) (Eq.trans h (Eq.symm i))

theorem epi (h : Rel f x y) (i : Rel f x y')
    (o : f :ₒ W ⟶ V) (e : f.Epi) : y = y' :=
  Ob.Hom.ext <| e.cancel (by simp [o.tgt]) (by simp [o.tgt]) (Eq.trans (Eq.symm h) i)

theorem exists_left (o : f :ₒ W ⟶ V) (m : f.Mono)
    (s : y.arr.map f.im ≤ f.im) : ∃ z : W.End, Rel f z y :=
  ⟨⟨(y.arr ⊚ f).into f, by simp [o.src]⟩, comp_into m (by simp [o.tgt]) (by rwa [im_comp])⟩

theorem exists_right (o : f :ₒ W ⟶ V) (e : f.Epi)
    (s : x.arr.map f.ker ≤ f.ker) : ∃ z : V.End, Rel f x z := by
  refine ⟨⟨(f ⊚ x.arr).outOf f, by simp [o.tgt]⟩, (outOf_comp e (by simp [o.src]) ?_).symm⟩
  rw [ker_comp (by simp [o.src])]
  have h : f.ker ≤ x.arr.src.full := by
    rw [x.on.src, ← o.src]
    exact ker_le_full f
  exact (map_le_iff_le_comap h).mp s

end Rel

variable {k : Type} [Field k] [C.Linear k] {A : Type} [CommRing A] [Algebra k A]

theorem Rel.scalar (o : f :ₒ W ⟶ V) (r : k) :
    Rel f (algebraMap k W.End r) (algebraMap k V.End r) :=
  (comp_sca r o.src).trans (sca_comp r o.tgt).symm

theorem exists_left (b : A →ₐ[k] V.End) (o : f :ₒ W ⟶ V) (m : f.Mono)
    (s : ∀ a, (b a).arr.map f.im ≤ f.im) :
    ∃ g : A →ₐ[k] W.End, Intertwines g b f := by
  choose t ht using fun a => Rel.exists_left o m (s a)
  exact ⟨{
    toFun := t
    map_one' := (ht 1).mono (by rw [map_one]; exact Rel.one o) o m
    map_zero' := (ht 0).mono (by rw [map_zero]; exact Rel.zero o) o m
    map_mul' x y := (ht (x*y)).mono (by rw [map_mul]; exact (ht x).mul (ht y)) o m
    map_add' x y := (ht (x+y)).mono (by rw [map_add]; exact (ht x).add (ht y)) o m
    commutes' r := (ht _).mono (by rw [b.commutes]; exact Rel.scalar o r) o m
  }, o, ht⟩

theorem exists_right (b : A →ₐ[k] W.End) (o : f :ₒ W ⟶ V) (m : f.Epi)
    (s : ∀ a, (b a).arr.map f.ker ≤ f.ker) :
    ∃ g : A →ₐ[k] V.End, Intertwines b g f := by
  choose t ht using fun a => Rel.exists_right o m (s a)
  exact ⟨{
    toFun := t
    map_one' := (ht 1).epi (by rw [map_one]; exact Rel.one o) o m
    map_zero' := (ht 0).epi (by rw [map_zero]; exact Rel.zero o) o m
    map_mul' x y := (ht (x*y)).epi (by rw [map_mul]; exact (ht x).mul (ht y)) o m
    map_add' x y := (ht (x+y)).epi (by rw [map_add]; exact (ht x).add (ht y)) o m
    commutes' r := (ht _).epi (by rw [b.commutes]; exact Rel.scalar o r) o m
  }, o, ht⟩

variable {a a' : A →ₐ[k] W.End} {b b' : A →ₐ[k] V.End}

theorem rel (h : Intertwines a b f) (x) : Rel f (a x) (b x) := h.comm x

theorem mono (h : Intertwines a b f) (i : Intertwines a' b f) (m : f.Mono) :
    a = a' :=
  AlgHom.ext fun x => (h.rel x).mono (i.rel x) h.on m

theorem epi (h : Intertwines a b f) (i : Intertwines a b' f) (e : f.Epi) :
    b = b' :=
  AlgHom.ext fun x => (h.rel x).epi (i.rel x) h.on e

theorem im (h : Intertwines a b f) (x) : (b x).arr.map f.im ≤ f.im := by
  rw [← im_comp, ← h.comm]
  exact im_comp_le_im ..

theorem ker (h : Intertwines a b f) (x) : (a x).arr.map f.ker ≤ f.ker := by
  have l : f.ker ≤ (a x).arr.src.full := by rw [(a x).on.src, ← h.on.src]; exact ker_le_full f
  rw [map_le_iff_le_comap l, ← ker_comp (by simp [h.on.src]), h.comm]
  exact ker_le_ker_comp ..

theorem comp {Z : C.Ob} {c : A →ₐ[k] Z.End} {g : C.Arr}
    (h : Intertwines b c g) (i : Intertwines a b f) :
    Intertwines a c (g ⊚ f) where
  on := h.on.comp i.on
  comm x := by rw [comp_assoc, i.comm, ← comp_assoc, h.comm, comp_assoc]

theorem stable_map {U : C.Cut} (h : Intertwines a b f)
    (s : ∀ x, (a x).arr.map U ≤ U) (x) :
    (b x).arr.map (f.map U) ≤ f.map U := by
  rw [← map_comp, ← h.comm, map_comp]
  exact f.map_mono (s x)

theorem stable_comap {U : C.Cut} (h : Intertwines a b f)
    (s : ∀ x, (b x).arr.map U ≤ U) (x) :
    (a x).arr.map (f.comap U) ≤ f.comap U := by
  have l : (a x).arr.map (f.comap U) ≤ f.src.full := by
    rw [h.on.src]; simpa using (a x).arr.map_le_full (f.comap U)
  rw [← map_le_iff_le_comap l, ← map_comp, h.comm, map_comp, map_comap]
  exact ((b x).arr.map_mono inf_le_right).trans (s x)

end Intertwines

namespace Op

variable {k : Type} [Field k] {X : AG.Space k} [C.Linear k] {P : Op W X}

theorem stable_full (P : Op W X) : P.Stable W.full := by
  intro x
  simpa using (P.act x).arr.map_le_full W.full

theorem stable_bot (P : Op W X) : P.Stable ⊥ := by intro; simp

theorem Stable.inf {U V : C.Cut} (h : P.Stable U) (i : P.Stable V) : P.Stable (U ⊓ V) :=
  fun x => le_inf (((P.act x).arr.map_mono inf_le_left).trans (h x))
    (((P.act x).arr.map_mono inf_le_right).trans (i x))

theorem Stable.sup {U V : C.Cut} (h : P.Stable U) (i : P.Stable V) : P.Stable (U ⊔ V) := by
  intro x
  rw [Arr.map_sup]
  exact sup_le_sup (h x) (i x)

variable [C.Ab] {U : C.Cut}

theorem Stable.incl (s : P.Stable U) : P.Stable (W.incl U).im := by
  rw [W.im_incl_inf]
  exact s.inf P.stable_full

theorem Stable.proj (s : P.Stable U) : P.Stable (W.proj U).ker := by
  rw [W.ker_proj_inf]
  exact s.inf P.stable_full

def subAct (P : Op W X) (s : P.Stable U) : P.A →ₐ[k] (W.sub U).End :=
  (Intertwines.exists_left P.act (W.incl_on U) (W.mono_incl U) s.incl).choose

def quotAct (P : Op W X) (s : P.Stable U) : P.A →ₐ[k] (W.quot U).End :=
  (Intertwines.exists_right P.act (W.proj_on U) (W.epi_proj U) s.proj).choose

/-- Operator action restricted to an invariant cut. -/
@[expose] def sub (P : Op W X) (s : P.Stable U) : Op (W.sub U) X :=
  P.withAct (P.subAct s)

/-- Operator action descended modulo an invariant cut. -/
@[expose] def quot (P : Op W X) (s : P.Stable U) : Op (W.quot U) X :=
  P.withAct (P.quotAct s)

theorem intertwines_sub (P : Op W X) (s : P.Stable U) :
    Intertwines (P.subAct s) P.act (W.incl U) :=
  (Intertwines.exists_left P.act (W.incl_on U) (W.mono_incl U) s.incl).choose_spec

theorem intertwines_quot (P : Op W X) (s : P.Stable U) :
    Intertwines P.act (P.quotAct s) (W.proj U) :=
  (Intertwines.exists_right P.act (W.proj_on U) (W.epi_proj U) s.proj).choose_spec

variable {S : Shell C} {c : Chart S ℝ} {q : S.Shapes} {F : S.F}

theorem Robust.sub (h : P.Robust c q F) (r : c.Reg F U) (s : P.Stable U) :
    (P.sub s).Robust c q (q.sub F U) :=
  h.subAct r (P.intertwines_sub s)

theorem Robust.quot (h : P.Robust c q F) (r : c.Reg F U) (s : P.Stable U) :
    (P.quot s).Robust c q (q.quot F U) :=
  h.quotAct r (P.intertwines_quot s)

theorem sub_stable_iff (P : Op W X) (s : P.Stable U) {Y : C.Cut}
    (hy : Y ≤ (W.sub U).full) :
    (P.sub s).Stable Y ↔ P.Stable ((W.incl U).map Y) := by
  constructor
  · intro g
    exact (P.intertwines_sub s).stable_map g
  · intro g
    rw [← (W.mono_incl U).comap_map hy]
    exact (P.intertwines_sub s).stable_comap g

theorem quot_stable_iff (P : Op W X) (s : P.Stable U) {Y : C.Cut}
    (hy : Y ≤ (W.quot U).full) :
    (P.quot s).Stable Y ↔ P.Stable ((W.proj U).comap Y) := by
  constructor
  · intro g
    exact (P.intertwines_quot s).stable_comap g
  · intro g
    rw [← (W.epi_proj U).map_comap hy]
    exact (P.intertwines_quot s).stable_map g

end Op
end OAI.NumberTheory.BSD.RADCOM.C11
