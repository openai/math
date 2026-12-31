module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fixed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero

/-! # Cohomology commutes with directed colimits -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Function

variable {I : Type*}

section
variable [Category* I] {A B : I → Ab} {U V : Ab}
variable {a : Ab.Transitions A} {b : Ab.Transitions B}
  {u : ∀ i, A i →+ U} {v : ∀ i, B i →+ V}

public theorem Colim.transfer (h : Colim a u)
    {f : ∀ i, A i →+ B i} {g : U →+ V}
    (hf : ∀ i, Bijective (f i)) (hg : Bijective g)
    (tf : ∀ {i j} (p : i ⟶ j) x, f j (a p x) = b p (f i x))
    (tg : ∀ i x, g (u i x) = v i (f i x)) :
    Colim b v where
  id i y := by
    obtain ⟨x, rfl⟩ := (hf i).2 y
    rw [← tf, h.id]
  comp {i j k} p q y := by
    obtain ⟨x, rfl⟩ := (hf i).2 y
    rw [← tf, ← tf, ← tf, h.comp]
  w {i j} p y := by
    obtain ⟨x, rfl⟩ := (hf i).2 y
    rw [← tf, ← tg, h.w, tg]
  rep y := by
    obtain ⟨z, rfl⟩ := hg.2 y
    obtain ⟨i, x, rfl⟩ := h.rep z
    exact ⟨i, _, (tg i x).symm⟩
  kill {i} y hy := by
    obtain ⟨x, rfl⟩ := (hf i).2 y
    obtain ⟨j, p, e⟩ := h.kill x (hg.1 (by rw [tg, hy, map_zero]))
    exact ⟨j, p, by rw [← tf, e, map_zero]⟩

public theorem Colim.reflect (h : Colim b v)
    {f : ∀ i, A i →+ B i} {g : U →+ V}
    (hf : ∀ i, Bijective (f i)) (hg : Bijective g)
    (tf : ∀ {i j} (p : i ⟶ j) x, f j (a p x) = b p (f i x))
    (tg : ∀ i x, g (u i x) = v i (f i x)) :
    Colim a u where
  id i x := (hf i).1 (by rw [tf, h.id])
  comp p q x := (hf _).1 (by rw [tf, tf, tf, h.comp])
  w p x := hg.1 (by rw [tg, tf, h.w, tg])
  rep z := by
    obtain ⟨i, y, e⟩ := h.rep (g z)
    obtain ⟨x, rfl⟩ := (hf i).2 y
    exact ⟨i, x, hg.1 ((tg ..).trans e)⟩
  kill {i} x hx := by
    obtain ⟨j, p, e⟩ := h.kill (f i x) (by rw [← tg, hx, map_zero])
    exact ⟨j, p, (hf j).1 (by rw [tf, e, map_zero])⟩
end

variable [Preorder I] {S : Site} {X : Spc}

namespace Coeff
namespace Rel
variable {A A' A'' B : Coeff X} {f : A.Hom B} {f' : A'.Hom B} {f'' : A''.Hom B}
  {u : A.Hom A'} {u' : A'.Hom A''} {u'' : A.Hom A''}
  (h : f'.comp u = f) (h' : f''.comp u' = f') (h'' : f''.comp u'' = f)
  {V : Spc} (v : V ⟶ X)

private noncomputable def map : f.fiber.Hom f'.fiber :=
  f.mapFiber f' u B.id h

private lemma comp (e : u'.comp u = u'') :
    (map h').comp (map h) = map h'' := by
  subst u''
  ext W w n x
  cases n <;> rfl

include h

private lemma e (n x) :
    (f'.app v).f n ((u.app v).f n x) = ((B.val v).id.f n) ((f.app v).f n x) := by
  rw [← h]; rfl

private lemma out (n x) :
    ((f'.app v).outFiber.H n) (((map h).app v).H n x) =
      (u.app v).H n ((f.app v).outFiber.H n x) :=
  (f.app v).out_map _ _ _ (e h v) n x

private lemma loop (n x) :
    ((map h).app v).H (n+1) ((f.app v).loop n x) = (f'.app v).loop n x := by
  refine ((f.app v).map_loop _ _ _ (e h v) n x).trans ?_
  rw [Cx.Hom.id_H]
  rfl

variable (p : S.Pt X)

private lemma stalk_out (n x) :
    (f'.outFiber.H n).stalk S p.x (((map h).H n).stalk S p.x x) =
      (u.H n).stalk S p.x ((f.outFiber.H n).stalk S p.x x) := by
  obtain ⟨M, x, rfl⟩ := (f.fiber.H n).exists_germ x
  simp only [Psh.Hom.stalk_germ]
  exact congrArg _ (out h M.u n x)

private lemma stalk_loop (n x) :
    ((map h).H (n+1)).stalk S p.x ((f.loop n).stalk S p.x x) =
      (f'.loop n).stalk S p.x x := by
  obtain ⟨M, x, rfl⟩ := (B.H n).exists_germ x
  simp only [Psh.Hom.stalk_germ]
  exact congrArg _ (loop h M.u n x)

end Rel

private lemma comp_stalk (p : S.Pt X) {A B C : Coeff X} (u : A.Hom B) (v : B.Hom C)
    (n x) :
    ((v.comp u).H n).stalk S p.x x = (v.H n).stalk S p.x ((u.H n).stalk S p.x x) := by
  obtain ⟨M, x, rfl⟩ := (A.H n).exists_germ x
  simp only [Psh.Hom.stalk_germ]
  apply congrArg
  change (((v.app M.u).comp _).H n) x = _
  rw [Cx.Hom.comp_H]
  rfl

variable [IsDirectedOrder I] {A : I → Coeff X} {B : Coeff X}
  (t : ∀ {i j}, i ≤ j → (A i).Hom (A j)) (f : ∀ i, (A i).Hom B)
  (hid : ∀ i, t (le_refl i) = (A i).id)
  (comp : ∀ {i j k} (a : i ≤ j) (b : j ≤ k), (t b).comp (t a) = t (a.trans b))
  (w : ∀ {i j} (a : i ≤ j), (f j).comp (t a) = f i)
  (descA : ∀ i, (A i).Descent S) (descB : B.Descent S)
  (loc : ∀ (p : S.Pt X) (n : ℕ), Colim
    (fun a => ((t (leOfHom a)).H n).stalk S p.x)
    (fun i => ((f i).H n).stalk S p.x))

include comp loc in
private lemma loc_fiber (p : S.Pt X) (n : ℕ) (i : I)
    (x : ((f i).fiber.H n).stalk S p.x) :
    ∃ j, ∃ a : i ≤ j, ((Rel.map (w a)).H n).stalk S p.x x = 0 := by
  have ex := Psh.stalk_exact S ((f i).outFiber.H n) ((f i).H n) p.x
    (fun M => ((f i).app M.u).exact_out n)
  obtain ⟨j, a', e⟩ := (loc p n).kill _ (ex.apply_apply_eq_zero x)
  let a := leOfHom a'
  let y := ((Rel.map (w a)).H n).stalk S p.x x
  have hy : ((f j).outFiber.H n).stalk S p.x y = 0 :=
    (Rel.stalk_out ..).trans e
  cases n with
  | zero =>
    refine ⟨j, a, ((f j).outFiber.H 0).stalk_injective S p.x
      (fun M => ((f j).app M.u).out_injective) ?_⟩
    exact hy.trans (map_zero _).symm
  | succ m =>
    obtain ⟨z, hz⟩ := (Psh.stalk_exact S ((f j).loop m) ((f j).outFiber.H _) p.x
      (fun M => ((f j).app M.u).exact_fiber m) y).mp hy
    obtain ⟨k, z', hz'⟩ := (loc p m).rep z
    obtain ⟨l, b, c⟩ := exists_ge_ge j k
    refine ⟨l, a.trans b, ?_⟩
    unfold y at hz
    rw [← Rel.comp (w a) (w b) _ (comp a b), comp_stalk p, ← hz, Rel.stalk_loop]
    exact (Psh.stalk_exact S ((f l).H m) ((f l).loop m) p.x
      (fun M => ((f l).app M.u).exact_loop m) z).mpr
        ⟨_, ((loc p m).w (homOfLE c) _).trans hz'⟩

include hid comp w descA descB loc in
public theorem fixed_colim [S.Spatial] [QcqsScheme X] [Nonempty I] (n : ℕ) :
    Colim (fun a => (t (leOfHom a)).atX.H n) (fun i => (f i).atX.H n) := by
  have hk := fixed_kill S (fun i => (f i).fiber) (fun a => Rel.map (w a))
    (fun a b => Rel.comp _ _ _ (comp a b))
    (fun i => descent_fiber _ (descA i) descB) (loc_fiber t f comp w loc)
  constructor
  · constructor
    · intro i x
      rw [hid]
      change ((A i).Ob.id.H n) x = x
      rw [Cx.Hom.id_H]
      rfl
    · intro i j k a b x
      rw [← comp (leOfHom a) (leOfHom b), Hom.atX, Hom.comp_app, Cx.Hom.comp_H]
      rfl
  · intro i j a x
    rw [← w (leOfHom a)]
    symm
    rw [Hom.atX, Hom.comp_app, Cx.Hom.comp_H]
    rfl
  · intro x
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j, a, hx⟩ := hk (n+1) i ((f i).atX.loop n x)
    exact ⟨j, ((f j).atX.exact_loop n x).mp
      ((Rel.loop (w a) (𝟙 _) n x).symm.trans hx)⟩
  · intro i x hx
    obtain ⟨y, rfl⟩ := ((f i).atX.exact_out n x).mp hx
    obtain ⟨j, a, h⟩ := hk n i y
    exact ⟨j, homOfLE a, (Rel.out (w a) _ n y).symm.trans (by rw [h, map_zero])⟩

private lemma derived_comp (S : Site) {D E F : Coeff X} (g : E.Hom F) (f : D.Hom E) :
    (g.derived S).comp (f.derived S) = (g.comp f).derived S := by
  apply Hom.ext
  funext U u
  exact ((g.pull u).comp_R S (f.pull u)).symm

include hid comp w loc in
public theorem fixed_colim_HH [S.Spatial] [QcqsScheme X] [Nonempty I] (n : ℕ) :
    Colim (fun a => (t (leOfHom a)).HH S n) (fun i => (f i).HH S n) := by
  refine fixed_colim (fun a => (t a).derived S) (fun i => (f i).derived S) ?_
    (fun a b => by rw [derived_comp, comp]) (fun a => by rw [derived_comp, w])
    (fun i => (A i).descent_derived S) (B.descent_derived S) ?_ n
  · intro i
    rw [hid]
    apply Hom.ext
    funext U u
    exact id_R S (A := (A i).pull u)
  · intro p m
    have h (D : Coeff X) :=
      ((D.unit S).local_iff S).mp (D.local_unit S) p m
    apply (loc p m).transfer (fun i => h (A i)) (h B)
    · intro i j a x
      rw [← comp_stalk p, ← comp_stalk p, Hom.derived_unit]
    · intro i x
      rw [← comp_stalk p, ← comp_stalk p, Hom.derived_unit]

end Coeff

namespace Psh

private lemma pos (p : S.Pt X) (D : Psh X) (m : ℕ) :
    Subsingleton ((D.one.H (m+1)).stalk S p.x) := by
  constructor
  intro x y
  obtain ⟨M, a, h⟩ := (D.one.H (m+1)).exists_germ (x-y)
  apply sub_eq_zero.mp
  have ha : a = 0 := by
    change @Eq ((Cx.one (D.val M.u)).H _) _ _
    exact Subsingleton.elim ..
  rw [← h, ha, map_zero]

private lemma nat (p : S.Pt X) {D E : Psh X} (f : D.Hom E) (x) :
    E.classZero.stalk S p.x (f.stalk S p.x x) =
      (f.one.H 0).stalk S p.x (D.classZero.stalk S p.x x) := by
  obtain ⟨M, x, rfl⟩ := D.exists_germ x
  simp only [Hom.stalk_germ]
  rfl

public theorem fixed_colim [IsDirectedOrder I] [S.Spatial] [QcqsScheme X] [Nonempty I]
    {A : I → Psh X} {B : Psh X}
    (t : ∀ {i j}, i ≤ j → (A i).Hom (A j)) (f : ∀ i, (A i).Hom B)
    (hid : ∀ i, t (le_refl i) = (A i).id)
    (comp : ∀ {i j k} (a : i ≤ j) (b : j ≤ k), (t b).comp (t a) = t (a.trans b))
    (w : ∀ {i j} (a : i ≤ j), (f j).comp (t a) = f i)
    (loc : ∀ p : S.Pt X, Colim (fun a => (t (leOfHom a)).stalk S p.x)
      (fun i => (f i).stalk S p.x))
    (n : ℕ) : Colim (fun a => (t (leOfHom a)).H S n) (fun i => (f i).H S n) := by
  refine Coeff.fixed_colim_HH (S := S) (fun a => (t a).one) (fun i => (f i).one)
    (fun i => by rw [hid, id_one])
    (fun a b => by rw [← Hom.comp_one, comp]) (fun a => by rw [← Hom.comp_one, w]) ?_ n
  intro p m
  cases m with
  | zero =>
    have h (D : Psh X) :=
      D.classZero.stalk_bijective S p.x (fun M => D.classZero_bijective M.u)
    exact (loc p).transfer (fun i => h (A i)) (h B) (fun _ => nat p _) (fun _ => nat p _)
  | succ m =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact {
      id := fun _ _ => (pos p _ _).allEq ..
      comp := fun _ _ _ => (pos p _ _).allEq ..
      w := fun _ _ => (pos p _ _).allEq ..
      rep := fun _ => ⟨i, 0, (pos p _ _).allEq ..⟩
      kill := fun _ _ => ⟨_, 𝟙 _, (pos p _ _).allEq ..⟩
    }

end Psh

/-- On a qcqs scheme, cohomology commutes with directed colimits of sheaves,
presented stalkwise. -/
public theorem Sh.fixed_colim [IsDirectedOrder I] [Nonempty I]
    [S.Spatial] [QcqsScheme X] {A : I → Sh S X} {B : Sh S X}
    (t : ∀ {i j}, i ≤ j → (A i).Hom (A j)) (f : ∀ i, (A i).Hom B)
    (loc : ∀ p, Colim (fun a => (t (leOfHom a)).pt p) (fun i => (f i).pt p))
    (n : ℕ) : Colim (fun a => (t (leOfHom a)).H n) (fun i => (f i).H n) := by
  refine Psh.fixed_colim (S := S) (fun a => (t a).psh) (fun i => (f i).psh) ?_ ?_ ?_ ?_ n
  · intro i
    rw [← id_psh]
    apply congrArg
    ext p x
    exact (loc p).id i x
  · intro i j k a b
    rw [← Hom.comp_psh]
    apply congrArg
    ext p x
    exact ((loc p).comp (homOfLE a) (homOfLE b) x).symm
  · intro i j a
    rw [← Hom.comp_psh]
    apply congrArg
    ext p x
    exact (loc p).w (homOfLE a) x
  · intro p
    exact (loc p).reflect (fun i => (A i).bijective_atPoint p) (B.bijective_atPoint p)
      (fun a => (t _).atPoint p) (fun i => (f i).atPoint p)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
