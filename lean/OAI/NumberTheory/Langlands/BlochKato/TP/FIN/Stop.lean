module

public import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Stone
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.MVProd

/-!
## The hot and stake two-width square, and its boundary

An MV square gives boundary wide-sections → base-H¹. We prove
surjectivity (if hot and stake H¹ vanish), the cochain description
with prescribed cocycle, the kernel, naturality; also the kernel
after rational inverse limit.

Here we use difference on hot and stake splitting: z=a−b,
da=db=x gives ∂z=[x]. Thus b is the negative of what a sum convention
could use.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open scoped LiftChain
open Tower Function

structure Stop (R : Type) [Ring R] where
  D : LiftChain R
  H : LiftChain R
  S : LiftChain R
  W : LiftChain R
  dh : D ⟶l H
  ds : D ⟶l S
  hw : H ⟶l W
  sw : S ⟶l W

namespace Stop

variable {R : Type} [Ring R]
variable (X Y : Stop R)

def Cart : Prop :=
  ∀ n, DC.MV (X.dh.f n) (X.ds.f n) (X.hw.f n) (X.sw.f n)

structure Map where
  d : X.D ⟶l Y.D
  h : X.H ⟶l Y.H
  s : X.S ⟶l Y.S
  w : X.W ⟶l Y.W

def identity : Map X X := ⟨LiftChain.id _, LiftChain.id _, LiftChain.id _, LiftChain.id _⟩

variable {X Y}
structure Map.Nat (f : Map X Y) : Prop where
  dh (n z) : (f.h.f n).f ((X.dh.f n).f z) = (Y.dh.f n).f ((f.d.f n).f z)
  ds (n z) : (f.s.f n).f ((X.ds.f n).f z) = (Y.ds.f n).f ((f.d.f n).f z)
  hw (n z) : (f.w.f n).f ((X.hw.f n).f z) = (Y.hw.f n).f ((f.h.f n).f z)
  sw (n z) : (f.w.f n).f ((X.sw.f n).f z) = (Y.sw.f n).f ((f.s.f n).f z)

lemma nat_identity : (identity X).Nat :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

namespace Cart

variable (h : X.Cart) (k : Y.Cart)

/-- Boundary at one level. -/
def step (h : X.Cart) (n : ℕ) :
    (X.W.X n).cycles 0 →ₗ[R] (X.D.X n).H 1 :=
  (h n).prod_short.δ 0 1 rfl ∘ₗ (X.W.X n).mkH 0

variable {n : ℕ}

lemma step_eq (z : (X.W.X n).cycles 0)
    {a : X.H.X n} {b : X.S.X n} (hz : (X.hw.f n).f a - (X.sw.f n).f b = z.val)
    {x} (dx : (X.D.X n).d x = 0)
    (ha : (X.H.X n).d a = (X.dh.f n).f x) (hb : (X.S.X n).d b = (X.ds.f n).f x) :
    h.step n z = (X.D.X n).cls 1 x := by
  rw [step, LinearMap.comp_apply, ← DC.cls_val, ← hz]
  rw [sub_eq_add_neg]
  refine (h n).prod_short.δ_cls' 0 1 rfl dx (y := (a, b)) ?_ (Prod.ext ha.symm hb.symm)
  rw [sub_eq_add_neg] at hz
  exact (congrArg _ hz).trans z.prop.2

/-- Cochain splitting in degree zero, with prescribed cocycle. -/
lemma split (z : (X.W.X n).cycles 0)
    {x} (px : (X.D.X n).p 1 x = x) (dx : (X.D.X n).d x = 0)
    (e : h.step n z = (X.D.X n).cls 1 x) :
    ∃ a b,
      (X.hw.f n).f a - (X.sw.f n).f b = z.val ∧
      (X.H.X n).p 0 a = a ∧ (X.S.X n).p 0 b = b ∧
      (X.H.X n).d a = (X.dh.f n).f x ∧ (X.S.X n).d b = (X.ds.f n).f x := by
  obtain ⟨a, b, zab⟩ : ∃ a b, (X.hw.f n).f a - (X.sw.f n).f b = z.val := by
    obtain ⟨a, b, eq⟩ := (h n).split z.val
    exact ⟨a, -b, by rwa [map_neg, sub_neg_eq_add]⟩
  obtain ⟨y, ay, by'⟩ := (h n).glue (show
      (X.hw.f n).f ((X.H.X n).d a) = (X.sw.f n).f ((X.S.X n).d b) by
    rw [←DC.Hom.d_f, ←DC.Hom.d_f, ←sub_eq_zero, ←map_sub, zab, z.prop.2])
  have dy : (X.D.X n).d y = 0 :=
    (h n).inj (by rw [←DC.Hom.d_f, ay, DC.dd]) (by rw [←DC.Hom.d_f, by', DC.dd])
  have cls : (X.D.X n).cls 1 (x-y) = 0 := by
    rw [DC.cls_sub _ _ dx dy, ←e, h.step_eq z zab dy ay.symm by'.symm, sub_self]
  obtain ⟨v, hv⟩ := (DC.cls_eq_zero_p _ _ (by rw [map_sub, dx, dy, sub_zero])).mp cls
  have yv : (X.D.X n).p 1 (y + (X.D.X n).d v) = x := by
    rw [hv, map_add, DC.pp_self, map_sub, px, add_sub_cancel]
  refine ⟨(X.H.X n).p 0 (a+(X.dh.f n).f v), (X.S.X n).p 0 (b+(X.ds.f n).f v),
    ?_, DC.pp_self .., DC.pp_self ..,?_,?_⟩
  · rw [←DC.Hom.p_f, ←DC.Hom.p_f, ←map_sub, map_add, map_add,(h n).comm,
      add_sub_add_right_eq_sub, zab, z.prop.1]
  · rw [DC.dp, zero_add, map_add, DC.Hom.d_f, ←ay, ←map_add, DC.Hom.p_f, yv]
  · rw [DC.dp, zero_add, map_add, DC.Hom.d_f, ←by', ←map_add, DC.Hom.p_f, yv]

lemma step_surjective (ha : (X.H.X n).Van 1) (hb : (X.S.X n).Van 1) :
    Surjective (h.step n) := by
  intro x
  have := DC.van_prod ha hb
  obtain ⟨z, hz⟩ := ((h n).prod_short.exact_δ_H 0 1 rfl x).mp (Subsingleton.elim ..)
  obtain ⟨w, rfl⟩ := (X.W.X n).mkH_surjective 0 z
  exact ⟨w, hz⟩

lemma step_zero (z : (X.W.X n).cycles 0) :
    h.step n z = 0 ↔ ∃ a b, (X.hw.f n).cycles 0 a + (X.sw.f n).cycles 0 b = z := by
  rw [← (X.D.X n).cls_zero 1]
  constructor
  · intro eq
    obtain ⟨a, b, zab, pa, pb, da, db⟩ := h.split z (map_zero _) (map_zero _) eq
    rw [map_zero] at da db
    exact ⟨⟨a, pa, da⟩, -⟨b, pb, db⟩, by rw [map_neg, ←sub_eq_add_neg]; exact Subtype.ext zab⟩
  · rintro ⟨a, b, rfl⟩
    refine h.step_eq _ (a := a) (b := -b.val) ?_ (map_zero _)
      (by rw [map_zero, a.prop.2]) (by rw [map_zero, map_neg, b.prop.2, neg_zero])
    rw [map_neg, sub_neg_eq_add]; rfl

def bd (h : X.Cart) : X.W.cycles 0 ⟶t X.D.H 1 where
  f := h.step
  down_f {m n} le z := by
    obtain ⟨x, px, dx, cx⟩ := DC.exists_cls _ (h.step n z)
    obtain ⟨a, b, zab, -, -, da, db⟩ := h.split z px dx cx.symm
    refine Eq.trans (congrArg _ cx.symm) ?_
    refine ((X.D.down le).H_cls 1 dx).trans (.symm ?_)
    refine h.step_eq _ (a := (X.H.down le).f a) (b := (X.S.down le).f b) ?_ ?_ ?_ ?_
    · rw [← X.hw.down_f, ← X.sw.down_f, ← map_sub, zab]; rfl
    · rw [DC.Hom.d_f, dx, map_zero]
    · rw [DC.Hom.d_f, da, X.dh.down_f]
    · rw [DC.Hom.d_f, db, X.ds.down_f]

lemma step_nat {f : Map X Y} (hf : f.Nat) (z : (X.W.X n).cycles 0) :
    k.step n ((f.w.f n).cycles 0 z) = (f.d.f n).H 1 (h.step n z) := by
  obtain ⟨x, px, dx, cx⟩ := DC.exists_cls _ (h.step n z)
  obtain ⟨a, b, zab, -, -, da, db⟩ := h.split z px dx cx.symm
  rw [← cx, (f.d.f n).H_cls 1 dx]
  refine k.step_eq _ (a := (f.h.f n).f a) (b := (f.s.f n).f b) ?_ ?_ ?_ ?_
  · rw [← hf.hw, ← hf.sw, ← map_sub, zab]; rfl
  · rw [DC.Hom.d_f, dx, map_zero]
  · rw [DC.Hom.d_f, da, hf.dh]
  · rw [DC.Hom.d_f, db, hf.ds]

end Cart
end Stop

/-- Exactness with two inputs commutes with L under Stone. -/
lemma pair_exact_L {E : Point} {A B C D : Tower E.R}
    (f : A ⟶t C) (g : B ⟶t C) (h : C ⟶t D)
    (ha : A.Stone) (hb : B.Stone) (hc : C.Stone)
    (exact : ∀ n z, h.f n z = 0 ↔ ∃ x y, f.f n x + g.f n y = z)
    (p : ℕ) (z : C.L p) :
    h.L p z = 0 ↔ ∃ x y, f.L p x + g.L p y = z := by
  let k := f.comp (A.fst B) + g.comp (A.snd B)
  have hh : Exact (k.L p) (h.L p) := by
    refine Ob.Lmap_exact p (k.lim_exact_of_stone (ha.prod hb) hc h ?_)
    intro n z
    rw [exact]
    exact ⟨fun ⟨x, y, e⟩ => ⟨(x, y), e⟩, fun ⟨x, e⟩ => ⟨x.1, x.2, e⟩⟩
  have eq (x) : k.L p x = f.L p (A.prodL B p x).1 + g.L p (A.prodL B p x).2 := by
    unfold k
    rw [Hom.add_L, Hom.comp_L, Hom.comp_L, prodL_apply]; rfl
  rw [hh z]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_,_,(eq x).symm⟩
  · rintro ⟨x, y, rfl⟩
    refine ⟨(A.prodL B p).symm (x, y), ?_⟩
    rw [eq, LinearEquiv.apply_symm_apply]

lemma Stop.Cart.bd_L_zero {E : Point} {X : Stop E.R} (h : X.Cart)
    (ha : (X.H.cycles 0).Stone) (hb : (X.S.cycles 0).Stone) (hc : (X.W.cycles 0).Stone)
    (p : ℕ) (z : (X.W.cycles 0).L p) :
    h.bd.L p z = 0 ↔ ∃ x y, (X.hw.cycles 0).L p x + (X.sw.cycles 0).L p y = z :=
  pair_exact_L (X.hw.cycles 0) (X.sw.cycles 0) h.bd ha hb hc (fun _ => h.step_zero) p z

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
