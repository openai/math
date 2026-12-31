module

public import OAI.GroupTheory.Langlands.GC.Pair
public import OAI.GroupTheory.Langlands.GC.Cx.Rel

/-!
# Cup with one relative input
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Cx

variable {A B C A' B' C' : Cx} {i j k : ℕ}

namespace Pair

variable (p : Pair A B C)

@[expose] def prevMul : ∀ {i j k}, i+j=k → A.X i →+ B.Prev j →+ C.Prev k
  | _,0,_,_ => 0
  | i,j+1,k+1,h => p.mul (i := i) (j := j) (k := k) (by omega)
  | _,_+1,0,h => by omega

theorem d_prevMul (h : i+j=k) (x y) :
    C.dPrev k (p.prevMul h x y) =
      p.prevMul (i := i+1) (j := j) (k := k+1) (by omega) (A.d i x) y +
        sign i (p.mul h x (B.dPrev j y)) := by
  cases j with
  | zero =>
    change C.dPrev k 0 = 0 + sign i (p.mul h x 0)
    rw [map_zero, map_zero, map_zero, add_zero]
  | succ j =>
    subst k
    exact p.leibniz (show i+j=i+j from rfl) _ _

theorem sign_pair {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (i) (x : M) (y : N) : sign i (x,y) = (sign i x, sign i y) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sign_succ, ih]; rfl

variable (q : Pair A' B' C') (f : Hom A A') (g : Hom B B') (e : Hom C C')

variable (comm : ∀ {i j k} (h : i+j=k) x y,
  e.f k (p.mul h x y) = q.mul h (f.f i x) (g.f j y))

/-- Pairing absolute with relative complexes into relative, for compatible pairings. -/
@[expose] def rel
    (comm : ∀ {i j k} (h : i+j=k) x y,
      e.f k (p.mul h x y) = q.mul h (f.f i x) (g.f j y)) :
    Pair A g.rel e.rel where
  mul {i j k} h := biadd (fun x y ↦
    (p.mul h x y.1, sign i (q.prevMul h (f.f i x) y.2)))
    (by
      intro x z y
      rw [map_add, AddMonoidHom.add_apply, map_add (f.f i), map_add, AddMonoidHom.add_apply,
        map_add]
      rfl)
    (by
      intro x y z
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      rfl)
  leibniz {i j k} h x y := by
    simp only [biadd_apply, sign_pair, Prod.mk_add_mk]
    apply Prod.ext
    · exact p.leibniz h x y.1
    · let hL : i+1+j=k+1 := by omega
      change e.f k (p.mul h x y.1) - C'.dPrev k (sign i (q.prevMul h (f.f i x) y.2)) =
        sign (i+1) (q.prevMul hL (f.f _ (A.d i x)) y.2) +
        sign i (sign i (q.mul h (f.f i x) (g.f _ y.1 - B'.dPrev j y.2)))

      rw [comm, map_sign, d_prevMul, f.comm, map_add, sign_sign, sign_succ, sign_sign,
        map_sub, sub_add_eq_sub_sub, sub_eq_add_neg (q.mul _ _ _), add_comm _ (-_),
        add_sub_assoc]

theorem rel_mul (h : i+j=k) (x y) :
    (p.rel q f g e comm).mul h x y =
      (p.mul h x y.1, sign i (q.prevMul h (f.f i x) y.2)) := rfl

theorem rel_mul_relIn (h : i+j=k) (x y) :
    (p.rel q f g e comm).mul (show i+(j+1)=k+1 by omega) x (g.relIn j y) =
      e.relIn k (sign i (q.mul h (f.f i x) y)) := by
  rw [rel_mul, Hom.relIn_apply, Hom.relIn_apply]
  apply Prod.ext
  · exact map_zero _
  · rfl

theorem rel_cup_bd (h : i+j=k) (x y) :
    (p.rel q f g e comm).cup (show i+(j+1)=k+1 by omega) x (g.bd j y) =
      e.bd k (sign i (q.cup h (f.h i x) y)) := by
  obtain ⟨x,hx,rfl⟩ := A.exists_cls x
  obtain ⟨y,hy,rfl⟩ := B'.exists_cls y
  rw [g.bd_cls hy, cup_cls _ _ hx (g.cycle_relIn hy), rel_mul_relIn _ _ _ _ _ _ h,
    f.h_cls hx, q.cup_cls h (f.cycle hx) hy,
    ← cls_sign _ (q.cycle h (f.cycle hx) hy), Hom.bd_cls]
  rw [map_sign, q.cycle h (f.cycle hx) hy, map_zero]

end Pair
end OAI.GroupTheory.Langlands.GC.Cx
