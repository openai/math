module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BiAPI

/-! Detection principle: if Pic classes detected on base change and
at zero, then biadditivity as well. -/

@[expose] public section

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S T : Scheme.{0}} {u : T ⟶ S} {A D B C : AGp S} {A' D' B' C' : AGp T}
  {a : Cart u A' A} {d : Cart u D' D} {b : Cart u B' B} {c : Cart u C' C}

/-- Evaluation at zero. -/
def origin (A : AGp S) : A.alg.X.Pic →+ S.Pic := A.zeroHom.hom.picMap

lemma zeroHom_eq (A : AGp S) : A.zeroHom.hom = (0 : Sec A (𝟙 S)).hom := by
  apply Scheme.Hom.ext_pt
  intro R _ x
  have e : (𝟙 S : S ⟶ S).pt x = x := by simp
  simpa only [map_zero, A.zeroHom_val] using (Sec.atPt_val (E := A) x e 0)

lemma origin_eq (A : AGp S) : A.origin = (0 : Sec A (𝟙 S)).hom.picMap := by
  unfold origin
  rw [zeroHom_eq]

lemma origin_picMap_π (A : AGp S) (L : S.Pic) : A.origin (A.alg.π.picMap L) = L := by
  rw [origin_eq, Scheme.Hom.picMap_picMap, Sec.over, Scheme.Hom.id_picMap]
  rfl

lemma origin_pull (f : B ⟶ A) (L : A.alg.X.Pic) :
    B.origin (f.alg.hom.picMap L) = A.origin L := by
  rw [origin_eq, origin_eq, Scheme.Hom.picMap_picMap, ← Sec.map_hom, map_zero]

lemma origin_base (a : Cart u A' A) (L : A.alg.X.Pic) :
    A'.origin (a.alg.hom.picMap L) = u.picMap (A.origin L) := by
  rw [origin_eq,origin_eq, Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_picMap,
    ← Sec.base_hom a, map_zero]

lemma Bi.origin_eq (P : A.Bi D) :
    (A.prod D).origin P = P.eval (0 : Sec A (𝟙 S)) 0 := by
  rw [AGp.origin_eq, eval, Sec.tup, map_zero, map_zero, add_zero]

lemma IsBi.origin {P : A.Bi D} (h : A.IsBi D P) : (A.prod D).origin P = 0 := by
  rw [Bi.origin_eq, h.zero_left]

lemma Bi.origin_pull (P : A.Bi D) (f : B ⟶ A) (g : C ⟶ D) :
    (B.prod C).origin (P.pull f g) = (A.prod D).origin P :=
  AGp.origin_pull ..

lemma Bi.origin_swap (P : A.Bi D) :
    (D.prod A).origin P.swap = (A.prod D).origin P :=
  AGp.origin_pull ..

lemma Bi.origin_base (P : A.Bi D) (a : Cart u A' A) (d : Cart u D' D) :
    (A'.prod D').origin (P.base a d) = u.picMap ((A.prod D).origin P) :=
  AGp.origin_base ..

lemma Bi.add_base (P Q : A.Bi D) (a : Cart u A' A) (d : Cart u D' D) :
    (P + Q).base a d = P.base a d + Q.base a d :=
  map_add _ _ _

lemma Bi.pull_base (P : A.Bi D)
    {f : B ⟶ A} {g : C ⟶ D} {f' : B' ⟶ A'} {g' : C' ⟶ D'}
    (hf : b.Comm a f' f) (hg : c.Comm d g' g) :
    (P.pull f g).base b c = (P.base a d).pull f' g' := by
  apply ext
  intros
  rw [eval_base _ _ _ rfl, eval_pull, eval_pull, eval_base _ _ _ rfl,
    Sec.cart_natural _ _ _ _ _ hf, Sec.cart_natural _ _ _ _ _ hg]

/-- Picard detection on a cartesian arrow. -/
def Cart.Detects (a : Cart u A' A) : Prop :=
  ∀ ⦃L M : A.alg.X.Pic⦄, a.alg.hom.picMap L = a.alg.hom.picMap M → A.origin L = A.origin M → L = M

lemma Cart.Detects.bi (h : (a.prod d).Detects) {P Q : A.Bi D}
    (b : P.base a d = Q.base a d) (z : (A.prod D).origin P = (A.prod D).origin Q) : P = Q :=
  h b z

private lemma add_left_of_detects (h : ((a.prod a).prod d).Detects)
    (P : A.Bi D) (z : (A.prod D).origin P = 0) (bi : A'.IsBi D' (P.base a d))
    {X : Scheme} {s : X ⟶ S} (x x' : Sec A s) (y : Sec D s) :
    P.eval (x+x') y = P.eval x y + P.eval x' y := by
  have e : P.pull (A.fst A + A.snd A) (𝟙 D) =
      P.pull (A.fst A) (𝟙 D) + P.pull (A.snd A) (𝟙 D) := by
    apply h.bi
    · rw [P.pull_base ((a.comm_fst a).add (a.comm_snd a)) d.comm_id,
        Bi.add_base, P.pull_base (a.comm_fst a) d.comm_id, P.pull_base (a.comm_snd a) d.comm_id]
      apply Bi.ext
      intros
      rw [Bi.eval_pull, Sec.map_addHom, bi.add_left, Bi.eval_add, Bi.eval_pull, Bi.eval_pull]
    · rw [map_add, Bi.origin_pull, Bi.origin_pull, Bi.origin_pull,z,add_zero]
  simpa only [Bi.eval_add,Bi.eval_pull, Sec.map_addHom, Sec.map_fst_tup, Sec.map_snd_tup, Sec.map_id]
    using congrArg (fun Q => Bi.eval Q (x.tup x') y) e

theorem IsBi.of_detects (h : ((a.prod a).prod d).Detects) (g : ((d.prod d).prod a).Detects)
    (P : A.Bi D) (z : (A.prod D).origin P = 0) (bi : A'.IsBi D' (P.base a d)) :
    A.IsBi D P where
  add_left := add_left_of_detects h P z bi
  add_right x y y' := by
    rw [← P.eval_swap, ← P.eval_swap y, ← P.eval_swap y']
    exact add_left_of_detects g P.swap (by rw [Bi.origin_swap,z])
      (by rw [← Bi.swap_base]; exact bi.swap) y y' x

end OAI.NumberTheory.Transcendence.AGp
