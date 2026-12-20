module

public import OAI.NumberTheory.BSD.C02.Studio.Compose
import OAI.NumberTheory.BSD.C02.RowCalc

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Studio

variable {I : Type 1} {K Z : Type} [Field K] {a : Atmos I K} {cat : Catalog Z}
variable {P : Panel a cat} {N : Paint P}
variable {R S T : Rack cat} {A B C D E : Row I}

open Mat (kron)

namespace View
variable (M : View P (R*S))

private def right (b : P.T S B) : View P R where
  F := {
    V A := M.F.V (A*B)
    map m := M.F.map (m.kron 1)
    one_map := by intros; rw [Mat.kron_one, M.F.one_map]
    mul_map := by intros; rw [← M.F.mul_map, Mat.kron_mul_kron, Mat.one_mul]
    add_map := by intros; rw [Mat.add_kron, M.F.add_map]
  }
  see u := M.see (P.ten u b)
  respects m _ _ h := M.respects (m.kron 1) (by rw [← P.ten_post_left]; exact P.ten_mono h le_rfl)

set_option backward.isDefEq.respectTransparency false in
private def left (x : Dot N R A) : View P S where
  F := {
    V B := M.F.V (A*B)
    map m := M.F.map (kron 1 m)
    one_map := by intros; rw [Mat.kron_one, M.F.one_map]
    mul_map := by intros; rw [← M.F.mul_map, Mat.kron_mul_kron, Mat.one_mul]
    add_map := by intros; rw [Mat.kron_add, M.F.add_map]
  }
  see b := x.eval (M.right b)
  respects := by
    intro B C m b c h
    refine x.carry (M.right b) (M.right c) (fun _ => M.F.map (kron 1 m)) ?_ ?_
    · intro D E f v
      change M.F.map _ (M.F.map _ v) = M.F.map _ (M.F.map _ v)
      rw [← M.F.mul_map, ← M.F.mul_map, Mat.kron_mul_kron,
        Mat.kron_mul_kron, Mat.one_mul, Mat.one_mul, Mat.mul_one, Mat.mul_one]
    · intro D u
      exact M.respects _ (by rw [← P.ten_post_right]; exact P.ten_mono le_rfl h)

private theorem pr_right (b : P.T S C) (Z : M.F.Sub ((A+B)*C)) :
    (M.right b).F.pr Z = M.F.pr (M.F.perm (Row.sumProd A B C) Z) := by
  change M.F.im (kron _ _) Z = M.F.im _ (M.F.im _ Z)
  rw [← M.F.im_mul]
  exact congrArg (M.F.im · Z) (by rowcalc)

private theorem res_right (b : P.T S C) (Z : M.F.Sub ((A+B)*C)) :
    (M.right b).F.res Z = M.F.res (M.F.perm (Row.sumProd A B C) Z) := by
  change M.F.pre (kron _ _) Z = M.F.pre _ (M.F.act _ Z)
  rw [M.F.act_eq_pre, ← M.F.pre_mul]
  exact congrArg (M.F.pre · Z) (by rowcalc)

private theorem pr_left (x : Dot N R A) (Z : M.F.Sub (A*(B+C))) :
    (M.left x).F.pr Z = M.F.pr (M.F.perm (Row.prodSum A B C) Z) := by
  change M.F.im (kron _ _) Z = M.F.im _ (M.F.im _ Z)
  rw [← M.F.im_mul]
  exact congrArg (M.F.im · Z) (by rowcalc)

private theorem res_left (x : Dot N R A) (Z : M.F.Sub (A*(B+C))) :
    (M.left x).F.res Z = M.F.res (M.F.perm (Row.prodSum A B C) Z) := by
  change M.F.pre (kron _ _) Z = M.F.pre _ (M.F.act _ Z)
  rw [M.F.act_eq_pre, ← M.F.pre_mul]
  exact congrArg (M.F.pre · Z) (by rowcalc)

set_option backward.isDefEq.respectTransparency false in
private theorem sum_left (x : Dot N R A) (Y : M.F.Sub (A*B)) (Z : M.F.Sub (A*C)) :
    M.F.perm (Row.prodSum A B C) ((M.left x).F.sum Y Z) = M.F.sum Y Z := by
  rw [(M.left x).F.sum_eq_sup, M.F.sum_eq_sup]
  change M.F.im _ (M.F.im (kron _ _) Y ⊔ M.F.im (kron _ _) Z) = _
  rw [M.F.im_sup, ← M.F.im_mul, ← M.F.im_mul]
  exact congrArg₂ (fun m n => M.F.im m Y ⊔ M.F.im n Z) (by rowcalc) (by rowcalc)

end View

namespace Dot
variable [CharZero K] [a.Air] [N.Valid]

public abbrev perm (e : Row.Iso A B) (x : Dot N R A) : Dot N R B :=
  act (.perm a e) x

private theorem eval_perm (e : Row.Iso A B) (x : Dot N R A) (M : View P R) :
    (perm e x).eval M = M.F.perm e (x.eval M) :=
  eval_act _ _ _

/-! ### Existence -/

set_option backward.isDefEq.respectTransparency false in
private theorem append (x : Dot N R A) {b : P.T S B} (hb : N.Gen b) :
    ∃ z : Dot N (R*S) (A*B), ∀ M, z.eval M = x.eval (M.right b) := by
  obtain ⟨E,D,h,k,u,hu,rfl⟩ := x.normal
  let ub := rep N (P.ten u b)
  let t := pr (k.mul_right B) (perm (Row.sumProd _ _ _) ub)
  refine ⟨res (h.mul_right B) (perm (Row.sumProd _ _ _) t), fun M => ?_⟩
  simp only [t, ub, eval_res, eval_pr, eval_perm, eval_rep hu,
    eval_rep (N.gen_ten hu hb), M.pr_right, M.res_right]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ten_spec (x : Dot N R A) (y : Dot N S B) :
    ∃ z : Dot N (R*S) (A*B), ∀ M, z.eval M = y.eval (M.left x) := by
  obtain ⟨E,D,h,k,b,hb,rfl⟩ := y.normal
  obtain ⟨xb,e⟩ := append x hb
  let t := pr (k.mul_left A) (perm (Row.prodSum _ _ _) xb)
  refine ⟨res (h.mul_left A) (perm (Row.prodSum _ _ _) t), fun M => ?_⟩
  simp only [t, eval_res, eval_pr, eval_perm, eval_rep hb, e, M.pr_left, M.res_left]
  rfl

public def ten (x : Dot N R A) (y : Dot N S B) : Dot N (R*S) (A*B) :=
  (ten_spec x y).choose

private theorem eval_ten (x : Dot N R A) (y : Dot N S B) (M : View P (R*S)) :
    (ten x y).eval M = y.eval (M.left x) :=
  (ten_spec x y).choose_spec M

private theorem eval_append (x : Dot N R A) {b : P.T S B} (hb : N.Gen b) (M : View P (R*S)) :
    (ten x (rep N b)).eval M = x.eval (M.right b) := by rw [eval_ten, eval_rep hb]; rfl

public section

/-! ### Compatibility in the second argument -/

theorem rep_ten {u : P.T R A} {b : P.T S B} (hu : N.Gen u) (hb : N.Gen b) :
    rep N (P.ten u b) = ten (rep N u) (rep N b) := by
  refine ext fun M => ?_
  rw [eval_rep (N.gen_ten hu hb), eval_append _ hb, eval_rep hu]
  rfl

theorem ten_inf (x : Dot N R A) (y z : Dot N S B) :
    ten x (y ⊓ z) = ten x y ⊓ ten x z :=
  ext fun M => by rw [eval_ten, eval_inf, eval_inf, eval_ten, eval_ten]; rfl

theorem ten_sup (x : Dot N R A) (y z : Dot N S B) :
    ten x (y ⊔ z) = ten x y ⊔ ten x z :=
  ext fun M => by rw [eval_ten, eval_sup, eval_sup, eval_ten, eval_ten]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem ten_sum (h : Row.Match a.U B C) (x : Dot N R A) (y : Dot N S B) (z : Dot N S C) :
    perm (Row.prodSum A B C) (ten x (sum h y z)) =
      sum (h.mul_left A) (ten x y) (ten x z) :=
  ext fun M => by rw [eval_perm, eval_ten, eval_sum, eval_sum, eval_ten, eval_ten, M.sum_left]

set_option backward.isDefEq.respectTransparency false in
theorem ten_pr (h : Row.Match a.U B C) (x : Dot N R A) (y : Dot N S (B+C)) :
    ten x (pr h y) = pr (h.mul_left A) (perm (Row.prodSum A B C) (ten x y)) :=
  ext fun M => by rw [eval_ten, eval_pr, eval_pr, eval_perm, eval_ten, M.pr_left]

set_option backward.isDefEq.respectTransparency false in
theorem ten_res (h : Row.Match a.U B C) (x : Dot N R A) (y : Dot N S (B+C)) :
    ten x (res h y) = res (h.mul_left A) (perm (Row.prodSum A B C) (ten x y)) :=
  ext fun M => by rw [eval_ten, eval_res, eval_res, eval_perm, eval_ten, M.res_left]

/-! ### Equivariance -/

omit [CharZero K] [a.Air] in
private theorem map_inj (F : RowModel a) (g : Change a A B) :
    Function.Injective (F.map g.hom) :=
  Function.LeftInverse.injective (g := F.map g.inv) (F.inv_hom_map g)

set_option backward.isDefEq.respectTransparency false in
theorem act_ten (g : Change a A C) (g' : Change a B D)
    (x : Dot N R A) (y : Dot N S B) :
    act (g.prod g') (ten x y) = ten (act g x) (act g' y) := by
  refine ext fun M => ?_
  have push : M.F.im (g.hom.kron 1) (y.eval (M.left x)) = y.eval (M.left (act g x)) := by
    refine y.carry_eq (M.left x) (M.left (act g x)) (fun _ => M.F.map (g.hom.kron 1)) ?_ ?_ ?_
    · intro E; exact map_inj M.F (g.prod (.refl a E))
    · intro E D f v
      change M.F.map _ (M.F.map (kron _ _) v) = M.F.map (kron _ _) (M.F.map _ v)
      rw [← M.F.mul_map, ← M.F.mul_map, Mat.kron_mul_kron, Mat.kron_mul_kron]
      simp
    · intro E b
      exact (eval_act g x (M.right b)).symm
  rw [eval_act, eval_ten, eval_ten, eval_act, ← push]
  change M.F.im (kron _ _) _ = M.F.im (kron _ _) _
  rw [← M.F.im_mul, Mat.kron_mul_kron, Mat.one_mul, Mat.mul_one]

omit [CharZero K] [a.Air] [N.Valid] in
/-- Compare evaluations without changing the underlying row functor. -/
theorem eval_congr (x : Dot N R A) (M : View P R)
    {see : ∀ {B}, P.T R B → M.F.Sub B} {respects}
    (h : ∀ {B} (u : P.T R B), M.see u = see u) :
    x.eval M = x.eval (⟨M.F, see, respects⟩ : View P R) := by
  have : @see = @M.see := by funext B u; exact (h u).symm
  subst see
  rfl

theorem via_ten {R' S' : Rack cat} (p : Rack.Iso R R') (q : Rack.Iso S S')
    (x : Dot N R A) (y : Dot N S B) :
    via (p.prod q) (ten x y) = ten (via p x) (via q y) := by
  refine ext fun M => ?_
  rw [eval_via, eval_ten, eval_ten, eval_via]
  apply eval_congr
  intro B b
  change x.eval ((M.back (p.prod q)).right b) = (via p x).eval (M.right (P.via q b))
  rw [eval_via]
  apply eval_congr
  intro A u
  exact congrArg M.see (P.via_prod_ten p q u b)

/-! ### Centrality of generators, and units -/

omit [CharZero K] [a.Air] in
private theorem carry_perm (M : View P R) (e : Row.Iso A B)
    (u : P.T R A) (b : P.T R B) (h : P.post (Mat.perm a e) u = b) :
    M.F.perm e (M.see u) = M.see b := by
  rw [← h, ← Change.perm_hom, ← Panel.act, M.see_act]

set_option backward.isDefEq.respectTransparency false in
theorem central {b : P.T S B} (hb : N.Gen b) (x : Dot N R A) :
    via (.swap R S) (perm (Row.prodComm A B) (ten x (rep N b))) =
      ten (rep N b) x := by
  refine ext fun M => ?_
  rw [eval_via, eval_perm, eval_append _ hb, eval_ten]
  refine x.carry_eq ((M.back (.swap R S)).right b) (M.left (rep N b))
    (fun D => M.F.map (Mat.perm a (Row.prodComm D B))) ?_ ?_ ?_
  · intro D; exact map_inj M.F (.perm a _)
  · intro C D m v
    change M.F.map _ (M.F.map (kron _ _) v) = M.F.map (kron _ _) (M.F.map _ v)
    rw [← M.F.mul_map, ← M.F.mul_map]
    exact congrArg (M.F.map · v) (by rowcalc)
  · intro D u
    change M.F.perm _ _ = (rep N b).eval (M.right u)
    rw [eval_rep hb]
    exact carry_perm M _ _ _ (P.ten_comm u b)

set_option backward.isDefEq.respectTransparency false in
theorem ten_unit (x : Dot N R A) :
    via (.rightUnit R) (perm (Row.prodUnit A) (ten x (rep N (P.o 1 1)))) = x := by
  refine ext fun M => ?_
  rw [eval_via, eval_perm, eval_append _ (N.gen_o ..)]
  refine x.carry_eq ((M.back (.rightUnit R)).right (P.o 1 1)) M
    (fun D => M.F.map (Mat.perm a (Row.prodUnit D))) ?_ ?_ ?_
  · intro D; exact map_inj M.F (.perm a _)
  · intro C D m v
    change M.F.map _ (M.F.map (kron _ _) v) = M.F.map _ (M.F.map _ v)
    rw [← M.F.mul_map, ← M.F.mul_map]
    exact congrArg (M.F.map · v) (by rowcalc)
  · intro D u
    exact carry_perm M _ _ _ (P.ten_o_one u)

/-! Some layout identities for the following argument and for assembly. -/

theorem via_refl (x : Dot N R A) : via (.refl R) x = x :=
  ext fun M => by rw [eval_via]; exact x.eval_congr _ (fun u => congrArg M.see (P.via_refl u))

theorem via_trans (p : Rack.Iso R S) (q : Rack.Iso S T) (x : Dot N R A) :
    via (p.trans q) x = via q (via p x) := by
  refine ext fun M => ?_
  rw [eval_via, eval_via, eval_via]
  exact x.eval_congr _ (fun u => congrArg M.see (P.via_trans p q u))

theorem via_act (p : Rack.Iso R S) (g : Change a A B) (x : Dot N R A) :
    via p (act g x) = act g (via p x) :=
  ext fun M => by rw [eval_via, eval_act, eval_act, eval_via]; rfl

private theorem act_trans (g : Change a A B) (g' : Change a B C) (x : Dot N R A) :
    act (g.trans g') x = act g' (act g x) :=
  ext fun M => by rw [eval_act, eval_act, eval_act, M.F.act_trans]

theorem unit_ten (x : Dot N R A) :
    via (.leftUnit R) (perm (Row.unitProd A) (ten (rep N (P.o 1 1)) x)) = x := by
  rw [← central (N.gen_o ..)]
  unfold perm
  rw [← via_act, ← via_trans, ← act_trans,
    show (Rack.Iso.swap R 1).trans (.leftUnit R) = .rightUnit R by
      ext i; cases i with
      | inl => rfl
      | inr => contradiction,
    show (Change.perm a (Row.prodComm A 1)).trans _ = .perm a (Row.prodUnit A) by rowcalc]
  exact x.ten_unit

/-! ### Associativity

Unfold evaluations from the right. We need transport by the associator
to identify two evaluations of the third argument z. For this we check
naturality on matrices in the third slot and equality on model-assigned
subgroups; the latter comes down to identifying two evaluations of y.
Likewise this descends to x. Finally we just need associativity for
the underlying panel tensors, with no presentations left.
-/

set_option backward.isDefEq.respectTransparency false in
theorem ten_assoc (x : Dot N R A) (y : Dot N S B) (z : Dot N T C) :
    via (.assoc R S T) (perm (Row.prodAssoc A B C) (ten (ten x y) z)) =
      ten x (ten y z) := by
  refine ext fun M => ?_
  rw [eval_via, eval_perm, eval_ten, eval_ten, eval_ten]
  let L := M.back (.assoc R S T)
  let l := fun A B C => M.F.map (Mat.perm a (Row.prodAssoc A B C))
  have inj (A B C) : Function.Injective (l A B C) := map_inj M.F (.perm a _)
  refine z.carry_eq (L.left (ten x y)) ((M.left x).left y) (l A B) (inj A B) ?_ ?_
  · intro C D m u
    change M.F.map _ (M.F.map (kron _ _) u) = M.F.map (kron _ _) (M.F.map _ u)
    rw [← M.F.mul_map, ← M.F.mul_map]
    exact congrArg (M.F.map · u) (by rowcalc)
  intro C c
  change ((ten x y).eval (L.right c)).map (l A B C) = y.eval ((M.left x).right c)
  rw [eval_ten]
  refine y.carry_eq ((L.right c).left x) ((M.left x).right c) (l A · C) (inj A · C) ?_ ?_
  · intro B D m u
    change M.F.map _ (M.F.map (kron _ _) u) = M.F.map (kron _ _) (M.F.map _ u)
    rw [← M.F.mul_map, ← M.F.mul_map]
    exact congrArg (M.F.map · u) (by rowcalc)
  intro B b
  refine x.carry_eq ((L.right c).right b) (M.right (P.ten b c)) (l · B C) (inj · B C) ?_ ?_
  · intro A D m u
    change M.F.map _ (M.F.map (kron _ _) u) = M.F.map (kron _ _) (M.F.map _ u)
    rw [← M.F.mul_map, ← M.F.mul_map]
    exact congrArg (M.F.map · u) (by rowcalc)
  intro A u
  exact carry_perm M _ _ _ (P.ten_assoc u b c)

end
end Dot

end OAI.NumberTheory.BSD.C02.Studio
