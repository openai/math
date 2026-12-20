module
public import OAI.NumberTheory.EllipticRank.XTR.Bad
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Through

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

variable {T : Scale}

theorem tiny_weaker {x y : G.R} (hy : T.Tiny y.val) (n : 0 ≤ x) (e : x ≤ y) :
    T.Tiny x.val := by rtrop

theorem tiny_div_weaker {x y z : G.R} (hy : T.Tiny (y/z).val)
    (n : 0 ≤ x) (e : x ≤ y) (p : 0 ≤ z) :
    T.Tiny (x/z).val :=
  tiny_weaker hy (div_nonneg n p) (div_le_div_of_nonneg_right e p)

theorem tiny_fork {x y z : G.R} (n : 0 ≤ x) (m : 0 ≤ y) (l : 0 ≤ z) :
    T.Tiny ((x+y)/z).val ↔ T.Tiny (x/z).val ∧ T.Tiny (y/z).val := by
  constructor
  · exact fun t => ⟨tiny_div_weaker t n (le_add_of_nonneg_right m) l,
      tiny_div_weaker t m (le_add_of_nonneg_left n) l⟩
  · rintro ⟨a,b⟩; rw [add_div,Scale.R.val_add]; exact a.add b

variable (T) (a a' b b' c : O.Sub)

theorem apart_nn : 0 ≤ apart a a' :=
  add_nonneg (Sub.dim_nonneg _) (sub_nonneg.mpr (Sub.dim_le _))

theorem tiny_apart :
    T.Tiny (apart a a'/O.dim).val ↔
      T.Tiny ((a ⊓ a').dim / O.dim).val ∧
      T.Tiny ((O.dim - (a ⊔ a').dim)/O.dim).val :=
  tiny_fork (Sub.dim_nonneg _) (sub_nonneg.mpr (Sub.dim_le _)) O.dim_nonneg

theorem tiny_bad :
    T.Tiny (bad a a' b b' c / O.dim).val ↔
      (T.Tiny (apart a a' / O.dim).val ∧ T.Tiny (apart b b' / O.dim).val) ∧
      T.Tiny ((O.dim - ((a ⊓ b') ⊔ (a ⊓ b ⊓ c) ⊔ a').dim) / O.dim).val := by
  rw [bad,sup_assoc,sup_comm a',
    tiny_fork (add_nonneg (apart_nn ..) (apart_nn ..)) (sub_nonneg.mpr (Sub.dim_le _)) O.dim_nonneg,
    tiny_fork (apart_nn ..) (apart_nn ..) O.dim_nonneg]

theorem tiny_apart_pass {x y : V.Sector}
    (pos : 0 < O.dim) (tx : v.Tight x) (ty : v.Tight y) :
    T.Tiny (apart (v.pass x) (v.pass y) / O.dim).val ↔
      T.Tiny (v.mass (x ⊓ y)).val ∧ T.Tiny (1 - v.mass (x ⊔ y)).val := by
  rw [tiny_apart, mass,mass,v.pass_inf tx ty,v.pass_sup tx ty,sub_div,div_self pos.ne']

end OAI.NumberTheory.RankCircuits.XTR.Vertical
