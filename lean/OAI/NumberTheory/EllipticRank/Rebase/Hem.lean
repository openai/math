module
public import OAI.NumberTheory.EllipticRank.QBar.Reduction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {P : NSA.Obj.{0}} {labels : HFinset P} {D : G.R} {κ : Sig G}
variable (q : QBar G P labels D κ) {w : κ.Wire} {p} (hp : p ∈ labels)
include hp

theorem red_join (A B : q.C.Zone w)
    (i : q.red p (A ⊓ B) = q.red p A ⊓ q.red p B) :
    q.red p (A ⊔ B) = q.red p A ⊔ q.red p B := by
  symm
  apply Zone.eq_of_le_of_dim_ge (sup_le (q.red_mono _ le_sup_left) (q.red_mono _ le_sup_right))
  have d := Zone.dim_inf_add_sup (q.red p A) (q.red p B)
  rw [← i,q.dim_red_pos hp,q.dim_red_pos hp,q.dim_red_pos hp,
    ← mul_add,← Zone.dim_inf_add_sup,mul_add] at d
  rw [q.dim_red_pos hp,add_left_cancel d]

theorem red_hem {L U E T : q.C.Zone w} {l u e t : q.H.Zone w}
    (cold : L = U ⊓ E) (hot : l = u ⊓ e) (den : q.red p E = e)
    (lo : q.red p (L ⊓ T) = l ⊓ t) (hi : q.red p (U ⊓ T) = u ⊓ t) :
    q.red p ((U ⊓ T) ⊔ E) = (u ⊓ t) ⊔ e := by
  rw [red_join q hp,hi,den]
  rw [hi,den,inf_right_comm U,← cold,lo,hot,inf_right_comm]

end OAI.NumberTheory.RankCircuits.Square
