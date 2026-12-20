module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Capacity
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Tiny

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

namespace Plateau
variable {v} {tokens : V.Sector → Prop} (p : Plateau v tokens)

variable {T : Scale} (lo : QS 100 ≤ T) (hi : T ≤ QS 509999900)
  (south : tokens v.south)
include lo hi south

theorem apart_rule {a b} (x : p.Label 2 a) (y : p.Label 2 b)
    (tap : T.Tiny (apart (v.pass a) (v.pass b) / O.dim).val) :
    T.Tiny (apart (p.image a) (p.image b) / p.space.dim).val := by
  obtain ⟨m,c⟩ := (v.tiny_apart_pass T (dim_pos p.live) x.tight y.tight).mp tap
  have e := (v.tight_sup x.tight y.tight).1
  have d := p.direct_rule lo hi x y (p.label 2 south)
    (by rwa [sup_eq_left.mpr e]) m
    (by rw [inf_eq_right.mpr e,mass_south,Scale.R.val_zero]; trop)
  rw [tiny_apart]
  rw [p.image_south,sup_bot_eq] at d
  exact d.symm

theorem bad_rule {a a' b b' c} (x : tokens a) (x' : tokens a') (y : tokens b)
    (y' : tokens b') (z : tokens c)
    (t : T.Tiny (bad (v.pass a) (v.pass a') (v.pass b) (v.pass b') (v.pass c) / O.dim).val) :
    T.Tiny (bad (p.image a) (p.image a') (p.image b)
      (p.image b') (p.image c) / p.space.dim).val := by
  rw [tiny_bad] at t ⊢
  obtain ⟨⟨a₁,b₁⟩,r⟩ := t
  have ta := p.label 2 x; have ta' := p.label 2 x'
  have tb := p.label 2 y; have tb' := p.label 2 y'
  refine ⟨⟨p.apart_rule lo hi south ta ta' a₁,p.apart_rule lo hi south tb tb' b₁⟩,?_⟩
  have pos := dim_pos p.live
  have m := ((v.tiny_apart_pass T pos ta.tight ta'.tight).mp a₁).1
  have n := ((v.tiny_apart_pass T pos tb.tight tb'.tight).mp b₁).1
  have h := (p.label 1 x).inf (p.label 1 y')
  have xy := (p.label 0 x).inf (p.label 0 y)
  have tc := p.label 1 z
  have k := xy.inf tc
  have u := v.tight_sup h.tight k.tight
  rw [sub_div,div_self pos.ne',
    ← v.pass_inf ta.tight tb'.tight, ← v.pass_inf ta.tight tb.tight,
    ← v.pass_inf xy.tight tc.tight, ← v.pass_sup h.tight k.tight,
    ← v.pass_sup u ta'.tight] at r
  have i : (a ⊓ b') ⊓ (a ⊓ b ⊓ c) ≤ b ⊓ b' :=
    le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)
  have j : ((a ⊓ b') ⊔ (a ⊓ b ⊓ c)) ⊓ a' ≤ a ⊓ a' :=
    inf_le_inf (sup_le inf_le_left (inf_le_left.trans inf_le_left)) le_rfl
  have w := (p.direct_rule lo hi h k ta' r
    (tiny_weaker n (mass_nn ..) (v.mass_mono (v.tight_inf h.tight k.tight)
      (v.tight_inf tb.tight tb'.tight) i))
    (tiny_weaker m (mass_nn ..) (v.mass_mono (v.tight_inf u ta'.tight)
      (v.tight_inf ta.tight ta'.tight) j))).1
  exact tiny_div_weaker w (sub_nonneg.mpr (Sub.dim_le _))
    (sub_le_sub_left (Sub.dim_mono (sup_le_sup (sup_le_sup
      (le_inf (p.image_mono inf_le_left) (p.image_mono inf_le_right))
      (le_inf (le_inf (p.image_mono (inf_le_left.trans inf_le_left))
        (p.image_mono (inf_le_left.trans inf_le_right))) (p.image_mono inf_le_right))) le_rfl)) _)
    p.space.dim_nonneg

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
