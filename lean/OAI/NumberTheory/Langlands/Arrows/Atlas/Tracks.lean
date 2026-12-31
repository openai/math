module

public import OAI.NumberTheory.Langlands.Arrows.Atlas.AtlasHom
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Composition and identity for atlas tracks
-/

public section

namespace OAI.NumberTheory.Langlands.Arrows.Atlas

variable {I : Type} {n : I → ℝ} {C D E : Ac.{0}}
variable {A : Atlas n C} {B : Atlas n D} {Z : Atlas n E}
variable {r s : ℝ}

theorem Hom.valid_id : (id A).Valid where
  sun _ {_} _ := rfl
  mul_d_le {_ x} _ := by rw [EReal.coe_one, one_mul]; exact le_rfl

theorem Hom.Valid.seq {F : AF C D} {G : AF D E} {h : A.Hom B F r} {k : B.Hom Z G s}
    (p : h.Valid) (q : k.Valid) : (h.seq k).Valid where
  sun v {X} x := by
    change k.loc v (h.loc v (A.sun v x)) = _
    rw [p.sun, q.sun]
    rfl
  mul_d_le hx := by
    conv_lhs => rw [mul_comm r, EReal.coe_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (p.mul_d_le hx)
      (EReal.coe_nonneg.mpr k.gen.nonneg)).trans <| q.mul_d_le (h.gen.isLamp hx)

variable [AtlasTheorem]

theorem tracks_id (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows) :
    Tracks (AR.Hom.id (A.present g w)) (Hom.id A) where
  gen := AF.scales_id _
  loc v := AF.scales_id _
  read_genSub u := by rw [AR.Hom.genSub_id]; rfl
  read_winSub v {_ _ _} u := by rw [AR.Hom.winSub_id]; rfl

variable {g : A.gen.Indicators} {w : ∀ v, (A.loc v).Windows}
  {g' : B.gen.Indicators} {w' : ∀ v, (B.loc v).Windows}
  {g'' : Z.gen.Indicators} {w'' : ∀ v, (Z.loc v).Windows}
  {F : AR.Hom (A.present g w) (B.present g' w')}
  {G : AR.Hom (B.present g' w') (Z.present g'' w'')}
  {h : A.Hom B F.row r} {k : B.Hom Z G.row s}

theorem Tracks.seq (p : Tracks F h) (q : Tracks G k) :
    Tracks (F.seq G) (h.seq k) where
  gen := p.gen.seq q.gen
  loc v := (p.loc v).seq (q.loc v)
  read_genSub {X} u := by
    have e : (F.seq G).genSub u = G.genSub (F.genSub u) :=
      p.gen.exact.rebase_seq (F.genIso X) G.gen (G.genIso _) u
    rw [e, q.read_genSub, p.read_genSub]
    rfl
  read_winSub v {X a b} u := by
    have e : (F.seq G).winSub v u = G.winSub v (F.winSub v u) :=
      (p.loc v).exact.rebase_seq (F.winIso v X a b) (G.loc v) (G.winIso v _ a b) u
    rw [e, q.read_winSub, p.read_winSub]
    rfl

end OAI.NumberTheory.Langlands.Arrows.Atlas
