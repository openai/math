module

public import OAI.NumberTheory.Langlands.TFun.Joiner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Sums and cylinder operations, arithmetic degrees
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {C : Ac}

theorem d_gen_iso {A B : R.B} (e : IsoA A B) (p : Bundle.Cut A) :
    Bundle.d B ((R.gen.map e.hom).push p) = Bundle.d A p :=
  Bundle.d_map_iso A B (R.obj.iso e) p

theorem d_gen_prod (F : AF C R.B) {A B : C}
    (p : Bundle.Cut (F A)) (q : Bundle.Cut (F B)) :
    Bundle.d (F (bip A B)) ((R.gen.map (F.map bip.inl)).push p ⊔
        (R.gen.map (F.map bip.inr)).push q) = Bundle.d (F A) p + Bundle.d (F B) q := by
  have hi {A B : C} (f : Mor A B) :
      Bundle.Integral (F A) (F B) (R.gen.map (F.map f)) := ⟨_, rfl⟩
  rw [(hi _).d_retract_sup (hi bip.fst), (hi _).d_retract (hi bip.snd)]
  · rw [← AF.map_seq, ← AF.map_seq, bip.inr_snd, AF.map_aid, AF.map_aid]
    rfl
  · rw [← AF.map_seq, ← AF.map_seq, bip.inl_fst, AF.map_aid, AF.map_aid]
    rfl
  · rw [Mor.push_le_iff, ← Mor.ker_seq, ← AF.map_seq, ← AF.map_seq, bip.inr_fst,
      AF.map_zero, AF.map_zero, Mor.ker_zero]
    exact le_top

theorem gen_map_wl (A : R.B) {B B' : R.B} (f : Mor B B') :
    R.gen.map (A ◁ₐ f) = R.gen A ◁ₐ R.gen.map f :=
  (Bundle.map_tensor A B A B' (R.obj.map (aid A)) (R.obj.map f)).trans (by
    change R.gen.map (aid A) ⊗ₐ R.gen.map f = _
    rw [AF.map_aid])

theorem gen_map_wr {A A' : R.B} (f : Mor A A') (B : R.B) :
    R.gen.map (f ▷ₐ B) = R.gen.map f ▷ₐ R.gen B :=
  (Bundle.map_tensor A B A' B (R.obj.map f) (R.obj.map (aid B))).trans (by
    change R.gen.map f ⊗ₐ R.gen.map (aid B) = _
    rw [AF.map_aid])

theorem gen_joiner [Tensor C] (F : TFun C R.B) (H : R.B) (A B : C) :
    R.gen.map (F.joiner H A B).hom =
      ((F.seq R.genT).joiner (R.gen H) A B).hom := by
  rw [TFun.joiner_hom, AF.map_seq, gen_map_wl, TFun.joiner_hom]
  congr 1
  · exact Bundle.map_tAssoc_hom H (F A) (F B)
  · rw [show ((F.seq R.genT).mul A B).hom = R.gen.map (F.mul A B).hom from Mor.aid_seq _]

namespace Bundle
variable (A B : R.Bundle)

theorem d_right_sub {p : A.Cut} (hp : A.Rational p) :
    (A.tensor B).d ((tRight B.gen).sub p) =
      A.d p * ↑B.rank + B.d ⊤ * ↑(Ranked.rk p) := by
  rw [← Sb.tensor_top, d_tensor hp B.rational_top,
    show R.rank (⊤ : B.Cut).obj = B.rank from Sb.rk_top B.gen]
  rfl

theorem d_left_sub {p : B.Cut} (hp : B.Rational p) :
    (A.tensor B).d ((tLeft A.gen).sub p) =
      A.d ⊤ * ↑(Ranked.rk p) + B.d p * ↑A.rank := by
  rw [← Sb.top_tensor, d_tensor A.rational_top hp,
    show R.rank (⊤ : A.Cut).obj = A.rank from Sb.rk_top A.gen]
  rfl

variable {A} in
theorem Neutral.d_top_zero (ha : A.Neutral) : A.d ⊤ = 0 := by
  rw [d_top, ha.deg, EReal.coe_zero]

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
