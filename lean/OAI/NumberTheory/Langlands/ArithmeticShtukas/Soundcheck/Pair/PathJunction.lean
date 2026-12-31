module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Has
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Junction
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clipper
import OAI.NumberTheory.Langlands.BL.BLInterval

/-! Closure of successful paths under the PP junction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
  {X Y : N} {s : Soundcheck p S F}

namespace Soundcheck

open Filter Topology

structure Pair (s : Soundcheck p S F) (X Y : N) where
  vS : s.Valid
  f : Mor X Y
  x : S.pred X
  y : S.pred Y
  a : K p → Sb (gen C (F X))
  b : K p → Sb (gen C (F Y))
  left : s.Plays x a
  right : s.Plays y b

namespace Pair

variable (P : Pair s X Y)

def j (z : K p) : Junction (F X) (F Y) :=
  ⟨F.map P.f,P.a z,P.b z⟩

variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {d : ℝ}

lemma join (hd : 0 ≤ d) :
    s.Mimes d (.sup (.map P.f (.cut P.x)) (.cut P.y)) (fun z => (P.j z).join (d*v z)) :=
  ((P.left.mimes hd).map P.vS hd P.f).sup (P.right.mimes hd) P.vS hd

lemma meet (hd : 0 ≤ d) :
    s.Mimes d (.inf (.cut P.x) (.pre P.f (.cut P.y))) (fun z => (P.j z).meet (d*v z)) :=
  (P.left.mimes hd).inf ((P.right.mimes hd).pre P.vS hd P.f) P.vS hd

lemma rate {z w} (hz : Good z) (hw : Good w) (hd : 0 ≤ d) :
    (P.j z).rate (d*v z) = (P.j w).rate (d*v w) := by
  obtain ⟨c,h⟩ := (P.join hd).slope P.vS hd
  obtain ⟨b,k⟩ := (P.right.mimes hd).slope P.vS hd
  have e z (hz : Good z) : (P.j z).rate (d*v z) = (c-b)/d := by
    rw [Junction.rate,gap_eq]
    change (rk ((P.j z).join (d*v z)) - rk (genRed (d*v z) (P.b z))) / _ = _
    rw [h _ hz,k _ hz, ← sub_mul,mul_div_mul_right _ _ hz.vpos.ne']
  exact (e z hz).trans (e w hw).symm

lemma cost {z w} (hz : Good z) (hw : Good w) : (P.j z).cost = (P.j w).cost := by
  have h z (hz : Good z) :
      Tendsto (fun d => (P.j z).rate (d*v z)) atTop (𝓝 (P.j z).cost) :=
    (P.j z).lim.comp (tendsto_id.atTop_mul_const hz.vpos)
  refine tendsto_nhds_unique ((h z hz).congr' ?_) (h w hw)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd using P.rate hz hw hd

lemma ratio :
    ∃ r : ℝ → ℝ, (∀ z, Good z → ∀ d : ℝ, 0 ≤ d → (P.j z).loss (d*v z) = r d) ∧
      Antitone r ∧ Tendsto r atTop (𝓝 0) := by
  obtain ⟨i,-⟩ := P.vS.peak 0
  let w := s.z i
  have hw : Good w := P.vS.good i
  refine ⟨fun d => (P.j w).loss (d*v w),fun z hz d hd => ?_,
    fun _ _ h => (P.j w).loss_anti (mul_le_mul_of_nonneg_right h hw.vpos.le),
    (P.j w).loss_zero.comp (tendsto_id.atTop_mul_const hw.vpos)⟩
  dsimp only [Junction.loss]
  rw [P.cost hz hw,P.rate hz hw hd]

theorem plus : s.Plays (S.map P.f P.x ⊔ P.y) (fun z => (P.j z).plus) := by
  constructor
  · intro i
    simp only [Junction.plus,j,P.left.sample,P.right.sample,Still.genCut,
      RawPP.Hom.app_sup,RawPP.Hom.app_map]
    rfl
  obtain ⟨r,e,k,l⟩ := P.ratio
  refine mood_clip P.vS.toValid .pos (fun d z => BL.ofSb ((P.j z).join (d*v z)))
    (fun d hd => (P.join hd.le).mood) (fun d hd => (P.join hd.le).bl_slope P.vS hd.le)
    ?_ r ?_ (k.antitoneOn _) l
  · intro a b ha hb z hz
    have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := a) hb) hz.vpos.le
    rw [tip,head_ofSb (mul_nonneg ha.le hz.vpos.le) h, Junction.join_down]
  · intro d hd z hz
    rw [lamp,BL.rdist_ofSb (mul_pos hd hz.vpos).le,Junction.error_plus _ (mul_pos hd hz.vpos),
      e z hz d hd.le, mul_assoc]

theorem minus : s.Plays (P.x ⊓ S.pre P.f P.y) (fun z => (P.j z).minus) := by
  constructor
  · intro i
    simp only [Junction.minus,j,P.left.sample,P.right.sample,Still.genCut,
      RawPP.Hom.app_inf,RawPP.Hom.app_pre]
    rfl
  obtain ⟨r,e,k,l⟩ := P.ratio
  refine mood_clip P.vS.toValid .neg (fun d z => BL.ofSb ((P.j z).meet (d*v z)))
    (fun d hd => (P.meet hd.le).mood) (fun d hd => (P.meet hd.le).bl_slope P.vS hd.le)
    ?_ r ?_ (k.antitoneOn _) l
  · intro a b ha hb z hz
    have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := a) hb) hz.vpos.le
    rw [tip,show b*v z = (a+b)*v z - a*v z by ring,rear_ofSb h,Junction.meet_up]
  · intro d hd z hz
    rw [lamp,BL.rdist_ofSb (mul_pos hd hz.vpos).le,Junction.error_minus _ (mul_pos hd hz.vpos),
      e z hz d hd.le, mul_assoc]

end Pair
end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
