module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymBridgeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Page.TintExchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CardSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Vol

/-!
# The twist bridge
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

namespace Assay

namespace Page

lemma chain {x y z : s.Page p A} (h : S.Witness x (aid _) y) (j : S.Witness y (aid _) z) :
    S.Witness x (aid _) z := by simpa using h.seq j

variable (x y : s.Page p A)

lemma bound_mix [CharZero F] :
    ∃ d, ∀ a b, a + d = b → S.Witness (x.shift a) (aid _) (y.shift b) := by
  obtain ⟨u,h,_⟩ := S.bounds x
  obtain ⟨v,_,j⟩ := S.bounds y
  refine ⟨u+v,fun a b hab => chain (h.shift a) (chain ?_ (j.shift b))⟩
  refine chain (Match.shift_add (base s p A) u a).witness ?_
  rw [show u+a = -v+b by linarith]
  exact ((Match.shift_add (base s p A) (-v) b).iso (e := .refl _)).2

@[instance_reducible]
def path (q : ℝ) : s.Page p A := (y.shift 0).cat (x.shift (-q))

def flag (q) : Color (path x y q) where
  ink _ := Sum.elim (fun _ => 0) (fun _ => 1)
  bit := by rintro _ (_ | _); exact .inl rfl; exact .inr rfl
lemma balance (q r : ℝ) (k K) :
    ∃ c : ((path x y q).sq k).Col K ≃ ((path x y r).sq k).Col K,
      (∀ i j, ((path x y q).sq k).mat K i j = ((path x y r).sq k).mat K i (c j)) ∧
      (∀ j, ((path x y r).sq k).score K (c j) =
        ((path x y q).sq k).score K j + (q-r) * (flag x y q).tot k K j) := by
  induction k with
  | zero =>
    refine ⟨.refl _,fun _ _ => rfl,?_⟩
    rintro (j|j)
    · exact (show y.score K j + 0 = y.score K j + 0 + (q-r)*0 by simp)
    · change x.score K j + -r = x.score K j + -q + (q-r)*1
      ring
  | succ k ih =>
    obtain ⟨c,m,h⟩ := ih
    let z (q) := (path x y q).sq k
    refine ⟨(Equiv.refl _).prodCongr (c.prodCongr c), ?_, ?_⟩
    · rintro i ⟨a,j,l⟩
      change ((z q).mul (z q)).mat K _ _ = ((z r).mul (z r)).mat K _ (a,c j,c l)
      obtain ⟨⟨b,i,f⟩,rfl⟩ := (glue p (A.sq k) (A.sq k) K (.refl _)).surjective i
      rw [mat_mul_apply,mat_mul_apply,m,m]
    · rintro ⟨a,j,l⟩
      change (z r).score K (c j) + (z r).score K (c l) =
        (z q).score K j + (z q).score K l +
          (q-r) * ((flag x y q).tot k K j + (flag x y q).tot k K l)
      rw [h,h,mul_add]
      exact add_add_add_comm ..

lemma transport (q r b : ℝ) (f) (h : ∀ t, f t ≤ (q-r)*t + b) (k) :
    S.Witness ((flag x y q).tint k f) (aid _) (((path x y r).sq k).shift b) := by
  apply Sheet.Witness.of_cols .rfl
  intro K
  obtain ⟨c,m,j⟩ := balance x y q r k K
  refine ⟨move F c, ?_, ?_⟩
  · rw [s.band_aid,eye_mul]
    ext i l
    rw [mul_move]
    exact m i l
  · intro i l
    by_cases a : i = c l
    · subst i
      simp [move_apply]
      change ((path x y q).sq k).score K l + f _ ≤ ((path x y r).sq k).score K (c l) + b
      rw [j,add_assoc]
      exact add_le_add le_rfl (h _)
    · simp [move_apply,a]

lemma bridge [CharZero F] (P : S.Palette p) (pg : ∀ K, (P.ink K).HasPG)
      (H : S.Sym s p) (ta : H.Against P.vol) :
    HasBridge H.volume := by
  intro A x y
  obtain ⟨u,h⟩ := bound_mix (S := S) y x
  obtain ⟨v,j⟩ := bound_mix (S := S) x y
  refine ⟨path x y,-u,v, ⟨- -u, (h 0 (- -u) (by ring)).from_cat .aid,
    Sheet.Witness.cat_right⟩, ⟨0,Sheet.Witness.from_cat .aid (j (-v) 0 (by ring)),
    Sheet.Witness.cat_left⟩, fun q k => ?_⟩
  obtain ⟨t,ht,g⟩ := tint_pg H (flag x y q) P ta pg k
  refine ⟨t,ht,fun a d hd => ?_⟩
  let f : PGTest := ⟨a,2^k*t,d,hd⟩
  refine ⟨(flag x y q).tint k f.fn, ?_, fun r b e => ?_⟩
  · rw [H.volume_v_refl,H.volume_v_refl,H.offset_sq]
    specialize g f
    simp only [PGTest.bound,f,Nat.cast_pow,Nat.cast_ofNat,sub_self,abs_zero,add_zero] at g
    have m : 2^k*t ≤ 2^k := mul_le_of_le_one_right (by positivity) ht.2
    refine (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt m) hd)).trans (g.trans ?_)
    rw [mul_sub]
    linarith
  · rw [charts_sq]
    exact transport x y q r b f.fn e k

end Page
end Assay

public theorem symBridgeAPI : SymBridgeAPI where
  bridge := Assay.Page.bridge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
