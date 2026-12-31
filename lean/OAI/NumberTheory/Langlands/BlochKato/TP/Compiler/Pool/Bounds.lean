module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Guard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool.Fine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Anchor

import Mathlib.Tactic.Linarith

/-!
# Translating bounds
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
open Stock Spec

variable {ι R A T : Type} [CommRing R] [Ring A] {g : Speed}

/-- Small support in the actual representation. -/
def Short {N : ℕ} (S : Site ι R A N) (r : ℕ) (x : R) : Prop :=
  ∀ z ∈ (S.showMap x).coeff.support, ∀ i, |z i| ≤ r

def Tiny (g : Speed) (S : Site ι R A g.N) (x : R) : Prop :=
  Short S g.tick x

variable {S : Site ι R A g.N} {x : R} {C : ℕ} {D δ : ℝ}

lemma tiny {d : ℝ} (hd : d+1 ≤ g.tick)
    (h : S.shift x (pad (d/g.N))) : Tiny g S x := by
  intro z hz i
  have b := S.support _ _ h z hz
  rw [← pad_add, ← add_div, post_le_pad g.N_pos, div_mul_cancel₀ _ g.N_pos'.ne'] at b
  exact_mod_cast (b i).trans hd

lemma tiny_piece (guard : Guard g C D δ) (h : S.shift x (pad (D/g.N))) :
    Tiny g S x :=
  tiny (by linarith only [guard.tol,guard.telescope]) h

lemma tiny_paid (guard : Guard g C D δ) (h : Small g S.toReactor x) :
    Tiny g S x :=
  tiny guard.paid h

lemma short_funded (guard : Guard g C D δ) {b : Box ι} (hb : b ≤ pad (C/4))
    (h : Funded g S.toReactor x b) :
    Short S (C*g.N) x := by
  intro z hz i
  have p : post g.N z ≤ pad C := by
    refine (S.support _ _ h.shift z hz).trans ((add_le_add (add_le_add hb le_rfl) le_rfl).trans ?_)
    rw [← pad_add,← pad_add]
    exact pad_mono (by linarith only [guard.big,guard.extra,
      show (1:ℝ)/g.N ≤ 1 from (div_le_one g.N_pos').mpr g.N_one])
  exact_mod_cast (post_le_pad g.N_pos).mp p i

private lemma scale_fee {k N : ℕ} (hk : 0 < k) {z : ι → ℤ} {b : Box ι}
    (h : post N z ≤ k • (b + pad δ)) (i : ι) :
    (z i : ℝ)/(k*N) ≤ (b i).1 + δ ∧ -(z i : ℝ)/(k*N) ≤ (b i).2 + δ := by
  rw [mul_comm (k:ℝ),← div_div, ← div_div]
  simp only [div_le_iff₀' (show 0 < (k:ℝ) from Nat.cast_pos.mpr hk)]
  simpa [post,point,pad,nsmul_eq_mul,neg_div] using And.intro (h i).1 (h i).2

variable {p : Pool R} {u : T → R} {F : T → p.Code ι} {t : T} {B : T → Box ι}

/-- A fine payment including the allowed stencil padding. -/
lemma formula {k d m : ℕ} (guard : Guard g C D δ) (hk : 0 < k) (hb : B t ≤ pad (C/4))
    (h : p.Fine g.N (F t) (k • (B t + pad (D/g.N))) (k*d) m)
    (hr : p.Reads S (F t) (u t ^ k)) :
    (p.script S u F).FormulaValid B C d g.N δ t k where
  small z hz := by
    obtain ⟨hp,hl,_⟩ := h z hz
    refine ⟨fun i => ?_,by exact_mod_cast hl⟩
    have b : post g.N z.1 ≤ pad ((k:ℝ)*C) := by
      have b' : B t + pad (D/g.N) ≤ pad C :=
        (add_le_add hb le_rfl).trans (by
          rw [← pad_add]
          exact pad_mono (by linarith only [guard.narrow,guard.big]))
      refine hp.trans ((nsmul_le_nsmul_right b' k).trans ?_)
      exact le_of_eq (by ext <;> simp [pad,nsmul_eq_mul])
    exact_mod_cast (post_le_pad g.N_pos).mp b i
  shift z hz := scale_fee hk <| (h z hz).1.trans <|
    nsmul_le_nsmul_right (add_le_add le_rfl (pad_mono guard.close)) _
  eval e he := (hr e he).trans (map_pow ..)

lemma formula_zero {N : ℕ} {S : Site ι R A N} (h : F t = 0) (hx : u t = 0) :
    (p.script S u F).FormulaValid B C C N δ t 1 where
  small := by simp [script,h]
  shift := by simp [script,h]
  eval := by simp [script,h,hx]

lemma driver_only {N : ℕ} {S : Site ι R A N} {b : Box ι} {d : ℝ}
    (h : p.Fine N (F t) b d 0) :
    (p.script S u F).DriverOnly t := h.drivers

lemma certify (guard : Guard g C D δ) {f : p.Code ι} {z : ι → ℤ}
    (hz : ∀ i, |z i| ≤ (C*g.N : ℕ))
    (h : p.Fine g.N f (pad (1/g.N)) 2 1)
    (hr : p.Reads S f 0) :
    p.zp z * f ∈ (p.script S u F).certifiable C g.N := by
  apply AddSubgroup.subset_closure
  refine ⟨f,z,⟨fun y hy => ?_,fun e he => (hr e he).trans (map_zero _)⟩,hz,rfl⟩
  obtain ⟨hp,hd,hm⟩ := h y hy
  rw [post_le_pad g.N_pos, div_mul_cancel₀ _ g.N_pos'.ne'] at hp
  exact ⟨fun i => by exact_mod_cast (hp i).trans (Nat.one_le_cast.mpr guard.one),
    le_trans (by exact_mod_cast hd) guard.two, hm⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
