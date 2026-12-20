module
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Local
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenCut

/-! # Uniform sectors on tensor products -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Ob Sheet.Cut Coh OAI.NumberTheory.HeckeWeil.AR
open Finset (univ)

namespace Sheet.Cut

variable {ι : Type*} {C : Sheet} [C.Tensor] [C.Rectangle]
  [C.Length] [C.ProductLength]

lemma len_ten_cells {s : Finset ι} {f : ι → C.Cut} {X : ι → C.Ob}
    (h : ∀ i ∈ s, f i ≤ (X i).full) :
    len (s.ten f) = ∏ i ∈ s, len (f i) := by
  rw [← Finset.ten_eq_prod]
  change len (s.toList.ten _) = s.toList.ten _
  refine s.toList_induction _ ?_ ?_
  · simp only [List.ten_nil, len_one]
  · intro i hi l hl _ ih
    have e : l.ten f ≤ (l.ten X).full := by
      rw [full_list_ten]
      exact List.ten_le_ten (fun j hj => h j (hl j hj))
    rw [List.ten_cons, List.ten_cons, len_mul (h i hi) e, ih]

end Sheet.Cut

namespace Coh.HostTen

variable {ι : Type*} {s : Finset ι} {W : Coh}
  {A : ι → W.C.Ob} {X : ι → W.G.Back.Cut}

lemma rank (s : Finset ι) (A : ι → W.C.Ob) :
    W.r (s.ten A) = ∏ i ∈ s, W.r (A i) := by
  rw [Finset.map_ten' _ W.r_one W.r_mul, Finset.ten_eq_prod]

lemma register [W.Metric] [W.TensorCompat] (a : ∀ i ∈ s, W.Register (A i)) :
    W.Register (s.ten A) :=
  Finset.ten_induction W.Register (fun _ _ => Register.mul) W.register_one a

variable [BackAPI] [W.Strict]

lemma obj (s : Finset ι) (A : ι → W.C.Ob) :
    W.H (s.ten A) = s.ten fun i => W.H (A i) :=
  Finset.map_ten' W.H W.H_one W.H_mul ..

lemma reg_unit (W : Coh) [W.Strict] : W.Regular 1 1 := by
  simpa only [W.H_one, full_one] using W.bundle_one.regular_full

lemma regular (x : ∀ i ∈ s, W.Regular (A i) (X i)) :
    W.Regular (s.ten A) (s.ten X) :=
  Finset.ten_induction₂ W.Regular (fun _ _ _ _ => Regular.mul) (reg_unit W) x

end Coh.HostTen

namespace C14.Sector
variable {W : Coh} {ι : Type*} {α : ι → Type*} [Fintype ι]

/-- Sector product. -/
def ten (Z : ∀ i, Sector W (α i)) : Sector W (∀ i, α i) where
  E := univ.ten fun i => (Z i).E
  part j := univ.ten fun i => (Z i).part (j i)

variable [BackAPI] [W.Strict] [W.Metric] [W.TensorCompat]
variable {Z : ∀ i, Sector W (α i)} [∀ i, Fintype (α i)]

omit [Fintype ι] [BackAPI] [W.Strict] in
private lemma reg_list (z : ∀ i, (Z i).Even) (l : List ι) :
    W.Register (l.ten fun i => (Z i).E) := by
  induction l with
  | nil => rw [List.ten_nil]; exact W.register_one
  | cons i l ih =>
    rw [List.ten_cons]; exact (z i).register.mul ih

/-- To get from all tuple cells to full, replace one component at a time. -/
private lemma to_full (z : ∀ i, (Z i).Even)
    (P : W.C.Ob → W.G.Back.Cut → Prop)
    (cells : ∀ j, P (ten Z).E ((ten Z).part j))
    (step : ∀ (i) {A B X}, W.Regular A X → W.Register B →
      (∀ a, P (A * (Z i).E * B) (X * (Z i).part a * (W.H B).full)) →
        P (A * (Z i).E * B) (X * (W.H (Z i).E).full * (W.H B).full)) :
    P (ten Z).E (W.H (ten Z).E).full := by
  classical
  let (i : ι) : Nonempty (α i) := (z _).nonempty
  let L (l : List ι) := l.ten fun i => (Z i).E
  suffices ∀ (l : List ι), l.Nodup → ∀ {A X}, W.Regular A X →
      (∀ j : ∀ i, α i, P (A * L l) (X * l.ten fun i => (Z i).part (j i))) →
      P (A * L l) (X * (W.H (L l)).full) by
    have h := this univ.toList (Finset.nodup_toList _) (HostTen.reg_unit W)
    simp only [one_mul] at h
    exact h cells
  intro l
  induction l with
  | nil =>
    intro _ _ _ _ h
    obtain ⟨j⟩ := (inferInstance : Nonempty (∀ i, α i))
    simpa only [L, List.ten_nil, W.H_one, full_one] using h j
  | cons i l ih =>
    intro hd A X hx h
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
    rw [show L (i :: l) = (Z i).E * L l by simp [L], W.H_mul, full_mul, ← mul_assoc, ← mul_assoc]
    apply step i hx (reg_list z l)
    intro a
    apply ih hd (hx.mul ((z i).regular a))
    intro j
    have eq : l.ten (fun k => (Z k).part ((Function.update j i a) k)) =
        l.ten fun k => (Z k).part (j k) :=
      List.ten_congr fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
    simpa only [L, List.ten_cons, Function.update_self, eq, ← mul_assoc] using
      h (Function.update j i a)

variable [DecidableEq ι]

lemma even_ten (z : ∀ i, (Z i).Even) : (ten Z).Even := by
  have a : W.Register (ten Z).E := HostTen.register fun i _ => (z i).register
  have parts (j) : W.Regular (ten Z).E ((ten Z).part j) :=
    HostTen.regular fun i _ => (z i).regular (j i)
  have size (j) : len ((ten Z).part j) = W.r (ten Z).E / Fintype.card (∀ i, α i) := by
    dsimp only [ten]
    rw [HostTen.rank, len_ten_cells (fun i _ => (z i).le (j i)), Fintype.card_pi, Nat.cast_prod,
      ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun i _ => (z i).len _)
  refine ⟨⟨a.bundle, parts, Direct.of_sup ?_ ?_⟩, a, size⟩
  · refine le_antisymm (Finset.sup_le fun j _ => (parts j).le) ?_
    apply to_full z (fun _ U => U ≤ univ.sup (ten Z).part)
    · exact fun j => Finset.le_sup (Finset.mem_univ j)
    · intro i A B X _ _ h
      rw [← (z i).direct.sup_eq, mul_finset_sup, finset_sup_mul]
      exact Finset.sup_le fun j _ => h j
  · let (i : ι) : Nonempty (α i) := (z i).nonempty
    simp only [size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rk_H]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

variable [BackLocal] {v : W.Place}

omit [W.Metric] [W.TensorCompat] in
lemma Good.here_of_span {κ : Type*} [Fintype κ] {S : Sector W κ} (s : S.Good)
    (e : v.Extended)
    (span : ∀ {h}, 0 ≤ h → (v.bred h S.E).full ≤ univ.sup (S.bar v h)) :
    S.Here v where
  bar_direct {h} hh := by
    have eq : univ.sup (S.bar v h) = (v.bred h S.E).full :=
      le_antisymm (Finset.sup_le fun i _ => S.bar_le v h i) (span hh)
    refine ⟨Finset.supIndep_of_val_le_below W.bmass eq.le W.bmass.zero
      (fun _ _ _ _ => W.bmass.val ..) ?_ ?_, eq⟩
    · intro U hu ne
      rw [← W.bmass.zero]
      exact v.strict_bred hh S.E (Set.mem_Iic.mpr bot_le) hu (bot_lt_iff_ne_bot.mpr ne)
    · rw [eq, ← v.bar_full hh s.bundle, e.bmass_bar hh ⟨s.bundle,le_rfl⟩, len_full,
        s.direct.rk_eq, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun i _ => e.bmass_bar hh (s.regular i).toBHost).le

lemma here_ten (z : ∀ i, (Z i).Even) (e : v.Extended)
    (here : ∀ i, (Z i).Here v) :
    (ten Z).Here v := by
  have good := (even_ten z).toGood
  apply good.here_of_span e
  intro h hh
  let T := univ.sup ((ten Z).bar v h)
  rw [← v.bar_full hh good.bundle]
  apply to_full z (fun A X => v.bar h A X ≤ T)
  · exact fun j => Finset.le_sup (f := (ten Z).bar v h) (Finset.mem_univ j)
  intro i A B X x b hyp
  have f : (Z i).Frame v h := ⟨(z i).toGood, here i, e, hh⟩
  have y : W.BHost B (W.H B).full := ⟨b.bundle,le_rfl⟩
  rw [e.bar_mul hh (x.mul (z i).bundle.regular_full).toBHost y,
    e.bar_mul hh x.toBHost ⟨(z i).bundle,le_rfl⟩, v.bar_full hh (z i).bundle,
    ← f.lsum_const x.bundle (v.bar_le ..)]
  apply le_trans (Finset.map_sup_below _ (· ⊛ v.bar h B (W.H B).full) (bot_rmul _)
    (fun _ _ p q => e.sup_rmul_bar hh (x.bundle.mul (z i).bundle) p q y)
    ((Z i).lsum_le hh (fun _ => v.bar_le ..))).le
  refine Finset.sup_le fun j _ => ?_
  have p := (z i).regular j
  simpa only [bar, e.bar_mul hh (x.mul p).toBHost y, e.bar_mul hh x.toBHost p.toBHost] using hyp j

end C14.Sector
end OAI.NumberTheory.BSD.RADCOM
