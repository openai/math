module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Flashes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Panorama

/-!
# Crossing witnesses

Positive translated rectangles uniquely identify which disjoint cell
paid for a given place; this avoids all multiplicity losses.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {R : Roller M.toEngine} {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}

open Digit

section
variable (h : F ≤ T.K n)

/-- A point back from the tester. -/
def back (b : Bin F) (v : FinPlace (T.K n)) : TimeGroup F.G :=
  (Multiplicative.ofAdd (b.y - logP v.p), b.g * (GField.res h (v.arFrob ℚ))⁻¹)

end

namespace Machine

variable (M) (h : F ≤ T.K n) (m W)

/-- A crossing at a place, with positive profile there. -/
def Hit (b : Bin F) (f : Profile F.G) (v : FinPlace (T.K n)) (H : ℝ) : Prop :=
  0 < f (back h b v) ∧ 0 ≤ H ∧
    M.sp n v (M.slot F m W b.profile) 0 H ≤ M.sp n v (M.slot F m W f) 0 H

def Finds (b : Bin F) (f : Profile F.G) (a : ℝ) : Prop :=
  ∃ (s : Finset (FinPlace (T.K n))) (D : FinPlace (T.K n) → ℝ),
    a * Real.exp b.x ≤ (∑ i ∈ s, i.toPlace.weight * D i) ∧
    ∀ i ∈ s, M.Hit m W h b f i (D i)

variable {M h m W}

namespace Calibrated

variable (cal : M.Calibrated R)
include cal

lemma hit_mono (hf : f.Step) (hg : g.Step) (hle : f ≤ g) {b v H}
    (hit : M.Hit m W h b f v H) :
    M.Hit m W h b g v H :=
  ⟨hit.1.trans_le (hle _), hit.2.1, hit.2.2.trans (M.sp_mono _ (cal.mono hf hg hle) _ _)⟩

lemma finds_sup (hf : f.Step) (hg : g.Step) (dis : ∀ z, f z = 0 ∨ g z = 0) {b a c}
    (h₁ : M.Finds m W h b f a) (h₂ : M.Finds m W h b g c) :
    M.Finds m W h b (f ⊔ g) (a+c) := by
  classical
  obtain ⟨s,D,hs,hs'⟩ := h₁
  obtain ⟨t,E,ht,ht'⟩ := h₂
  have hd : Disjoint s t :=
    Finset.disjoint_left.mpr (fun v vs vt =>
      (dis (back h b v)).elim (hs' v vs).1.ne' (ht' v vt).1.ne')
  let Z v := if v ∈ s then D v else E v
  have left {v} (e : v ∈ s) : Z v = D v := ite_eq_left e
  have right {v} (e : v ∈ t) : Z v = E v := ite_eq_right (Finset.disjoint_left.mp hd.symm e)
  refine ⟨s ∪ t, Z, ?_, ?_⟩
  · rw [Finset.sum_union hd,add_mul]
    refine (add_le_add hs ht).trans_eq ?_
    exact congrArg₂ _ (Finset.sum_congr rfl (fun v e => by rw [left e]))
      (Finset.sum_congr rfl (fun v e => by rw [right e]))
  · intro v e
    rcases Finset.mem_union.mp e with e|e
    · rw [left e]
      exact cal.hit_mono hf (hf.sup hg) le_sup_left (hs' v e)
    · rw [right e]
      exact cal.hit_mono hg (hf.sup hg) le_sup_right (ht' v e)

/-- Elementary backward crossing. -/
lemma hit_backward (h : F ≤ T.K n) (fl : Flashes o T) (c : Bin F) :
    ∀ᶠ p in cofinite, ∀ v : AbovePrime (T.K n) p, ∀ b : Bin F,
      c.x ≤ b.x - logP p → b.y - logP p ≤ c.y →
      b.g * (GField.res h (v.1.arFrob ℚ))⁻¹ = c.g →
      b.h ≤ c.h → b.active p ≤ W.w →
      ∀ H, 0 ≤ H → H < (c.h-b.h)*Real.exp b.x*(logP p / p.val) →
        M.Hit m W h b c.profile v.1 H := by
  filter_upwards [fl h] with p hp v b hx hy e hl ha H hH lt
  have hs := hp v b.g b.x b.y b.h c.h (b.length_bound p) b.h_pos.le hl H lt
  rw [e] at hs
  let g := Profile.colored (b.x-logP p) (b.y-logP p) {c.g} c.h
  have sg : g.Step := Profile.step_bar ..
  have hit : M.Hit m W h b g v.1 H := by
    refine ⟨?_,hH,cal.send h v b.step sg (b.active_of ha) hH ?_⟩
    · simp [g,back,e,v.2,Profile.colored,Profile.coe_bar,Set.indicator,b.xy,c.h_pos]
    · rw [sub_zero]
      exact hs
  refine cal.hit_mono sg c.step ?_ hit
  intro z
  simp only [g,Profile.colored,Bin.profile,Profile.coe_bar,Set.indicator]
  split
  next hz =>
    rw [ite_eq_left (show z ∈ TimeGroup.rect c.x c.y {c.g} from
      ⟨⟨hx.trans_lt hz.1.1,hz.1.2.trans hy⟩,hz.2⟩)]
  split <;> simp

lemma finds_bin (m : o.Axes) (W : o.Width) (h : F ≤ T.K n)
    (fl : Flashes o T) (rich : Rich T) (c : Bin F) {a} (ha : a < c.profile.mass) :
    ∀ᶠ b in thin F W.w, M.Finds m W h b c.profile a := by
  have hd : 0 < (F.d:ℝ) := by exact_mod_cast Module.finrank_pos
  have ht : a/c.h < c.ℓ / F.d := by
    rw [div_lt_div_iff₀ c.h_pos hd,mul_comm c.ℓ]
    exact (mul_lt_mul_of_pos_right ha hd).trans_eq ((mul_comm ..).trans c.mass)
  obtain ⟨r,hr,rlt⟩ := exists_between (max_lt ht (div_pos c.ℓ_pos hd))
  obtain ⟨(har : a/c.h < r),(rp : 0 < r)⟩ := max_lt_iff.mp hr
  have htc : a/r < c.h := by
    rw [div_lt_iff₀' rp]; exact (div_lt_iff₀ c.h_pos).mp har
  obtain ⟨d,hd₀,hcd⟩ := exists_between (max_lt htc c.h_pos)
  obtain ⟨had,(hp : 0 < d)⟩ := max_lt_iff.mp hd₀
  have hα : -c.y < -c.x - r*F.d := by
    have : r*F.d < c.y-c.x := (lt_div_iff₀ hd).mp rlt
    linarith only [this]
  obtain ⟨α,hα,αlt⟩ := exists_between hα
  have hi : α < -c.x := αlt.trans (sub_lt_self _ (mul_pos rp hd))
  have rr : r < (-c.x-α) / F.d := (lt_div_iff₀ hd).mpr (by linarith only [αlt])
  have cutoff {P : Nat.Primes → Prop} (e : ∀ᶠ p in cofinite, P p) :
      ∃ t, ∀ p : Nat.Primes, t < logP p → P p := by
    have h : Set.Finite {p | ¬ P p} := e
    obtain ⟨t,ht⟩ := (h.image (fun p : Nat.Primes => logP p)).bddAbove
    exact ⟨t,fun p hp => not_not.mp (fun hn => hp.not_ge (ht ⟨p,hn,rfl⟩))⟩
  obtain ⟨t,back⟩ := cutoff (cal.hit_backward (m := m) (W := W) h fl c)
  filter_upwards [(thin_x F W.w).eventually (rich h hi rr),
    (thin_x F W.w).eventually (eventually_gt_atTop (t-α)),
    (thin_inset F W.w).eventually (eventually_ge_atTop (-c.x)),
    (thin_h F W.w).eventually (gt_mem_nhds (sub_pos.mpr hcd)),
    (thin_len F W.w).eventually (ge_mem_nhds (by linarith only [hα] : 0 < c.y + α))]
    with b hs hx hi' hb hl
  obtain ⟨s,hs,hbudget⟩ := hs (c.g⁻¹ * b.g)
  refine ⟨s,fun v => (logP v.p / v.p.val) * (d * Real.exp b.x),?_,?_⟩
  · simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (((div_lt_iff₀' rp).mp had).le.trans
      (mul_le_mul_of_nonneg_right hbudget hp.le)) (Real.exp_pos _).le
  intro v hv
  obtain ⟨hlo,hhi,hg⟩ := hs v hv
  have k : 0 < logP v.p / v.p.val := div_pos (logP_pos _) (by exact_mod_cast v.p.prop.pos)
  change b.y-b.x ≤ c.y+α at hl
  change b.h < c.h-d at hb
  change -c.x ≤ W.w/b.h - b.x at hi'
  apply back v.p (((sub_lt_iff_lt_add ..).mp hx).trans_le hlo) ⟨v,rfl⟩
  · linarith only [hhi]
  · linarith only [hl,hlo]
  · simp [hg]
  · linarith only [hb,hp]
  · exact (le_div_iff₀' b.h_pos).mp (hhi.trans (by linarith only [hi']))
  · exact (mul_pos k (mul_pos hp (Real.exp_pos _))).le
  · change (logP v.p / v.p.val) * (d * Real.exp b.x) < _
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (show d < c.h-b.h by linarith only [hb]) (Real.exp_pos _)) k

lemma probes (fl : Flashes o T) (rich : Rich T) : M.Probes := by
  intro F m W _ f hf
  obtain ⟨n,h⟩ := T.cofinal F
  let P (f : Profile F.G) :=
    ∀ a, a < f.mass → ∀ᶠ b in thin F W.w, M.Finds m W h b f a
  suffices P f by
    intro a ha
    filter_upwards [this a ha] with b hb
    obtain ⟨s,D,bud,hit⟩ := hb
    exact ⟨n,s,D,bud,fun _ e => (hit _ e).2⟩
  refine bin_induction hf P ?_ (fun c _ _ ha => cal.finds_bin m W h fl rich c ha) ?_
  · intro a ha
    rw [Profile.mass_zero] at ha
    exact Eventually.of_forall (fun b => ⟨∅,fun _ => 0,by
      rw [Finset.sum_empty]
      exact mul_nonpos_of_nonpos_of_nonneg ha.le (Real.exp_pos _).le,by simp⟩)
  intro f g sf sg _ _ dis pf pg a ha
  obtain ⟨c,ch,cf⟩ := exists_between ((sub_lt_iff_lt_add ..).mpr
    (ha.trans_le (Profile.mass_sup_le_add ..)))
  filter_upwards [pf c cf, pg (a-c) (by linarith)] with b x y
  have e := cal.finds_sup sf sg dis x y
  rwa [show c + (a-c) = a by ring] at e

end Calibrated
end Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
