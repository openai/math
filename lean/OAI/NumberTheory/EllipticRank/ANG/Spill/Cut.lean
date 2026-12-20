module

public import OAI.NumberTheory.EllipticRank.ANG.Splice
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Short
public import OAI.NumberTheory.EllipticRank.ANG.Spill.Recede

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

abbrev modSignal {α : Type} (m : ℕ) (x : α → ℤ) : α → ZMod m :=
  fun u => (x u : ZMod m)

abbrev onPaper {m : ℕ} {α : Type} (x : α → ZMod m) : α → ℤ :=
  fun u => ((x u).val : ℤ)

def fits {α : Type} (x : α → ℤ) (w : ℝ) : Prop :=
  ∀ u, |(x u : ℝ)| ≤ w

lemma onPaper_fits {α : Type} (x : α → ZMod m) : fits (onPaper x) m :=
  fun u => by
    rw [onPaper,Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact_mod_cast (x u).val_lt.le

lemma fits.mono {α : Type} {x : α → ℤ} {w v} (h : fits x w) (l : w ≤ v) :
    fits x v :=
  fun u => (h u).trans l

omit [NeZero m] in
lemma fits.mod_eq {α : Type} {x : α → ℤ} {w} (h : fits x w)
    (l : 2 * w < m) (u v : α) (eq : modSignal m x u = modSignal m x v) :
    x u = x v := by
  have b : |x u - x v| < m := by
    exact_mod_cast ((abs_sub _ _).trans (add_le_add (h u) (h v))).trans_lt (by linarith : w+w < m)
  have d : (m : ℤ) ∣ x u - x v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr eq)
  by_contra he
  exact b.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he)) (by
    rcases abs_choice (x u - x v) with j | j <;> rw [j]
    exact d
    exact dvd_neg.mpr d))

lemma fits.rangeLog {α : Type} [Finite α] [Nonempty α]
    {x : α → ℤ} {H : ℝ} (h : fits x (m/H^2)) (hh : 0 < H) (y : α → ZMod m) :
    Config.rangeLog (x - onPaper y) ≤ Real.log m + 2/H^2 := by
  let r := ⌊(m:ℝ)/H^2⌋
  have rp : 0 ≤ r := Int.floor_nonneg.mpr (by positivity)
  have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  have le : Set.range (x - onPaper y) ⊆ Set.Icc (-r - m + 1) r := by
    rintro _ ⟨u,rfl⟩
    have j : |x u| ≤ r := Int.le_floor.mpr (by exact_mod_cast h u)
    have k := (y u).val_lt
    simp only [Pi.sub_apply,onPaper, Set.mem_Icc]
    rw [abs_le] at j
    omega
  have b := Nat.card_mono (Set.finite_Icc _ _) le
  conv_rhs at b => rw [← Finset.coe_Icc,Nat.card_coe_set_eq,Set.ncard_coe_finset,Int.card_Icc]
  let a := Nat.card (Set.range (x - onPaper y))
  have k : (a:ℝ) ≤ m + 2 * (r:ℝ) := by
    exact_mod_cast (show (a:ℤ) ≤ m + 2*r by unfold a; omega)
  have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a from Nat.card_pos)
  change Real.log a ≤ _
  rw [← sub_le_iff_le_add',← Real.log_div ap.ne' mp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ap mp)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ mp]
  have : (r:ℝ) ≤ m/H^2 := Int.floor_le _
  linear_combination k + 2 * this

namespace Split

variable (s : Split k f) {x : E.Ω → ℤ}

abbrev minus (m : ℕ) [NeZero m] (x : E.Ω → ℤ) := onPaper (s.L (modSignal m x))
abbrev plus (m : ℕ) [NeZero m] (x : E.Ω → ℤ) := onPaper (s.R (modSignal m x))
def spill (m : ℕ) [NeZero m] (x : E.Ω → ℤ) := x - s.minus m x - s.plus m x

lemma minus_typed (h : Typed k x) : Typed s.l (s.minus m x) :=
  (s.left_typed (x := modSignal m x) (h.map _)).by_eq fun _ _ => congrArg (fun z : ZMod m => (z.val : ℤ))
lemma plus_typed (h : Typed k x) : Typed s.r (s.plus m x) :=
  (s.right_typed (x := modSignal m x) (h.map _)).by_eq fun _ _ => congrArg (fun z : ZMod m => (z.val : ℤ))
lemma spill_typed (h : Typed k x) : Typed k (s.spill m x) :=
  (h.sub ((s.minus_typed h).mono s.l_le)).sub ((s.plus_typed h).mono s.r_le)

lemma spill_mod :
    modSignal m (s.spill m x) = modSignal m x - s.L (modSignal m x) - s.R (modSignal m x) := by
  funext u
  simp only [modSignal,spill,minus,plus,onPaper,Pi.sub_apply, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_zmod_val]

variable {H : ℝ}

private lemma see {c : E.lex.Chart} (hh : 2 ≤ H) (j : fits x (m/H^2))
    (tx : Hue E.a (gallery c) k (x ∘ c.emb))
    (tl : Hue E.a (gallery c) s.l (s.L (modSignal m x) ∘ c.emb))
    (tr : Hue E.a (gallery c) s.r (s.R (modSignal m x) ∘ c.emb)) :
    ∃ z : ℝ, 0 ≤ z ∧
      (gallery c).reel.price .cold (send 1 (s.spill m x ∘ c.emb) +
        send z (modSignal m (s.spill m x ∘ c.emb))) ≤
        spillage (Real.log m) H + z * (k.mass * Real.log m) := by
  let l := s.L (modSignal m x) ∘ c.emb
  let r := s.R (modSignal m x) ∘ c.emb
  have i : fits (x ∘ c.emb) (m/H^2) := fun _ => j _
  have a : Hue E.a (gallery c) k (onPaper l) := (tl.mono s.l_le).by_eq fun _ _ => congrArg (fun z : ZMod m => (z.val : ℤ))
  have b : Hue E.a (gallery c) k (onPaper r) := (tr.mono s.r_le).by_eq fun _ _ => congrArg (fun z : ZMod m => (z.val : ℤ))
  have v : Hue E.a (gallery c) k (s.spill m x ∘ c.emb) := (tx.sub a).sub b
  refine short (a := E.a) (fun _ _ => congrArg (fun z : ℤ => (z : ZMod m))) (v.by_eq fun _ _ => congrArg Int.cast) (rangeLog_zmod _)
    (Real.log_nonneg (by exact_mod_cast Nat.pos_of_neZero m)) (by linarith) s.ne ?_ ?_
  · refine ⟨s.l, s.left.subset.trans Set.inter_subset_right, _, _, l, _, tl, rangeLog_zmod _,
      tx.sub b, i.rangeLog (by positivity) _, fun u w m n => ?_⟩
    change x (c.emb u) - onPaper r u = x (c.emb w) - onPaper r w at n
    change x (c.emb u) - onPaper l u - onPaper r u = x (c.emb w) - onPaper l w - onPaper r w
    rw [sub_right_comm,n,sub_right_comm, show onPaper l u = onPaper l w by rw [onPaper,onPaper,m]]
  · refine ⟨s.r, s.right.subset.trans Set.inter_subset_right, _, _, r, _, tr, rangeLog_zmod _,
      tx.sub a, i.rangeLog (by positivity) _, fun u w m n => ?_⟩
    exact congrArg₂ (·-·) n (show onPaper r u = onPaper r w by rw [onPaper,onPaper,m])

/-- Entropy fee of an integral residual, at any live transaction. -/
lemma spill_fee {τ : E.lex.Trace} {X : Exact E.Ω}
    (hh : 2 ≤ H) (j : fits x (m/H^2)) (h : Typed k x)
    (g : τ.Good X) (live : τ.Live X (s.spill m x)) :
    τ.H X (s.spill m x) ≤ spillage (Real.log m) H * (E.D / E.Z) := by
  have b : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  have sm : 2 * (m/H^2) < m := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [show (2:ℝ)^2 ≤ H^2 by gcongr, b]
  have t : Typed k (modSignal m x) := h.map _
  rcases s.cases t with ⟨c,d⟩ | ⟨n,name,a,p,e⟩
  · rw [g.H_zero (fun u v => by
      simp only [spill,minus,plus,onPaper,L,R,Function.comp_apply,Pi.sub_apply]
      rw [d u v, j.mod_eq sm u v (c u v)])]
    have := Real.log_nonneg b
    have := div_pos E.D_pos E.Z_pos
    unfold spillage
    positivity
  refine recede_key ?_ g live
  filter_upwards [e,h.hue,(s.left_typed t).hue,(s.right_typed t).hue] with c hc tx tl tr
  obtain ⟨z,hz,k⟩ := s.see hh j tx tl tr
  refine ⟨_,hc,z,hz,?_⟩
  have eq : (s.key n name).res = modSignal m (s.spill m x) := by
    rw [spill_mod]
    unfold L R
    rw [← p,← a]
    rfl
  rw [eq,Kit.Q_cold,map_add,manifest_exact,manifest_exact]
  exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (s.budget E m) hz))

end Split
end OAI.NumberTheory.EllipticRank.ANG
