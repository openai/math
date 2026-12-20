module
public import OAI.NumberTheory.EllipticRank.SAM.Overlap
public import OAI.NumberTheory.EllipticRank.SAM.Walls

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask IPred Flag
variable {A I : NSA.Obj.{0}}

/-- Sliding telescoping with endpoints. -/
theorem slide_sum (f : ℕˢ → G.R) (n k : ℕˢ) [G.Small (HFin n)] [G.Small (HFin k)]
    (hf : ∀ i, i+k > n → f i = 0)
    (l : Legal f := by legal) :
    Scale.sum (fun i : HFin n => f (hval i+1-k) - f (hval i+1)) =
      G.res k * f 0 := by
  calc
    _ = Scale.sum (fun i : HFin n => Scale.sum (fun j : HFin k =>
        f (hval i-hval j) - f (hval i+1-hval j))) := by
      focus_sum; intro i
      have h := (show Legal (fun j => f (hval i+1-j)) by legal).sum_step k
      simp only [show hval i+1-0 = hval i+1 by standardize; omega] at h
      rw [←h]; focus_sum; intro j; rw [show hval i+1-(hval j+1) = hval i-hval j by standardize; omega]
    _ = _ := by
      rw [show (k : ℝˢ) = hcard (HFin k) by simp]

      rw [←Scale.sum_const]
      focus_sum +swap [Scale.sum (I:=HFin k) (G:=G)]; intro j
      have h := (show Legal (fun i => -f (i-hval j)) by legal).sum_step n
      simp only [show 0-hval j = 0 by standardize; omega, hf (n-hval j) (by standardize; omega),
        neg_zero, neg_sub_neg, zero_sub, neg_neg] at h
      exact h

theorem swap_sum [G.Small I] [G.Small A] (f : I → A → G.R) (l : Legal f := by legal) :
    Scale.sum (fun i => Scale.sum (fun a => f i a)) =
      Scale.sum (fun a => Scale.sum (fun i => f i a)) := by
  focus_sum +swap [Scale.sum (I:=I) (G:=G)]; intro; rfl

namespace Screen
variable (s : Screen A V) (F : V.Flag)

theorem sort (p q) :
    s.mass F p + s.mass F q ≤ s.mass F (p ∩ₚ q) + s.mass F (p ∪ₚ q) := by
  unfold mass
  rw [s.cap (fun _ => mem_cap),s.cup (fun _ => mem_cup)]
  exact F.supermodular_moment ..

theorem split (p q) : s.mass F (p ∩ₚ q) + s.mass F (p ∩ₚ ¬ₚq) ≤ s.mass F p := by
  apply (s.sort ..).trans
  rw [s.mass_none _ (by simp; grind),zero_add]
  apply le_of_eq; congr 1
  exact ipred_ext (by simp; grind)

/-- Mass loss splitting the full domain in two. -/
def crossing (p : IPred A) := F.tr - s.mass F p - s.mass F (¬ₚp)

@[legal] theorem legal_crossing : Legal s.crossing := by unfold crossing; legal

/-- Local split costs no more, by supermodularity. -/
theorem split_fee (p q) :
    s.mass F p ≤ s.mass F (p ∩ₚ q) + s.mass F (p ∩ₚ ¬ₚq) + s.crossing F q := by
  have t := s.sort F (p ∪ₚ q) (¬ₚq)
  rw [show (p ∪ₚ q) ∩ₚ ¬ₚq = p ∩ₚ ¬ₚq from ipred_ext (by simp; grind),
    s.mass_all _ (p:=(p ∪ₚ q) ∪ₚ ¬ₚq) (by simp; grind)] at t
  unfold crossing
  linarith only [t,s.sort F p q]

variable [G.Small I]

/-- Loss to reading. -/
def toll (y : A ⟶ᵢ I) (p : IPred A) :=
  s.mass F p - Scale.sum (fun i => s.mass F (p ∩ₚ fiber y i))

omit [G.Small I] in
@[legal] theorem legal_toll : Legal (s.toll (I:=I)) := by unfold toll; legal

variable (y : A ⟶ᵢ I)

theorem toll_nonneg (h : F.Within 0 1) (p) : 0 ≤ s.toll F y p :=
  sub_nonneg.mpr (s.packing h _ p (by simp; grind) (by simp; grind))

theorem toll_split (p q) :
    s.toll F y p ≤ s.toll F y (p ∩ₚ q) + s.toll F y (p ∩ₚ ¬ₚq) + s.crossing F q := by
  unfold toll
  apply (sub_le_sub_right (s.split_fee F p q) _).trans
  rw [sub_add_sub_comm,sub_add_eq_add_sub]
  apply sub_le_sub le_rfl
  focus_sum; intro i

  have swap r : p ∩ₚ r ∩ₚ fiber y i = p ∩ₚ fiber y i ∩ₚ r :=
    ipred_ext (by simp; grind)
  rw [swap,swap (¬ₚq)]
  exact s.split ..

theorem toll_constant (h : F.Within 0 1) (p : IPred A)
    (c : ∀ a, a ∈ p → ∀ b, b ∈ p → y a = y b) : s.toll F y p = 0 := by
  apply le_antisymm _ (s.toll_nonneg F y h p)
  apply sub_nonpos.mpr
  by_cases e : ∃ a, a ∈ p
  · obtain ⟨a,ha⟩ := e
    apply le_trans _ (Scale.single_le_sum (by legal) (fun _ => s.mass_nonneg h _) (y a))
    exact s.mass_mono h (by simp; exact fun b hb => ⟨hb,c b hb a ha⟩)
  · push Not at e
    rw [s.mass_none _ e]
    focus_sum; intro; exact s.mass_nonneg h _

/-- Can charge reading y first, then reading z on each class. -/
theorem toll_comp {J : NSA.Obj.{0}} [G.Small J] (z : A ⟶ᵢ J) (h : F.Within 0 1) (p) :
    s.toll F z p ≤
      s.toll F y p + Scale.sum (fun i => s.toll F z (p ∩ₚ fiber y i)) := by
  unfold toll
  rw [Scale.sum_sub (by legal) (by legal), ←add_sub_assoc, sub_add_cancel]
  apply sub_le_sub le_rfl
  rw [swap_sum (fun i j => s.mass F (p ∩ₚ fiber y i ∩ₚ fiber z j))]
  focus_sum; intro j
  exact s.packing h _ _ (by simp; grind) (by simp; grind)

/-- Charge reading membership via finer state. -/
theorem terminal (h : F.Within 0 1) (p q : IPred A)
    (e : ∀ a, a ∈ p → ∀ b, b ∈ p → y a = y b → a ∈ q → b ∈ q) :
    s.mass F p ≤ s.mass F (p ∩ₚ q) + s.mass F (p ∩ₚ ¬ₚq) + s.toll F y p := by
  suffices g : Scale.sum (fun i => s.mass F (p ∩ₚ fiber y i)) ≤
      s.mass F (p ∩ₚ q) + s.mass F (p ∩ₚ ¬ₚq) by
    unfold toll; linarith only [g]
  apply le_trans _ (add_le_add
    (sub_nonneg.mp (s.toll_nonneg F y h (p ∩ₚ q)))
    (sub_nonneg.mp (s.toll_nonneg F y h (p ∩ₚ ¬ₚq))))
  focus_sum; intro i

  by_cases w : ∃ a, a ∈ p ∧ a ∈ q ∧ y a = i
  · apply le_trans _ (le_add_of_nonneg_right (s.mass_nonneg h _))
    exact s.mass_mono h (by simp; grind)
  · apply le_trans _ (le_add_of_nonneg_left (s.mass_nonneg h _))
    exact s.mass_mono h (by simp; grind)

/-- Reading with margin. Use `toll_split` to charge removing a window
(which itself has toll zero) at the price of a binary wall crossing.
Sliding telescopes to k times toll; u times crossings sum paid by width. -/
theorem price_toll (h : F.Within 0 1) (p : IPred A) (x : A ⟶ᵢ fixed ℕ)
    {n k : ℕˢ} (mn : G.Mod n) (mk : G.Mod k)
    (b : ∀ a, x a ≤ n)
    (locality : ∀ a, a ∈ p → ∀ b, b ∈ p → x a ≤ x b + k → x b ≤ x a + k → y a = y b)
    {u : ℝˢ} {P M : V.Flag} (pos : 0 ≤ u) (m : G.Mod u)
    (w : s.Paint (fun a => u * x a) P)
    (v : s.Paint (fun a => -u * x a) M) :
    G.res u * G.res k * s.toll F y p ≤ width P M F := by
  have := Scale.small_hFin mk
  have : G.Small (HFin (n+k)) := Scale.small_hFin (by xrtrop +cash)
  have b' : ∀ a, x a ≤ n+k := by standardize with b; intro a; exact (b a).trans (by omega)
  rw [width,w.rise F x (n+k) b' pos m,v.fall F x (n+k) b' pos m,
    ←mul_neg, ←mul_sub, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by rtrop)
  let f i := s.toll F y (p ∩ₚ wall x i)
  have z : ∀ i, i+k > n+k → f i = 0 := by
    intro i l
    apply s.toll_constant F y h
    intro a ha
    simp at ha; have r := ha.2
    have r' := b a
    exfalso
    standardize with l r r'; omega

  have e : f 0 = s.toll F y p := by
    unfold f; congr 1
    exact ipred_ext (by standardize; simp)
  rw [←e, ←slide_sum f (n+k) k z]
  focus_sum; intro i
  generalize hval i+1 = t
  let q := p ∩ₚ wall x (t-k)
  have r := s.toll_split F y q (wall x t)
  have e1 : q ∩ₚ wall x t = p ∩ₚ wall x t :=
    ipred_ext (by standardize; intro a; dsimp; grind)
  have e2 : s.toll F y (q ∩ₚ ¬ₚwall x t) = 0 := by
    apply s.toll_constant F y h
    unfold q; simp only [mem_cap,mem_inv,mem_wall]
    rintro a ⟨⟨ha,la⟩,ra⟩ b ⟨⟨hb,lb⟩,rb⟩
    exact locality a ha b hb (by standardize with ra lb; omega) (by standardize with rb la; omega)
  rw [e1,e2,crossing,mass,mass] at r
  unfold f; unfold q at r
  linarith only [r]

end Screen
end OAI.NumberTheory.EllipticRank.SAM
