module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Faint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Cast

/-!
# Decoding soft tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist Stage Edge
open scoped Topology

variable {μ : Type}

def Sees (σ : Emb) (y : PinPoint) := ∀ a, ‖σ a‖ = y.abv a

variable [Fintype μ]

/-- Simultaneous evaluation bounds over an entire cell at points near
a test center. `s` is depth relative to the deck pin. -/
def Glows (x : μ → K) (r : ℝ) (z : Cell) (m : Pin) (s : ℝ) (n : ℕ) (f : Poly μ) : Prop :=
  ∀ y ∈ z.region, y.rational = noon → ∀ σ, Sees σ y →
    ∀ p, Safe (liftPt σ x) r p →
      ‖roam σ p f‖ ≤ Real.exp (n.factorial * (m y - s))

variable {x : μ → K} {r s t : ℝ} {z : Cell} {m : Pin} {n : ℕ} {f g : Poly μ}

lemma Glows.zero : Glows x r z m s n (0 : Poly μ) := by
  intro _ _ _ _ _ _ _; rw [map_zero,norm_zero]; exact (Real.exp_pos _).le

lemma Glows.neg (h : Glows x r z m s n f) : Glows x r z m s n (-f) := by
  intro y hy yn σ hσ p hp; rw [map_neg,norm_neg]; exact h y hy yn σ hσ p hp

lemma Glows.add (h : Glows x r z m s n f) (k : Glows x r z m s n g)
    (hn : 2 ≤ Real.exp (n.factorial * (s-t))) : Glows x r z m t n (f+g) := by
  intro y hy yn σ hσ p hp
  rw [map_add]
  refine (norm_add_le ..).trans ((add_le_add (h y hy yn σ hσ p hp) (k y hy yn σ hσ p hp)).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (le_of_eq (by ring))

variable {u : Ultrafilter ℕ}

def glow (hu : (u : Filter ℕ) ≤ atTop)
    (x : μ → K) (r : ℝ) (z : Cell) (m : Pin) (s : ℝ) : Word μ u where
  carrier := {b | ∀ t < s, b ∈ sheet u (fun n => {f | Glows x r z m t n f})}
  zero_mem' := fun _ _ => (mem_sheet (f:=0)).mpr (Eventually.of_forall fun _ => Glows.zero)
  neg_mem' := by
    intro b
    induction b using Germ.inductionOn with | _ f =>
    exact fun hf t ht => (mem_sheet (f:= -f)).mpr ((mem_sheet.mp (hf t ht)).mono fun _ => Glows.neg)
  add_mem' := by
    intro b c
    refine Germ.inductionOn₂ b c ?_
    intro f g hf hg t ht
    obtain ⟨q,hq,qs⟩ := exists_between ht
    apply (mem_sheet (f:=f+g)).mpr
    filter_upwards [mem_sheet.mp (hf q qs),mem_sheet.mp (hg q qs),
      (exp_late (sub_pos.mpr hq) 2).filter_mono hu] with n h k hn using Glows.add h k hn

lemma mem_glow {f : ℕ → Poly μ} {hu : (u : Filter ℕ) ≤ atTop} :
    (↑f : Raw μ u) ∈ glow hu x r z m s ↔
      ∀ t < s, ∀ᶠ n in u, Glows x r z m t n (f n) := Iff.rfl

variable {F : GField} {a : μ → ℝ}

lemma deck_shines (hu : (u : Filter ℕ) ≤ atTop) (hr : 0 < r)
    {i j : ℝ} (hs : s ≤ i+j) :
    highRow u x (fun _ => r) i ⊓ deck u F (tuck m z.stud j) a ≤ glow hu x r z m s := by
  intro b
  induction b using Germ.inductionOn with | _ f =>
  rintro ⟨hi,hj⟩
  rw [mem_glow]
  intro t ht
  let δ := (s-t)/2
  have dp : 0 < δ := half_pos (sub_pos.mpr ht)
  filter_upwards [mem_highRow.mp hi,(mem_bound hu).mp (deck_bound hj) δ dp,
    mem_rect.mp (deck_rect hj),(grid_exp 0 a dp).filter_mono hu]
    with n high bound box len
  intro y hy yn σ hσ p hp
  have size : ((f n).support.card : ℝ) ≤ Real.exp (n.factorial * δ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (rectAt_iff_grid.mp box))).trans len
  have cost : mass (f n) σ ≤ Real.exp (n.factorial * (m y-j + δ+δ)) := by
    calc
      _ ≤ ∑ _e ∈ (f n).support, cap n (tuck m z.stud j) δ y :=
        Finset.sum_le_sum (fun e _ => (hσ _).trans_le (bound y e))
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right size (cap_pos ..).le).trans ?_
        rw [cap,← Real.exp_add,← mul_add,speck_arch yn]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (fac_pos _).le
        change δ + (m y - max j 0 * z.stud y + δ*1) ≤ _
        rw [z.stud_mem hy]; linarith [le_max_left j 0]
  refine (ray_bound hr high cost hp).trans (Real.exp_le_exp.mpr ?_)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (by dsimp [δ]; linarith) (fac_pos _).le

lemma reads_glow (hu : (u : Filter ℕ) ≤ atTop) (hr : 0 < r)
    {d : Dial μ} (hd : Weighs x (fun _ => r) d) (hs : s < t) :
    (d.plus (.pin z.stud)).lit u F m a t ≤ glow hu x r z m s := by
  rw [Dial.lit_plus]
  refine blend_le_of hs (fun i j hij => ?_)
  rw [Dial.lit_pin z.stud_pos]
  exact (inf_le_inf_right _ (hd.read hu (sub_lt_iff_lt_add.mpr hij))).trans
    (deck_shines hu hr (by linarith))

lemma Cell.flat {z : Cell} {τ : Emb} (hτ : Sees τ z.face) {a : K}
    (ha : (Pin.log a).Through z.F) (σ : Emb) (hs : σ ∈ aboveCell z) :
    ‖σ a‖ = ‖τ a‖ := by
  by_cases n : a = 0
  · subst a; simp
  obtain ⟨y,hy,hσ⟩ := hs
  rw [hτ _,hσ _]
  have e := z.agree hy ha
  rw [Pin.log_apply, Pin.log_apply] at e
  exact Real.log_injOn_pos (y.abv.pos n) (z.face.abv.pos n) e

omit [Fintype μ] in
lemma bill_compare (t : Tw μ) {v w : Poly μ → ℝ} (h : ∀ g ∈ t, v g.f ≤ w g.f) :
    bill v t ≤ bill w t := by
  induction t using Multiset.induction_on with
  | empty => rw [bill_zero,bill_zero]
  | cons g t ih =>
    rw [bill_cons,bill_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h g (by simp)) (ratio_nonneg _))
      (ih (fun g hg => h g (by simp [hg])))

namespace Case

variable (C : Case μ) {ε : ℝ}
open MvPolynomial

/-- The estimate obtained near a center after applying the soft test. -/
def Shines (x : μ → K) (r ε : ℝ) (n : ℕ) (f : Poly μ) (y : PinPoint) : Prop :=
  y.rational = noon → ∀ σ, Sees σ y → ∀ p, Safe (liftPt σ x) r p →
    ‖roam σ p f‖ ≤ Real.exp (n.factorial * (C.p.1 y + bill (echo x r σ) C.t + ε))

lemma checks_cell (hx : ∀ i, Low (x i)) (hr : 0 < r) (hε : 0 < ε) (z : Cell)
    (hp : (C.p.1-C.m).Through z.F) (ht : ∀ g ∈ C.t, (Pin.log (eval x g.f)).Through z.F) :
    C.Checks (fun n f => ∀ y ∈ z.region, C.Shines x r ε n f y) := by
  by_cases hz : z.face.rational = noon
  case neg =>
    apply (C.checks_eventually (P:=fun _ => True) (Eventually.of_forall (by simp))).mono
    intro _ _ _ y hy yn; exact (hz ((z.rat hy).symm.trans yn)).elim
  obtain ⟨τ,hτ⟩ := arch_emb hz
  let v := duskRate x (aboveCell z) r τ
  obtain ⟨d,hd⟩ := Weighs.exists_dial x (show 0 ≤ fun _ : μ => r from fun _ => hr.le)
  apply C.checks_trial ⟨_, (pays_dusk hx (aboveCell z) hr.le τ).soft C.hu z hz
    Set.Subset.rfl hd (fun _ _ => duskRate_cap ..)⟩
  intro F f hf
  let t := -z.peak (C.p.1-C.m) - bill v C.t
  change (↑f : Raw μ C.u) ∈ (d.plus (.pin z.stud)).lit C.u F C.m C.a t at hf
  obtain ⟨s,ts,st⟩ := exists_between (show t-ε < t by linarith)
  filter_upwards [mem_glow.mp (reads_glow C.hu hr hd st hf) _ ts] with n ok
  intro y hy yn σ hσ p safe
  refine (ok y hy yn σ hσ p safe).trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_left _ (fac_pos _).le
  have b : bill v C.t ≤ bill (echo x r σ) C.t := by
    refine bill_compare _ (fun g hg => ?_)
    have flat := Cell.flat hτ (ht g hg)
    refine (duskRate_discount r flat).trans ?_
    rw [echo,echo,flat σ ⟨y,hy,hσ⟩]
  dsimp [t]
  rw [z.peak_eq hy hp,Voice.sub_apply]
  linarith

lemma checks_shine (hx : ∀ i, Low (x i)) (hr : 0 < r) (hε : 0 < ε) :
    C.Checks (fun n f => ∀ y, C.Shines x r ε n f y) := by
  classical
  obtain ⟨F,hF,hp,ht⟩ := (Pin.H.eventually_through.and
    ((C.p.1-C.m).eventually_through.and ((eventually_all_finset C.t.toFinset).mpr
      (fun g _ => (Pin.log (eval x g.f)).eventually_through)))).exists
  refine (checks_all (fun v : (Pin.H.down F).support =>
    C.checks_cell hx hr hε ⟨F,v.val⟩ hp
      (fun g hg => ht g (Multiset.mem_toFinset.mpr hg)))).mono ?_
  intro n f h y yn
  have mem : y.place F ∈ (Pin.H.down F).support := by
    rw [Finsupp.mem_support_iff,hF.down y,H_arch yn]
    exact one_ne_zero
  exact h ⟨_,mem⟩ y rfl yn

end Case

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
