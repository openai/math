module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Lab
public import OAI.NumberTheory.Langlands.Profile.Crossing
import OAI.NumberTheory.Langlands.Profile.Mass

/-! An auxiliary-chip extension for probes of packet overlaps. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory TimeGroup _root_.Topology
open Street Profile

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [SecondCountableTopology K]
    {S : Site K} {I : Type} [Fintype I]

def Light.mass (F : Light K) := F.pr.mass

def Site.query (S : Site K) (i j : I) (F G : Light K) :=
  ∫ z, F.pr.crossing G.pr z ∂S.measure i j

/-- Add an auxiliary chip of width v. Packets need only lights of mass at most v. -/
structure Torch (L : Lab S I) (w : Shape I) (v : ℝ) where
  extLab : Lab S I
  up : BoundedLatticeHom (L.B.b w).L (extLab.B.b w).L
  pre_up (i j F x) :
    up (((L.test i j F).act w).pre x) = ((extLab.test i j F).act w).pre (up x)
  packet (i : I) (F : Light K) : (extLab.B.b w).L
  zero (i) : packet i 0 = ⊥
  compl (i F) (h : F.mass ≤ v) : ∃ c, IsCompl (packet i F) c
  mono (i F G) (le : F ≤ G) (h : G.mass ≤ v) : packet i F ≤ packet i G
  probe (i F) (h : F.mass ≤ v) (x) :
    rk (packet i F ⊓ up x) = F.mass / v * rk x
  distrib (i F) (h : F.mass ≤ v) (x y) :
    packet i F ⊓ up (x ⊔ y) = (packet i F ⊓ up x) ⊔ (packet i F ⊓ up y)
  beam (i j A B F) (ha : A.mass ≤ v) (hb : B.mass ≤ v)
      (hf : i = j → F.Away) (hs : A.Clears B F) :
    packet i A ⊓ (extLab.test i j F).ker w ≤ packet j B
  power (i j) (A F : Light K) (hf : A.mass + F.mass ≤ v)
      (hd : i = j → Disjoint (tsupport A) (tsupport F)) :
    rk (packet i A ⊓ packet j F) ≤ w.vol / w i * (S.query i j A F / v)

namespace Torch

private lemma staircase {X : Type*} [Lattice X] [BoundedOrder X] [Ranked X] {n : ℕ}
    {x f : X} (B H : ℕ → X)
    (hb : B 0 = ⊥) (he : H n = ⊥)
    (bm : ∀ k, k < n → B k ≤ B (k+1)) (hm : ∀ k, k < n → H (k+1) ≤ H k)
    (h : ∀ k, k ≤ n → x ≤ B k ⊔ H k)
    (e : ∀ k, k < n → B (k+1) ⊓ H k ≤ f) :
    x ≤ f := by
  have every (k) (hk : k ≤ n) : x ≤ (B k ⊓ f) ⊔ H k := by
    induction k with
    | zero => simpa [hb] using h 0 hk
    | succ k ih =>
      have le : B k ⊓ f ≤ B (k+1) := inf_le_left.trans (bm k hk)
      refine (le_inf (ih (by omega)) (h (k+1) hk)).trans ?_
      rw [sup_inf_assoc_of_le _ (le.trans le_sup_left), ← inf_sup_assoc_of_le _ (hm k hk),
        ← sup_assoc, inf_comm (H k)]
      exact sup_le_sup (sup_le (le_inf le inf_le_right) (le_inf inf_le_left (e k hk))) le_rfl
  exact ((every n le_rfl).trans (sup_le inf_le_right (he.le.trans bot_le)))

private lemma pre_split {X : Type*} [Lattice X] [BoundedOrder X] [Ranked X]
    (T : LocalLaw.RMap X) (b) (h : ∃ c, IsCompl b c) :
    T.pre b ≤ b ⊔ T.pre ⊥ := by
  obtain ⟨c,hc⟩ := h
  have hc' : c ⊓ T.pre b ≤ T.pre ⊥ := by
    rw [← hc.symm.inf_eq_bot,T.pre_inf]
    exact inf_le_inf (T.le_pre _) le_rfl
  refine (le_inf (le_top.trans hc.sup_eq_top.ge) le_rfl).trans ?_
  rw [sup_inf_assoc_of_le _ (T.le_pre _)]
  exact sup_le_sup_left hc' _

variable {w : Shape I} {v : ℝ} {L : Lab S I} (T : Torch L w v)
    {i j k : I} {P Q R A F : Light K} {n : ℕ}

lemma ker_up (i j R) :
    T.up ((L.test i j R).ker w) = (T.extLab.test i j R).ker w := by
  rw [Action.ker, T.pre_up, map_bot]; rfl

lemma prod_up (i j k P Q) :
    T.up ((L.test i j P * L.test j k Q).ker w) =
      (T.extLab.test i j P * T.extLab.test j k Q).ker w := by
  rw [Action.ker, Action.mul_act, LocalLaw.RMap.mul_pre, T.pre_up,T.pre_up,map_bot]
  rfl

omit [CompactSpace K] [SecondCountableTopology K] in
private lemma ker_step (hq : j = k → Q.Away) (l : ℕ) :
    (L.test j k (l • Q)).ker w ≤ (L.test j k ((l+1) • Q)).ker w := by
  change (L.test _ _ _).kerMark.val w ≤ (L.test _ _ _).kerMark.val w
  rw [succ_nsmul, L.test_add (fun e => (hq e).nsmul l) hq]
  exact ((L.test j k Q).act w).le_pre _

include T in
lemma query_bound
    (hp : i = j → P.Away) (hq : j = k → Q.Away) (hr : i = k → R.Away)
    (ha : 0 < A.mass) (hv : A.mass + F.mass ≤ v)
    (hd : i = k → Disjoint (tsupport A) (tsupport F)) (hr' : A.Clears F R)
    (B : ℕ → Light K) (hm : Monotone B) (hz : B 0 = 0) (hfit : (B n).mass ≤ v)
    (hs : ∀ l, l ≤ n → A.Clears (B l) (l • P))
    (he : ∀ l, l < n → (B (l+1)).Clears F ((n-l) • Q))
    {x : (L.B.b w).L} (hx : ∀ l, l ≤ n →
      x ≤ (L.test i j (l • P) * L.test j k ((n-l) • Q)).ker w) :
    rk (x ⊔ (L.test i k R).ker w) ≤ w.vol / w i * (S.query i k A F / A.mass) := by
  have vA : A.mass ≤ v := (le_add_of_nonneg_right F.pr.mass_nonneg).trans hv
  have vF : F.mass ≤ v := (le_add_of_nonneg_left ha.le).trans hv
  have fit (l) (hl : l ≤ n) : (B l).mass ≤ v := (mass_le_mass (hm hl)).trans hfit
  have step : T.packet i A ⊓ T.up x ≤ T.packet k F := by
    refine staircase (n := n) (fun l => T.packet j (B l))
      (fun l => (T.extLab.test j k ((n-l) • Q)).ker w) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hz,T.zero]
    · rw [Nat.sub_self,zero_smul]
      exact congrArg (·.val w) (T.extLab.test_zero j k)
    · exact fun l hl => T.mono j _ _ (hm (by omega)) (fit _ hl)
    · intro l hl
      rw [show n-l = (n-(l+1))+1 by omega]
      exact ker_step hq _
    · intro l hl
      let q := (T.extLab.test j k ((n-l) • Q)).act w
      refine (((q.gc _ _).mp ?_).trans (pre_split q _ (T.compl j _ (fit _ hl))))
      refine le_trans (le_inf ((q.img_le _).trans inf_le_left) ?_)
        (T.beam i j A _ _ vA (fit l hl) (fun e => (hp e).nsmul _) (hs l hl))
      apply (q.gc _ _).mpr
      refine inf_le_right.trans ?_
      rw [Action.ker,show q.pre _ = T.up ((L.test i j (l • P) * L.test j k ((n-l) • Q)).ker w)
        from (T.prod_up ..).symm]
      exact OrderHomClass.mono T.up (hx l hl)
    · exact fun l hl => T.beam j k _ _ _ (fit _ hl) vF (fun e => (hq e).nsmul _) (he l hl)
  have incl : T.packet i A ⊓ T.up (x ⊔ (L.test i k R).ker w) ≤ T.packet i A ⊓ T.packet k F := by
    refine le_inf inf_le_left ?_
    rw [T.distrib _ _ vA,T.ker_up]
    exact sup_le step (T.beam i k _ _ _ vA vF hr hr')
  refine le_of_mul_le_mul_left ?_ (div_pos ha (ha.trans_le vA))
  rw [← T.probe i A vA]
  refine (rk_mono incl).trans ((T.power i k A F hv hd).trans_eq ?_)
  field_simp
end Torch

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
