module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Loom
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Passing tape laws

For a bundle transport satisfying the Loom axioms. Sharpness requires
uniformity in the input: losses witnessed on windows of fixed duration.
Saturation separate (automatic when transporting by exact operations).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open scoped Ac

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {A B : Bundles R} {A' B' : S.Bundle} {L : ℝ}
  {t : ∀ i, ETape (P i) L} {s : ETape Q L}

def SharpUniform (t : ∀ i, ETape (P i) L) : Prop :=
  ∀ p B {u w}, u ≤ w → ∀ ε : ℝ, 0 < ε → ∃ a b, a ≤ b ∧ ∀ i,
    ((t i).S B u).deg - ((t i).S B w).deg <
      ((P i).place p).kerDeg a b ((t i).radS p B u w) + ε

namespace Loom

lemma send_congr {x : M.ticket A A'} {y : M.ticket B B'} {f g : Arr A B} (h : ∀ i, f i = g i) :
    M.send x y f = M.send x y g := congrArg _ (funext h)

lemma loc_congr {p a b} {x : M.ticket A A'} {y : M.ticket B B'}
    {f g : Loc P M.lens p a b A B} (h : ∀ i, f i = g i) :
    M.loc p a b x y f = M.loc p a b x y g := congrArg _ (funext h)

lemma Laws.kerDeg (h : M.Laws) (p) {a b} (x : M.ticket A A') (y : M.ticket B B')
    (f : Arr A B) (hab : a ≤ b) :
    M.mix.has (fun i => ((P i).place p).kerDeg (M.lens.time a) (M.lens.time b) (f i))
      ((Q.place p).kerDeg a b (M.send x y f) * M.lens.k) := by
  change M.mix.has _ (S.deg ((Q.reduce _ _ _).map _).ker.obj * _)
  rw [h.reduce p x y f hab]
  exact h.ker p x y _ hab

lemma Laws.sharp (h : M.Laws) (p) (x : M.ticket A A') (y : M.ticket B B') (f : Arr A B)
    (hf : ∀ i, ((R i).η.map (f i)).IsIso)
    (hk : ∀ ε : ℝ, 0 < ε → ∃ a b, a ≤ b ∧ ∀ i,
      (B i).deg - (A i).deg < ((P i).place p).kerDeg a b (f i) + ε) :
    (Q.place p).Sharp (M.send x y f) := by
  refine ⟨h.gen x y f hf, ?_⟩
  intro ε he
  let d := (ε * M.lens.k) / (M.mix.mass + 1)
  have hm : 0 < M.mix.mass + 1 := add_pos_of_nonneg_of_pos M.mix.nonneg one_pos
  have hd : 0 < d := div_pos (mul_pos he M.lens.kpos) hm
  obtain ⟨a, b, hab, hk⟩ := hk d hd
  obtain ⟨a, rfl⟩ := M.lens.time_surj a
  obtain ⟨b, rfl⟩ := M.lens.time_surj b
  rw [M.lens.time_eq, M.lens.time_eq, mul_le_mul_iff_right₀ M.lens.kpos] at hab
  refine ⟨a, b, hab, (mul_lt_mul_iff_left₀ M.lens.kpos).mp ?_⟩
  rw [sub_mul, add_mul]
  refine lt_of_le_of_lt (((h.deg y).sub (h.deg x)).le'
    ((h.kerDeg p x y f hab).add (M.mix.const d)) (fun i => (hk i).le)) ?_
  gcongr 1
  have : (M.mix.mass + 1) * d = ε * M.lens.k := mul_div_cancel₀ _ hm.ne'
  linarith only [this, hd]

namespace Route

variable (e : M.Route t s) (h : M.Laws)

include e h

lemma cheap {c} (hc : ∀ i, (t i).Cheap c) : s.Cheap c := by
  intro B w
  apply (mul_le_mul_iff_left₀ M.lens.kpos).mp
  rw [neg_mul]
  refine (h.deg (e.slot B w)).neg.le' (((e.mult.mul _).mul _).mul _) fun i => ?_
  refine (hc i (M.lens.box B) (M.lens.width w)).trans ?_
  rw [M.lens.moment, M.lens.age, M.lens.band_box, M.lens.len, M.lens.width_eq,
    M.lens.width_eq]
  exact le_of_eq (by ring)

variable (ht : ∀ i, (t i).Laws)

include ht

private lemma period {p v x y g} (hg : 0 < g) {w a b} (hv : FBand.Partition v x y)
    (hy : y - x = logPrime p) (hw : w = g * logPrime p) (hab : a ≤ b) :
    v.sup (fun I ↦ ((Q.reduce p a b).map (s.ev ⟨I,g,hg⟩ w)).range) = ⊤ := by
  classical
  have hwp : 0 ≤ w := hw ▸ (mul_pos hg (logPrime_pos _)).le
  simp only [e.ev _ hwp, h.reduce p _ _ _ hab]
  refine h.span v p (fun I => e.slot ⟨I,g,hg⟩ w) (e.tape hwp) _ hab fun i => ?_
  have hgp : 0 < M.lens.width g := by simpa using M.lens.width_lt hg
  have hw' : M.lens.width w = M.lens.width g * logPrime p := by
    simp [M.lens.width_eq, hw, mul_assoc]
  have hp := (ht i).period hgp (M.lens.partition hv) (by simpa using hy) hw'
    (M.lens.time_mono hab)
  rw [Finset.sup_image] at hp
  exact hp

theorem laws [Nonempty ι] (hp : 0 < s.mult) (hs : SharpUniform t)
    (hc : ∃ c, ∀ i, (t i).Cheap c)
    (res_sat : ∀ {B C} (w), C ≤ B → (s.res B C w).SatMono)
    (ev_sat : ∀ {B : Box L} {w}, B.mass < w → (s.ev B w).SatMono) :
    s.Laws where
  mult_pos := hp
  neutral hw := h.neutral (e.tape hw) fun i => (ht i).neutral (M.lens.width_nonneg hw)
  rank {w} hw := (h.rank (e.tape hw)).eq' (e.mult.mul w) fun i => by
    rw [(ht i).rank (M.lens.width_nonneg hw), M.lens.width_eq, mul_assoc]
  pos := (ht (Classical.ofNonempty)).pos
  short := (ht (Classical.ofNonempty)).short
  rankS B w := (h.rank (e.slot B w)).eq' (e.mult.mul _) fun i => by
    rw [(ht i).rankS, M.lens.mass, M.lens.width_eq, mul_assoc]
  price := hc.imp fun _ => e.cheap h
  period hg := e.period h ht hg
  res_sat := res_sat
  ev_sat := ev_sat
  res_self B w := by
    rw [e.res, ← h.aid (e.slot B w)]
    exact send_congr fun i => (ht i).res_self ..
  res_res w h₁ h₂ := by
    simp only [e.res, h.seq]
    exact send_congr fun i => (ht i).res_res _ (M.lens.box_mono h₁) (M.lens.box_mono h₂)
  res_ev hb hw := by
    simp only [e.res, e.ev _ hw, h.seq]
    exact send_congr fun i => (ht i).res_ev (M.lens.box_mono hb) (M.lens.width_nonneg hw)
  radT_self p {u} hu := by
    rw [e.radT p hu hu, ← h.aid (e.tape hu)]
    exact send_congr fun i => (ht i).radT_self p (M.lens.width_nonneg hu)
  radT_trans p {u v w} hu h₁ h₂ := by
    have hv := hu.trans h₁
    have hw := hv.trans h₂
    rw [e.radT p hv hw, e.radT p hu hv, e.radT p hu hw, h.seq]
    exact send_congr fun i => (ht i).radT_trans p (M.lens.width_nonneg hu)
      (M.lens.width_mono h₁) (M.lens.width_mono h₂)
  radT_comm p q {u v v' w} hu h₁ h₂ hw' := by
    have hv := hu.trans h₁
    have hv' := hu.trans h₂
    have hw : 0 ≤ w := by linarith only [hv', h₁, hw']
    rw [e.radT q hv hw, e.radT p hu hv, e.radT p hv' hw, e.radT q hu hv', h.seq, h.seq]
    exact send_congr fun i => (ht i).radT_comm p q (M.lens.width_nonneg hu)
      (M.lens.width_mono h₁) (M.lens.width_mono h₂) (by simp [← M.lens.width_sub, hw'])
  radS_self p B u := by
    rw [e.radS, ← h.aid (e.slot B u)]
    exact send_congr fun i => (ht i).radS_self p _ _
  radS_trans p B {u v w} h₁ h₂ := by
    simp only [e.radS, h.seq]
    exact send_congr fun i =>
      (ht i).radS_trans p _ (M.lens.width_mono h₁) (M.lens.width_mono h₂)
  radS_comm p q B {u v v' w} h₁ h₂ hw := by
    simp only [e.radS, h.seq]
    exact send_congr fun i => (ht i).radS_comm p q _
      (M.lens.width_mono h₁) (M.lens.width_mono h₂) (by simp [← M.lens.width_sub, hw])
  res_radS p {B C u w} hb hw := by
    simp only [e.res, e.radS, h.seq]
    exact send_congr fun i => (ht i).res_radS p (M.lens.box_mono hb) (M.lens.width_mono hw)
  ev_radT p B {u w} hu huw := by
    have hw := hu.trans huw
    rw [e.ev B hw, e.ev B hu, e.radT p hu hw, e.radS, h.seq, h.seq]
    exact send_congr fun i => (ht i).ev_radT p _ (M.lens.width_nonneg hu) (M.lens.width_mono huw)
  twoPrime {p q u v w} hn hu hv huv := by
    have hw : 0 ≤ w := huv ▸ add_nonneg hu hv
    rw [e.radT p hu hw, e.radT q hv hw]
    exact h.pair _ _ _ _ _ fun i => (ht i).twoPrime hn (M.lens.width_nonneg hu)
      (M.lens.width_nonneg hv) (by rw [← M.lens.width_add, huv])
  sharp p B {u w} hw := by
    rw [e.radS]
    exact h.sharp p _ _ _ (fun i => ((ht i).sharp p _ (M.lens.width_mono hw)).generic)
      (hs p _ (M.lens.width_mono hw))
  lower p B {u w} hw := by
    intro a b hab hd
    change (Q.reduce p a b).map _ = _
    rw [e.radS, h.reduce p _ _ _ hab, ← h.zero p (e.slot B w) (e.slot B u) hab]
    refine loc_congr fun i => (ht i).lower p _ (M.lens.width_mono hw) (M.lens.time_mono hab) ?_
    rw [← M.lens.width_sub, M.lens.lowerDepth, M.lens.time_eq, M.lens.time_eq, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hd M.lens.kpos.le
  cross_ev hx hw := by
    simp only [e.cross _ _ _ _ hx.le, e.ev _ hw, h.reduce _ _ _ _ hx.le,
      h.loc_seq _ _ _ _ _ _ hx.le]
    exact loc_congr fun i => (ht i).cross_ev (M.lens.cross hx) (M.lens.width_nonneg hw)
  cross_radS {p} q {j B C u w a b} hx hw := by
    simp only [e.cross _ _ _ _ hx.le, e.radS, h.reduce _ _ _ _ hx.le,
      h.loc_seq _ _ _ _ _ _ hx.le]
    exact loc_congr fun i => (ht i).cross_radS q (M.lens.cross hx) (M.lens.width_mono hw)

theorem laws_of_sat [Nonempty ι] (hsa : M.Sat)
    (hp : 0 < s.mult) (hs : SharpUniform t) (hc : ∃ c, ∀ i, (t i).Cheap c) :
    s.Laws := by
  apply e.laws h ht hp hs hc
  · intro B C w hb
    rw [e.res]
    exact hsa _ _ _ fun i => (ht i).res_sat _ (M.lens.box_mono hb)
  · intro B w hw
    rw [e.ev B (B.mass_pos.trans hw).le]
    exact hsa _ _ _ fun i => (ht i).ev_sat (by rw [M.lens.mass]; exact M.lens.width_lt hw)

end Route

end Loom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
