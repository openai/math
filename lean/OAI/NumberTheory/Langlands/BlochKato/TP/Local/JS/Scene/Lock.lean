module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.ZeroLag

/-!
# Phase support and compatible lag lock
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Scene

open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  {I J : Gap p} {L : GField}

private lemma meet {L' : GField} (h : L ≤ L')
    {r t : L.G} {r' t' : L'.G} (ne : tag p L r t * tag p L' r' t' ≠ 0) :
    r = GField.res h r' ∧ t = GField.res h t' := by
  have zero {u : L.G} {v : L'.G} (no : u ≠ GField.res h v) :
      badge p L u ⊓ badge p L' v = ⊥ :=
    disjoint_iff.mp ((badge_disjoint p no).mono_right (badge_res p h v))
  rw [tag,tag,pane_mul,pane] at ne
  constructor
  · by_contra hr
    simp [zero hr] at ne
  · by_contra ht
    simp [zero ht] at ne

variable (runs : s.Runs) {C : ℝ} (hC : 0 < C) (cap : s.Capacity C)
  {e : Seam K} (he : s.zone e)
include runs hC cap he

lemma support (no : ∀ i, ¬Could s.l s.h I J i) : s.Gone (band I J) e := by
  obtain ⟨f,L,_,_,cy,q,prep⟩ := prepare (base p) ⊥ (s.separate I J) s.b s.fee hC.le Nat.one_pos
  rw [← one_mul (band I J)]
  refine gone_band runs cap q cy prep he (one_pow _) ?_
  intro _ _ _ _ _ _ _ _ _ _ i hc
  exact (no i hc).elim

lemma lock {i : ℤ} (align : Aligned s.l s.h I J i)
    (r t : L.G) (g : Gp p) (hue : e.MonoHue L (label p L r t g))
    {f : ℕ} (q : 4 ≤ p^f) (cy : GField.cyclo (p^f-1) ≤ L)
    {d} (hd : s.wrap d) {S} (ht : 0 ≤ S) :
    Locked (s.run he d ht) (token I J L r t) g i f := by
  intro c hc
  have q1 : 1 < p^f := by omega
  have hf : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; simp at q1)
  obtain ⟨f',L',dvd,le,cy',q',prep⟩ :=
    prepare (base p) L (s.separate I J) s.b s.fee hC.le hf
  have hc' := fixed_extend hc dvd
  have per : (diff g i c * tag p L r t)^(p^f') = diff g i c * tag p L r t := by
    have id : IsIdempotentElem (tag p L r t) := pane_idem ..
    rw [mul_pow,diff_fixed _ _ hc',← (show (p^f'-1)+1=p^f' by omega),id.pow_succ_eq]
  rw [token,mul_comm (band I J),← mul_assoc]
  refine gone_band runs cap q' cy' prep he per ?_ he hd ht
  intro r' t' g' e' nn sub ne hue' n tok j good lock
  rcases eq_or_ne (tag p L r t * tag p L' r' t') 0 with eq|hn
  · rw [← tok,token,mul_comm (band I J), mul_assoc,
      mul_assoc (tag p L' r' t'), ← mul_assoc (tag p L r t),eq,zero_mul,mul_zero]
  obtain ⟨rfl,rfl⟩ := meet le hn
  have eq := (hue.subedge nn sub).eq (hue'.res le) ne
  rw [res_label,label,label] at eq
  have cast := (Lift.constant (base p) q1 cy hc).cast_eq
    (mul_left_cancel (mul_right_cancel eq)) q1 hc
  have zero : diff g i c * n = 0 := by
    rw [← align _ good,diff,cast]
    exact lock c hc'
  rw [mul_comm (diff ..),mul_assoc,zero,mul_zero]

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
