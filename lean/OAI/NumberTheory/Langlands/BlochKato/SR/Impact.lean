module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Soft
import OAI.NumberTheory.Langlands.Concave.ConcaveSame
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.Moreau
import OAI.NumberTheory.Langlands.UltraRealization.RecoveryMetric

/-!
# Filling all vacancies

This is our reserve-axis test in the core limit. With α the vanishing
weight, the horizontal energy h changes by J/α and still has
reserve ≥ 0. The limit J is Lipschitz and concave, increases along
opposite proximal moves, and controls the mixed envelope (later).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Cal
variable {κ : Type} {E : κ → Type} {I : Type}
variable {U : UFrame I} {G : I → Grove E}
variable {Z : Crown U G} {a b c : Rack E}
variable {C : ℝ} {α : I → ℝ}

structure Impact (Z : Crown U G) (a : Rack E) where
  d : ∀ i, DegreePair ((G i).X a)
  J : ∀ i, (G i).X a → ℝ
  f : Z.g.X a → ℝ

namespace Impact

def quiet (Z : Crown U G) (a : Rack E) : Impact Z a where
  d i := (G i).d a
  J _ := 0
  f := 0

structure Good (m : Impact Z a) (C : ℝ) (α : I → ℝ) (L : ℝ) : Prop
    extends Platform Z C where
  tiny : Tiny U α
  tap : ∀ᶠ i in U.f, Tap ((G i).d a).h (m.d i).h ((G i).o a) (α i) (m.J i) L
  same : ∀ᶠ i in U.f, (m.d i).v.Same ((G i).d a).v
  reserve : ∀ᶠ i in U.f, (m.d i).HasReserve 0
  tends {x u} : Z.Sees u x → Tendsto (fun i => m.J i (u i)) U.f (𝓝 (m.f x))

lemma quiet_good (h : Platform Z C) (t : Tiny U α) (a) : (quiet Z a).Good C α 0 where
  toPlatform := h
  tiny := t
  tap := t.pos.mono fun _ => Tap.self _ _
  same := Eventually.of_forall fun _ => .refl _
  reserve := h.cap.mono fun _ c => c.reserve _
  tends _ := tendsto_const_nhds

namespace Good

variable {m : Impact Z a} {L : ℝ}
variable {x y : Z.g.X a} {u v : ∀ i, (G i).X a}

lemma lip (h : m.Good C α L) (x y) : m.f y - m.f x ≤ L * dist x y := by
  apply le_of_tendsto_of_tendsto
    ((h.tends (Z.sees_rep y)).sub (h.tends (Z.sees_rep x))) ((Z.tends _ x y).const_mul L)
  exact h.tap.mono fun _ p => p.lip ..

lemma mem (h : m.Good C α L) (s : Soft Z α u x) :
    ∀ᶠ i in U.f, u i ∈ (m.d i).h.dom := by
  filter_upwards [s.mem,h.tap] with i hi p
  rwa [p.dom]

lemma value (h : m.Good C α L) (s : Soft Z α u x) :
    Tendsto (fun i => α i * (m.d i).h (u i)) U.f (𝓝 (m.f x)) := by
  have := s.tends.add (h.tends s.sees)
  rw [zero_add] at this
  apply this.congr'
  filter_upwards [s.mem,h.tap] with i hi p
  exact (p.hit _ hi).symm

variable [U.CI]

lemma gain_v (h : m.Good C α L) (x) {r} (hr : 0 < r) :
    m.f x ≤ m.f ((Z.g.d a).v.prox r x) := by
  obtain ⟨u,s⟩ := h.soft h.tiny x
  apply le_of_tendsto_of_tendsto (h.value s) (h.value (h.soft_v h.tiny s hr))
  filter_upwards [h.reserve,h.same,h.mem s,h.tiny.pos] with i p q mem hi
  rw [←q.prox]
  exact mul_le_mul_of_nonneg_left (by simpa using (p.h_gain hr mem).2) hi.le

lemma concave (h : m.Good C α L) (x y t) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)*m.f x + t*m.f y ≤ m.f (interp x y t) := by
  obtain ⟨u,s⟩ := h.soft h.tiny x
  obtain ⟨v,r⟩ := h.soft h.tiny y
  have z := s.sees.interp r.sees ht ht'
  have up := (h.cost h.tiny z).add (h.tends z)
  rw [zero_add] at up
  apply le_of_tendsto_of_tendsto
    (((h.value s).const_mul (1-t)).add ((h.value r).const_mul t)) up
  filter_upwards [h.tap,h.cap,h.mem s,h.mem r] with i p c hu hv
  have mw := (m.d i).h.concave.1 hu hv ht ht'
  rw [p.dom] at mw
  have hi := p.pos
  have hh := c.upper _ false mw
  rw [side] at hh
  linear_combination α i * (m.d i).h.concave.2 hu hv ht ht' + p.hit _ mw +
    α i * hh

/-- Horizontal envelope at a saturated step. -/
lemma hprox (h : m.Good C α L) (s : Z.Sees u x)
    (d : dist x y ^ 2 = L^2) (gain : m.f y - m.f x = L^2) :
    Tendsto (fun i => α i * (m.d i).h.M (α i) (u i)) U.f (𝓝 (m.f x + L^2/2)) ∧
    Z.Sees (fun i => (m.d i).h.prox (α i) (u i)) y := by
  obtain ⟨v,t⟩ := h.soft h.tiny y
  have lim := (((h.tiny.tends.mul_const C).add_const L).pow 2).div_const 2
  have up := ((h.cost h.tiny s).add (h.tends s)).add lim
  rw [zero_mul,zero_add,zero_add] at up
  have lo := (h.value t).sub (((s.dist_tends t.sees).pow 2).div_const 2)
  rw [d,show m.f y - L^2/2 = m.f x + L^2/2 by linarith] at lo
  have val : Tendsto (fun i => α i * (m.d i).h.M (α i) (u i)) U.f (𝓝 (m.f x + L^2/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
    · filter_upwards [h.tiny.pos,h.mem t] with i hi mi
      linear_combination DegreePair.weighted_gap _ hi (u i) mi +
        sq_nonneg (dist ((m.d i).h.prox (α i) (u i)) (v i)) / 2
    · filter_upwards [h.tap,h.cap] with i p c
      exact p.up (c.roof h.nn a false) _
  refine ⟨val,t.sees.of_close ?_⟩
  have b := ((val.sub lo).const_mul 2).sqrt
  rw [sub_self,mul_zero,Real.sqrt_zero] at b
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ b
  filter_upwards [h.tiny.pos,h.mem t] with i hi mi
  apply Real.le_sqrt_of_sq_le
  linear_combination 2*DegreePair.weighted_gap _ hi (u i) mi

lemma asymptotics (h : m.Good C α L) (s : Z.Sees u x)
    (d : dist x y ^ 2 = L^2) (gain : m.f y - m.f x = L^2) {r} (hr : 0 < r)
    (eq : (Z.g.d a).v.M r x = (Z.g.d a).v.M r y) :
    Tendsto (fun i => (m.d i).surplus (α i) r (u i)) U.f (𝓝 0) ∧
    Tendsto (fun i => ((m.d i).mix (α i) r).M 1 (u i)) U.f
      (𝓝 (m.f x + L^2/2 + r * (Z.g.d a).v.M r y)) := by
  obtain ⟨hor,p⟩ := h.hprox s d gain
  have vs := h.tendsto_M s true hr
  have vp := h.tendsto_M p true hr
  simp only [side] at vs vp
  rw [eq] at vs
  have su : Tendsto (fun i => (m.d i).surplus (α i) r (u i)) U.f (𝓝 0) := by
    have b := (vp.sub vs).const_mul r
    rw [sub_self,mul_zero] at b
    apply squeeze_zero' _ _ b
    · filter_upwards [h.reserve,h.tiny.pos] with i q hi
      simpa only [mul_zero] using q hi hr (u i)
    · filter_upwards [h.same,h.tiny.pos] with i q hi
      rw [←q.M,←q.M]
      exact surplus_hi _ hi hr _
  refine ⟨su,?_⟩
  have val := (su.add hor).add (vs.const_mul r)
  rw [zero_add] at val
  apply val.congr'
  filter_upwards [h.same] with i q
  rw [←q.M,DegreePair.surplus]; ring

lemma fee_line (h : m.Good C α L) (l : ℝ → Z.g.X a) {r} (hr : 0 < r)
    (d : ∀ s t, dist (l s) (l t) ^ 2 = (s-t)^2)
    (gain : ∀ s t, m.f (l t) - m.f (l s) = L*(s-t))
    (eq : ∀ s t, (Z.g.d a).v.M r (l s) = (Z.g.d a).v.M r (l t))
    (fd : ∀ s t, dist (l s) ((Z.g.d a).v.prox r (l t)) ^ 2 =
      dist (l t) ((Z.g.d a).v.prox r (l t)) ^ 2 + (s-t)^2)
    (fg : ∀ t, m.f ((Z.g.d a).v.prox r (l t)) = m.f (l t))
    (s t) (hu : Z.Sees u (l (s+L))) (hv : Soft Z α v (l t)) :
    Tendsto (fun i => fee (m.d i) 0 (α i) r (u i) (((G i).d a).v.prox r (v i)))
      U.f (𝓝 ((s-t)^2/2)) := by
  obtain ⟨su,mix⟩ := h.asymptotics hu (by rw [d]; ring) (by rw [gain]; ring)
    hr (eq _ s)
  have w := h.soft_v h.tiny hv hr
  have lim := ((mix.sub ((h.value w).add (h.val_v hv.sees hr))).add
    (((hu.dist_tends w.sees).pow 2).div_const 2)).add su
  rw [fg t,fd (s+L) t,eq s t,add_zero] at lim
  refine (lim.congr' ?_).mono_right (le_of_eq (congrArg nhds ?_))
  · filter_upwards [h.same,h.tiny.pos] with i q hi
    rw [fee,(m.d i).mix_apply hi hr,mul_zero,sub_zero,
      ←q.symm.2 (((G i).d a).v.prox_mem hr _)]
  · linear_combination -(gain (s+L) t)

end Good
end Impact
end OAI.NumberTheory.Langlands.BlochKato.SR
