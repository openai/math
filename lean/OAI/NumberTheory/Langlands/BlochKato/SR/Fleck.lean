module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Echo
public import OAI.NumberTheory.Langlands.BlochKato.SR.Torch
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.Moreau

/-!
# Compact pitch test, SR §30

For vanishing discrepancy between the joint ray and the axis analysis
on a hot line, the rough argument fails (especially at bounded pitch).
Instead, the sharp surplus and test gap estimates give squared-length
control on that line, enough by subdivision.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open Cal
variable {κ : Type} {E : κ → Type} {I : Type}
variable {U : UFrame I} {G : I → Grove E}
variable {Z : Crown U G} {a b c : Rack E}
variable {C : ℝ} {α : I → ℝ}

lemma Whispers.quiet {X : Type} [MetricSpace X] {w : X → X → ℝ} {K}
    (h : Whispers w K) (l : ℝ → X) (p : ℝ)
    (e : ∀ s t, w (l s) (l t) ≤ p * (s-t)^2)
    (s t) : w (l s) (l t) = 0 := by
  have b (n : ℕ) (s t) : (2:ℝ)^n * w (l s) (l t) ≤ p * (s-t)^2 := by
    induction n generalizing s t with
    | zero => simpa using e s t
    | succ n ih =>
        rw [pow_succ]
        linear_combination 2^n*2*h.tri (l s) (l ((s+t)/2)) (l t) +
          2*ih s ((s+t)/2) + 2*ih ((s+t)/2) t
  refine le_antisymm ?_ (h.nonneg ..)
  by_contra! pos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p*(s-t)^2/w (l s) (l t))
    (show (1:ℝ)<2 by norm_num)
  exact (b n s t).not_gt ((div_lt_iff₀ pos).mp hn)

lemma Whispers.tends {X : Type} [MetricSpace X] {w : X → X → ℝ} {K}
    (h : Whispers w K) {f g : ℝ → X} {x y}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (hg : Tendsto g (𝓝[>] 0) (𝓝 y))
    (e : ∀ r, 0 < r → w (f r) (g r) = 0) :
    w x y = 0 := by
  apply tendsto_nhds_unique ((h.continuous.tendsto (x,y)).comp (hf.prodMk_nhds hg))
  exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun r hr => (e r hr).symm)

namespace Audible
variable [U.CI]
variable {m : Impact Z a} {w : ∀ i, (G i).X a → (G i).X a → ℝ}

lemma on_line (au : Audible U w)
    (h : m.Good C α 1)
    (listen : ∀ r, 0 < r → ∃ p, ∀ᶠ i in U.f,
      Listens (w i) ((G i).d a) (m.d i) 0 (α i) r p)
    (l : ℝ → Z.g.X a)
    (d : ∀ s t, dist (l s) (l t) ^ 2 = (s-t)^2)
    (gain : ∀ s t, m.f (l t) - m.f (l s) = 1*(s-t))
    (eq : ∀ r, 0 < r → ∀ s t, (Z.g.d a).v.M r (l s) = (Z.g.d a).v.M r (l t))
    (fd : ∀ r, 0 < r → ∀ s t, dist (l s) ((Z.g.d a).v.prox r (l t)) ^ 2 =
      dist (l t) ((Z.g.d a).v.prox r (l t)) ^ 2 + (s-t)^2)
    (s t) :
    echo Z w (l s) (l t) = 0 := by
  let q := Impact.quiet Z a
  have k : q.Good C α 0 := Impact.quiet_good h.toPlatform h.tiny a
  let f r x := (Z.g.d a).v.prox r (l x)
  obtain ⟨_,wh⟩ := au.whispers Z
  have ht (x) : Tendsto (fun r => f r x) (𝓝[>] 0) (𝓝 (l x)) :=
    (Z.g.d a).v.tendsto_prox_zero_of_closure
      (closure_mono (s := (Z.g.d a).dom) (fun _ h => h.2) (h.dense a (l x)))
  apply wh.tends (ht s) (ht t)
  intro r hr
  obtain ⟨p,lp⟩ := listen r hr
  have lip (x y) : |-m.f x - -m.f y| ≤ 1 * dist x y := by
    rw [abs_le]
    have := h.lip y x; rw [dist_comm] at this
    constructor <;> linarith [h.lip x y]
  have fg (t) : m.f ((Z.g.d a).v.prox r (l t)) = m.f (l t) := by
    have := full_speed (f := fun x => -m.f x) (l := l) (r := t)
      (z := (Z.g.d a).v.prox r (l t))
      (R := dist (l t) ((Z.g.d a).v.prox r (l t)) ^ 2)
      lip (fun u => by linarith [gain 0 u])
      (fun u => by rw [dist_comm, fd r hr,one_pow,mul_one])
    linarith [gain 0 t]
  apply wh.quiet _ p
  intro x y
  obtain ⟨u,sx⟩ := h.soft h.tiny (l x)
  obtain ⟨v,sy⟩ := h.soft h.tiny (l y)
  have px := h.soft_v h.tiny sx hr
  have py := h.soft_v h.tiny sy hr
  have g0 (t) {v} (sy : Soft Z α v (l t)) :=
    k.fee_line l hr d (by simp [q, Impact.quiet]) (eq r hr) (fd r hr) (fun _ => rfl)
      x t (Z.sees_rep _) sy
  have g1 (t) {v} (sy : Soft Z α v (l t)) :=
    h.fee_line l hr d gain (eq r hr) (fd r hr) fg x t (Z.sees_rep _) sy
  rw [show (x-y)^2 = (x-x)^2/2 + (x-y)^2/2 + (x-x)^2/2 + (x-y)^2/2 by ring]
  apply le_of_tendsto_of_tendsto (au.tends px.sees py.sees)
    (((((g0 x sx).add (g0 y sy)).add (g1 x sx)).add (g1 y sy)).const_mul p)
  filter_upwards [lp,px.mem,py.mem] with i e mu mv
  exact e _ ⟨mu,((G i).d a).v.prox_mem hr _⟩ _ ⟨mv,((G i).d a).v.prox_mem hr _⟩ _ _

lemma on_act (au : Audible U w)
    (h : m.Good C α 1)
    (listen : ∀ r, 0 < r → ∃ p, ∀ᶠ i in U.f,
      Listens (w i) ((G i).d a) (m.d i) 0 (α i) r p)
    {T : Torch Z.g c} (k : T.Lit) (o : T.opp = true) (j : Join b c a)
    (e : ∀ x y, (T.tip j).busemann x y = m.f x - m.f y)
    (x s t) :
    echo Z w (T.act j x s) (T.act j x t) = 0 := by
  apply au.on_line h listen
  · intro p q; rw [k.metric]; simp
  · intro p q; rw [←e,(k.faces j x).b, k.speed]; ring
  · intro r hr p q
    have := (k.env j x p hr).trans (k.env j x q hr).symm
    rw [o] at this; exact this
  · intro r hr p q
    have hp := k.prox j x q hr
    simp only [o,side] at hp
    rw [hp,k.metric,k.metric]; ring

end Audible
end OAI.NumberTheory.Langlands.BlochKato.SR
