module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

public section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Greedy
open Sheet OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology

variable {C : Sheet} [C.Length] {r : C.Cut → ℝ → Prop}

/-- Closing the price relation. -/
def Limit (r : C.Cut → ℝ → Prop) (x : C.Cut) (c : ℝ) : Prop :=
  (x, c) ∈ closure {t : C.Cut × ℝ | r t.1 t.2}

structure Setup (top : C.Cut) (r : C.Cut → ℝ → Prop)
    (Pass : C.Cut → Prop) (H : ℝ) : Prop where
  full {c} : 0 ≤ c → r top c
  meet {x y c d} : r x c → r y d → r (x ⊓ y) (c + d)
  le {x c} : r x c → x ≤ top
  nonneg {x c} : r x c → 0 ≤ c
  lower {x c} : r x c → H - c ≤ len x
  pass_bot : Pass ⊥
  pass_le {x} : Pass x → x ≤ top
  upper {x c} : Limit r x c → Pass x → len x ≤ H
  pass {u y} (k : ℝ) : 0 < k → u ≤ top → Pass y →
    (∀ ⦃x c⦄, r x c → gap u x ≤ k * (c + gap y x)) → Pass u

lemma closed : IsClosed {t : C.Cut × ℝ | Limit r t.1 t.2} := isClosed_closure

variable {x y : C.Cut} {c d : ℝ}

lemma Limit.of (h : r x c) : Limit r x c := subset_closure h

lemma Limit.ind {P : C.Cut → ℝ → Prop} (h : Limit r x c)
    (hc : IsClosed {t : C.Cut × ℝ | P t.1 t.2})
    (hs : ∀ ⦃x c⦄, r x c → P x c) :
    P x c :=
  closure_minimal (fun _ h => hs h) hc h

variable [C.Complete]

private lemma minimal {P : C.Cut → Prop} (hc : IsClosed {x | P x}) (hx : P x) :
    ∃ u, Minimal P u := by
  have aux (s : Set C.Cut) (hs : s ⊆ {x | P x}) (ch : IsChain (· ≥ ·) s)
      (y : C.Cut) (hy : y ∈ s) : ∃ z, P z ∧ ∀ x ∈ s, z ≤ x := by
    have : Nonempty s := ⟨⟨y,hy⟩⟩
    have : IsCodirectedOrder s := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨z,hz,ha,hb⟩ := ch.directedOn a a.2 b b.2
      exact ⟨⟨z,hz⟩,ha,hb⟩
    have glb := isGLB_csInf (s := s) ⟨y,hy⟩ (OrderBot.bddBelow s)
    exact ⟨_, hc.mem_of_tendsto
      (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ glb)
      (Eventually.of_forall fun x => hs x.2), fun _ h => glb.1 h⟩
  obtain ⟨u,_,h⟩ := zorn_le_nonempty₀ (α := C.Cutᵒᵈ) {x | P x} aux x hx
  exact ⟨u,h⟩

namespace Setup
variable {t : C.Cut} {P : C.Cut → Prop} {H : ℝ} (s : Setup t r P H)
include s

private lemma limit_le (hx : Limit r x c) : x ≤ t :=
  hx.ind (P := fun x _ => x ≤ t) (isClosed_le continuous_fst continuous_const)
    (fun _ _ => s.le)

section
omit [C.Complete]

private lemma limit_nonneg (hx : Limit r x c) : 0 ≤ c :=
  hx.ind (P := fun _ c => 0 ≤ c) (isClosed_le continuous_const continuous_snd)
    (fun _ _ => s.nonneg)

private lemma limit_lower (hx : Limit r x c) : H - c ≤ len x :=
  hx.ind (P := fun x c => H - c ≤ len x)
    (isClosed_le (continuous_const.sub continuous_snd) (by fun_prop))
    (fun _ _ => s.lower)

private lemma limit_meet (hx : Limit r x c) (hy : Limit r y d) :
    Limit r (x ⊓ y) (c+d) := by
  let M := {t : C.Cut × ℝ | r t.1 t.2}
  let f := fun p : (C.Cut × ℝ) × C.Cut × ℝ => (p.1.1 ⊓ p.2.1, p.1.2 + p.2.2)
  have h : MapsTo f (M ×ˢ M) M := fun _ h => s.meet h.1 h.2
  exact h.closure (by fun_prop)
    (show ((x,c),(y,d)) ∈ closure (M ×ˢ M) by rw [closure_prod_eq]; exact ⟨hx,hy⟩)

end

private lemma limit_mono (hx : Limit r x c) (l : c ≤ d) : Limit r x d := by
  simpa [inf_eq_left.mpr (s.limit_le hx)] using
    s.limit_meet hx (Limit.of (s.full (sub_nonneg.mpr l)))

private lemma approximate (hy : P y) (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : C.Cut, len u ≤ H ∧ Limit r u (δ * len t) ∧ gap y u ≤ δ * len t := by
  let b := fun u => δ * (len t - len u) - gap y u
  have hb : Continuous b := by fun_prop
  obtain ⟨u,hu,mini⟩ := minimal (P := fun u => Limit r u (b u))
    (closed.preimage (continuous_id.prodMk hb))
    (Limit.of (s.full (by simp [b, gap_of_le (s.pass_le hy)])))
  have pu : P u := by
    apply s.pass δ⁻¹ (inv_pos.mpr hδ) (s.limit_le hu) hy
    intro x c hx
    by_contra! h
    rw [inv_mul_lt_iff₀ hδ, gap_eq u x] at h
    have cheap : b u + c ≤ b (u ⊓ x) := by
      have g := gap_inf_le y y u x
      rw [inf_idem] at g
      dsimp [b]
      linarith
    have lux := s.limit_mono (s.limit_meet hu (Limit.of hx)) cheap
    rw [le_antisymm inf_le_left (mini lux inf_le_left), sub_self, mul_zero] at h
    exact not_lt_of_ge (add_nonneg (s.nonneg hx) (gap_nonneg ..)) h
  have le : b u + gap y u ≤ δ * len t := by
    dsimp [b]
    linarith [mul_nonneg hδ.le u.len_nonneg]
  exact ⟨u, s.upper hu pu, s.limit_mono hu (by linarith [gap_nonneg y u]),
    by linarith [s.limit_nonneg hu]⟩

omit [C.Complete] in
private lemma gap_le (hx : Limit r x c) (hy : Limit r y d) (lx : len x ≤ H) :
    gap x y ≤ c + d := by
  rw [gap]
  linarith [s.limit_lower (s.limit_meet hx hy)]

private lemma exactLimit : ∃ x, Limit r x 0 ∧ len x = H := by
  obtain ⟨δ,-,pos,td⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u l h _ using fun n => s.approximate s.pass_bot _ (pos n)
  have te : Tendsto (fun n => δ n * len t) atTop (𝓝 0) := by
    simpa using td.mul_const (len t)
  have c : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (te.eventually (gt_mem_nhds (show 0 < ε/4 by linarith)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Cut.dist_eq,d1_eq]
    linarith [s.gap_le (h m) (h n) (l m), s.gap_le (h n) (h m) (l n), hN m hm, hN n hn]
  obtain ⟨x,-,tx⟩ := t.isComplete_Iic _ c
    (le_principal_iff.mpr <| mem_map.mpr <| Eventually.of_forall fun n => s.limit_le (h n))
  change Tendsto u atTop (𝓝 x) at tx
  have hx := closed.mem_of_tendsto (tx.prodMk_nhds te) (Eventually.of_forall h)
  have lx := le_of_tendsto tx.len (Eventually.of_forall l)
  exact ⟨x,hx,le_antisymm lx (by simpa using s.limit_lower hx)⟩

lemma solve : ∃ x, P x ∧ (∀ y, P y → y ≤ x) ∧ len x = H ∧ Limit r x 0 ∧
    ∀ ⦃y c⦄, r y c → gap x y ≤ c := by
  obtain ⟨x,hx,lx⟩ := s.exactLimit
  have leak {y c} (h : r y c) : gap x y ≤ c := by
    simpa using s.gap_le hx (.of h) lx.le
  have pass := s.pass 1 one_pos (s.limit_le hx) s.pass_bot
    (fun y _ h => by rw [gap_of_le bot_le,add_zero,one_mul]; exact leak h)
  refine ⟨x, pass, fun y hy => ?_, lx, hx, @leak⟩
  apply gap_eq_zero.mp
  suffices gap y x ≤ 0 from le_antisymm this (gap_nonneg ..)
  have t₀ : Tendsto (fun δ : ℝ => δ * len t + δ * len t) (𝓝[>] 0) (𝓝 0) := by
    have e := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (a := (0:ℝ)) tendsto_id).mul_const (len t)
    simpa using e.add e
  apply ge_of_tendsto t₀
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨u,l,hu,g⟩ := s.approximate hy δ hδ
  linarith [s.gap_le hu hx l, gap_triangle y u x]

end Setup
end OAI.NumberTheory.BSD.RADCOM.C08.Greedy
