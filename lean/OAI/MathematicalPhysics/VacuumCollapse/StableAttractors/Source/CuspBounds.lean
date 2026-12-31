module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Regularity estimates for the cusp [V] F2–F3

Through strictly subcritical orders, gauge bounds independent of depth.
Also estimates with depth power for fixed rates.

* First the underlying message estimates (`sym_message_depth`, `sym_message`).
  As in MessageBounds we sum over audience indices. Now we want to include
  the center; there we get zero jets. Also we account for profiles in a
  schedule that vanish entirely as spatial functions (e.g., a truncation).
* `sym_mix_cut` abstracts out the column and cutoff estimates.
* `sym_cusp` and `sym_cusp_active` are the resulting cusp estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Dominance

open Radio Gauge -- internal

open Set Filter Topology Cyl Wedge

open ER

variable {G : Gauge} {c : Config} {k : ℕ}
  {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Axes P ι] [Fintype ι] {cap : ℋ (ι → ℝ)} {p : ℋ P} {M : Mask ι}
  {g : ℋ (P → Ten ℝ)} {s : ℋ (P → Slots c)}
  {v : ℋ (P → Rates)} {t : ℋ (P → ℝ)} {x : ℋ (P → X 3)}
  {φ : ℋ (P → Schedule)} {B : ℋ (Set (X 3))} {L S : ℋ ℝ}

/-- Depth is not small away from the center. (`_hd₁` is unnecessary,
kept for API compatibility.) -/
theorem StageLevel.lower_of_apart {v : ℋ Rates} {x : ℋ (X 3)} {t : ℋ ℝ}
    {n : ℋ ℤ} {d : ℋ ℝ} (h : StageLevel G c v L B)
    (hn : Ev (n ∈ audience B v L t x))
    (hd : Ev (d = depth v (n * L) t))
    (_hd₁ : G.Dom d 1)
    (hx : G.Dom (1 : ℋ ℝ) ‖x - focus‖) :
    G.Dom (1 : ℋ ℝ) d := /-impl-/
  (h.box_lo hx).trans (h.depth_box hn hd).2

-- begin internal

omit [Fintype ι] in
private lemma sym_flat {f : ℋ (P → X 2)}
    (h : Ev (CAt k f p ∧ ∀ u : List ι, u.length ≤ k → pds u f p = 0)) :
    G.Sym k f p cap S M :=
  ⟨UCAt.of_ev (h.mono fun g => g.1),
    fun u hu _ => Dom.zero.congr (h.mono fun g => (g.2 u (by exact_mod_cast hu)).symm)⟩

-- end internal

/-- Gauge symbol bounds for `message` at cost `cap` along plots. Here `L` does not
vary with plot parameters. Spend `w.need` derivatives of data (size `S`).

Desired output size `S'` need only cover `S` times a depth power (word exponent
minus derivative count `k`) at indices in the audience which have potentially
nonzero profiles locally. At the center there's no audience: `S'` arbitrary;
need instead `k` strictly below word exponent or past-only schedule. -/
theorem sym_message_depth {w : Word} {S' : ℋ ℝ}
    (hstage : StageLevel G c (v p) L B)
    (hk : Ev (x p = focus) →
      Ev ((k : ℝ) < m (v p) + w.gain (v p)) ∨
      Ev (∃ i, ∀ᶠ q in 𝓝 p, ∀ n : ℤ, i ≤ n → φ q n = 0))
    (hi : ∀ (n : ℋ ℤ), Ev (n ∈ audience B (v p) L (t p) (x p)) →
      Ev (∀ᶠ q in 𝓝 p, φ q n = 0) ∨
      G.Dom (S * depth (v p) (n * L) (t p) ^ (m (v p) + w.gain (v p) - k)) S')
    (hq : Ev (Cue (k + (w.need c : ℕ∞)) φ p))
    (hb : Ev (∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B))
    (hv : G.Sym k v p cap 1 M)
    (ht : G.Drift k t p cap 1 M)
    (hx : G.Sym k x p cap 1 M)
    (hf : ∀ (n : ℋ ℤ) (y : ℋ (X 3)),
      G.Sym (k + (w.need c : ℕ∞)) (fun z : P × X 3 => φ z.1 n z.2)
        (p, y) (Sum.elim cap (fun _ => 1)) S M.left) :
    G.Sym k (fun q => message c (v q) L (φ q) w (t q) (x q))
      p cap S' M := /-impl-/ by
  by_cases he : Ev (x p = focus)
  · rcases hk he with hk | hk
    · apply sym_flat
      evt [hstage.good, hstage.pos, hk, hq, hv.uc.ev_nat, ht.uc.ev_nat, hx.uc.ev_nat, he]
        with hg hl hk hq hv ht hx he
      exact ⟨message_reg hg hl (fun _ => hk) hq hv contDiffAt_const ht hx,
        message_flat hg hl (fun _ => hk) hq hv contDiffAt_const ht hx (by rw [he, sub_self]; rfl)⟩
    · refine Sym.zero.congr ?_
      evt [hstage.good, hstage.pos, he, hstage.tight, hb, hk,
        hv.uc.continuous, ht.uc.continuous, hx.uc.continuous] with hg hl he htight hb hk hv ht hx
      exact (message_past (L := fun _ => L) hg hl he htight hb hk hv continuousAt_const ht hx).mono
        fun _ h => h w
  refine sym_message_of_active (L := fun _ => L) hstage (Ev.not_iff.mpr he) hb
    hv.uc.continuous (by evt []; exact continuousAt_const)
    ht.uc.continuous hx.uc.continuous fun n hn => ?_
  let d : ℋ ℝ := depth (v p) (n * L) (t p)
  have hd := hstage.depth_dom hn (d := d) (Ev.all rfl) hx.val
  have hp : Ev (0 < d) := Ev.all (Real.exp_pos _)
  rcases hi n hn with he | hs
  · refine Sym.zero.congr ?_
    evt [he] with h
    filter_upwards [h] with q e
    simp only [e, Source.pulse_zero]
  exact (sym_pulse_simple (w := w)
    (x := x) (d := d) (t := fun q => t q - n * L) (φ := fun q => φ q n)
    hstage.toCalibrated (Ev.all rfl)
    (hstage.limited_box _ hn) hd hv.drift
    ((ht.sub (Drift.const _)).mono (by dominance only [hd, hp]))
    hx.drift (hf _ _)).mono hs

/-- Recover size `S` as long as `k` is below word exponent
(ε-gap in interface, actually only strict inequality needed)
or we're appreciably off center. -/
theorem sym_message {w : Word}
    (hstage : StageLevel G c (v p) L B)
    (hk : (∃ ε : ℝ, 0 < ε ∧ Ev ((k : ℝ) + ε ≤ m (v p) + w.gain (v p))) ∨
      G.Dom (1 : ℋ ℝ) ‖x p - focus‖)
    (hq : Ev (Cue (k + (w.need c : ℕ∞)) φ p))
    (hb : Ev (∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B))
    (hv : G.Sym k v p cap 1 M)
    (ht : G.Drift k t p cap 1 M)
    (hx : G.Sym k x p cap 1 M)
    (hf : ∀ (n : ℋ ℤ) (y : ℋ (X 3)),
      G.Sym (k + (w.need c : ℕ∞)) (fun z : P × X 3 => φ z.1 n z.2)
        (p, y) (Sum.elim cap (fun _ => 1)) S M.left) :
    G.Sym k (fun q => message c (v q) L (φ q) w (t q) (x q))
      p cap S M := /-impl-/ by
  have hh : Ev ((k : ℝ) < m (v p) + w.gain (v p)) ∨ G.Dom (1 : ℋ ℝ) ‖x p - focus‖ :=
    hk.imp_left fun ⟨_, hε, h⟩ => h.mono fun e => (lt_add_of_pos_right _ hε).trans_le e
  refine sym_message_depth hstage ?_ ?_ hq hb hv ht hx hf
  · intro he
    left
    refine hh.resolve_right fun hl => ?_
    have hn := hl.ne_of_ne (Ev.all one_ne_zero)
    refine (Ev.not_iff.mp hn) (he.mono fun e => ?_)
    rw [e, sub_self, norm_zero]
  intro n hn
  let d : ℋ ℝ := depth (v p) (n * L) (t p)
  have hd := hstage.depth_dom hn (d := d) (Ev.all rfl) hx.val
  have hp : Ev (0 < d) := Ev.all (Real.exp_pos _)
  right
  have hr := (hstage.m_limited.add (hstage.gain_limited w)).sub (Dom.const (k : ℝ))
  refine ((power_small hp hd hr ?_).mul_left S).congr_right (Ev.all (mul_one _))
  exact hh.imp (fun h => h.mono fun e => sub_nonneg.mpr e.le)
    (hstage.lower_of_apart hn (Ev.all rfl) hd)

omit [Fintype ι] in
/-- With cutoff: need input bounds only at bounded spatial positions. -/
theorem sym_mix_cut {k : ℕ∞} {d : ℋ (P → Word → X 2)}
    (hp : G.Safe {z | Pose.Valid z} ((s p).pose))
    (htem : G.Safe {b | Temporal (unpack b)} (g p))
    (hg : G.Sym k g p cap 1 M)
    (hs : G.Sym k s p cap 1 M)
    (hx : G.Drift k x p cap 1 M)
    (hd : G.Dom (x p) 1 → ∀ n : Node c,
      G.Sym k (fun q => d q n.word) p cap S M) :
    G.Sym k (fun q => cut (x q) • singular (g q) (s q) (d q)) p cap S M := /-impl-/ by
  by_cases h : Ev (x p ∈ Metric.closedBall focus 1)
  · have safe : G.Safe _ _ := Safe.of_compact (isCompact_closedBall _ _) h
    have he := hx.smooth (fun y _ => (cut_reg y).lower le_top) safe
    have hc := sym_column hp htem hs hg
    have hv : G.Sym k (fun q (n : Node c) => d q n.word) p cap S M := Sym.pi (hd safe.dom)
    simp_rw [singular_mix]
    simpa only [one_mul] using he.smul (hc.bilinear hv (mixCLM c))
  refine Sym.zero.congr ?_
  evt [Ev.not_iff.mpr h, hx.uc.continuous] with h a
  filter_upwards [a.eventually (Metric.isClosed_closedBall.isOpen_compl.mem_nhds h)] with q hq
  rw [cut_zero, zero_smul]
  refine le_trans ?_ (norm_le_len _)
  rw [← dist_eq_norm]
  exact le_trans (by norm_num : (0.01 : ℝ) ≤ 1) (not_le.mp hq).le

/-- Global cusp estimate with size `S`, order strictly below `m`. -/
theorem sym_cusp {ε : ℝ} (hε : 0 < ε)
    (hstage : StageLevel G c (v p) L B)
    (hk : Ev ((k : ℝ) + ε ≤ m (v p)))
    (hp : G.Safe {z | Pose.Valid z} ((s p).pose))
    (htem : G.Safe {b | Temporal (unpack b)} (g p))
    (hq : Ev (Cue (k + (c.W : ℕ∞)) φ p))
    (hb : Ev (∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B))
    (hg : G.Sym k g p cap 1 M)
    (hs : G.Sym k s p cap 1 M)
    (hv : G.Sym k v p cap 1 M)
    (ht : G.Drift k t p cap 1 M)
    (hx : G.Drift k x p cap 1 M)
    (hf : ∀ (n : ℋ ℤ) (y : ℋ (X 3)),
      G.Sym (k + (c.W : ℕ∞)) (fun z : P × X 3 => φ z.1 n z.2)
        (p, y) (Sum.elim cap (fun _ => 1)) S M.left) :
    G.Sym k (fun q => cusp (g q) (s q) (v q) L (φ q) (t q) (x q))
      p cap S M := /-impl-/ by
  refine sym_mix_cut hp htem hg hs hx fun h n => ?_
  have hn : (k : ℕ∞) + n.word.need c ≤ (k : ℕ∞) + c.W :=
    add_le_add le_rfl (Nat.cast_le.mpr n.need_le)
  refine sym_message hstage (.inl ⟨ε, hε, ?_⟩)
    (hq.mono fun q => q.lower hn) hb hv ht (hx.sym h) fun a b => (hf a b).lower hn
  evt [hk, hstage.good] with h g
  exact h.trans (le_add_of_nonneg_right (n.gain_nonneg g))

section Active

variable {v : ℋ Rates} {g : ℋ (P → ℝ → Ten ℝ)} {s : ℋ (P → ℝ → Slots c)}
  {x : ℋ (X 4)} {k : ℕ∞} {R d : ℋ ℝ}

/-- Fixed rates, off center. Allows high profile cost `R`, keeps depth gain. -/
theorem sym_cusp_active
    (hstage : StageLevel G c v L B)
    (hne : Ev (X.tail x ≠ focus))
    (hd : ∀ n : ℋ ℤ, Ev (n ∈ audience B v L (x 0) (X.tail x)) →
      G.Dom d (depth v (n * L) (x 0)) ∧ G.Dom (depth v (n * L) (x 0)) d)
    (hd₀ : Ev (0 < d))
    (hd₁ : G.Dom d 1)
    (hR : G.Dom (1 : ℋ ℝ) R)
    (hp : G.Safe {z | Pose.Valid z} (s p (x 0)).pose)
    (htem : G.Safe {b | Temporal (unpack b)} (g p (x 0)))
    (hg : G.Sym k (fun z : P × ℝ => g z.1 z.2)
      (p, x 0) (Sum.elim cap (fun _ => R)) 1 M.left)
    (hs : G.Sym k (fun z : P × ℝ => s z.1 z.2)
      (p, x 0) (Sum.elim cap (fun _ => R)) 1 M.left)
    (hb : Ev (∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B))
    (hf : ∀ n : ℋ ℤ, Ev (n ∈ audience B v L (x 0) (X.tail x)) →
      G.Sym (k + (c.W : ℕ∞)) (fun z : P × X 3 => φ z.1 n z.2)
        (p, locate v (x 0 - n * L) (X.tail x)) (Sum.elim cap (fun _ => R)) S M.left) :
    G.Sym k (fun z : P × X 4 =>
      cusp (g z.1 (z.2 0)) (s z.1 (z.2 0)) v L (φ z.1) (z.2 0) (X.tail z.2))
      (p, x) (Sum.elim cap (pulseCost v d R))
      (S * R ^ c.W * d ^ (m v)) M.left := /-impl-/ by
  have hz (i : Fin 4) : G.Drift k (fun z : P × X 4 => z.2 i) (p, x)
      (Sum.elim cap (pulseCost v d R)) R⁻¹ M.left := by
    refine Drift.coord_self (Sum.inr i) ?_
    simp only [Sum.elim_inr]
    dominance only [hR, pulseCost_lower hstage.toCalibrated hd₀ hd₁ i R]
  have ht := (hz 0).fits (d := fun _ => R) (fun _ => by dominance only)
  have hx : G.Drift k (fun z : P × X 4 => X.tail z.2) (p, x)
      (Sum.elim cap (pulseCost v d R)) 1 M.left :=
    Drift.pi fun i => (hz i.succ).mono (by dominance only [hR])
  have hgg := (hg.insert x _).graph ht
  have hss := (hs.insert x _).graph ht
  refine sym_mix_cut hp htem hgg hss hx fun _ n => ?_
  refine (sym_total (w := n.word) (v := fun _ => v) hstage hne
    (fun j hj => ⟨hd₀, hd j hj⟩) hb hR
    (fun j hj => (hf j hj).lower (add_le_add le_rfl (Nat.cast_le.mpr n.need_le)))
    (by evt []; exact continuousAt_const) (fun _ _ => Drift.const _)).mono ?_
  refine Dom.mul_real (Dom.mul_left ?_ _) (power_anti hd₀ hd₁
    (hstage.m_limited.add (hstage.gain_limited n.word)) hstage.m_limited
    (hstage.good.mono fun h => le_add_of_nonneg_right (n.gain_nonneg h)))
  dominance only [hR, n.need_le]

end Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
