module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pulse.Residual

/-!
# Residual at infinity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat Filter Topology
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {A B C D A' B' C' D' : Shape J} {F : Col m A} {G : Col m B}
  {H : Col m C} {L : Col m D}

namespace Col

def Within (F : Col m A) (G : Col m B) (x : Mat A B K) (w : ℝ) : Prop :=
  ∀ ⦃a v⦄, m.Pays a (fun _ => v) → v ≤ w → F.Free G (a • x)

/-- The localized maps on a column. -/
def Bdd (F : Col m A) (G : Col m B) (x : Mat A B K) : Prop :=
  ∃ w, F.Within G x w

variable {x y : Mat A B K}

theorem Free.within (h : F.Free G x) : F.Within G x 0 :=
  fun _ _ ha k => h.smul (ha.small (fun _ => k))

theorem Free.bdd (h : F.Free G x) : F.Bdd G x := ⟨_, h.within⟩

namespace Bdd

theorem add (h : F.Bdd G x) (g : F.Bdd G y) : F.Bdd G (x+y) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,g⟩ := g
  refine ⟨min u v, fun _ _ ha k => ?_⟩
  rw [smul_add]
  obtain ⟨p,q⟩ := le_min_iff.mp k
  exact (h ha p).add (g ha q)

theorem neg (h : F.Bdd G x) : F.Bdd G (-x) := by
  obtain ⟨u,h⟩ := h
  exact ⟨u, fun _ _ ha k => by rw [smul_neg]; exact (h ha k).neg⟩

theorem smul (h : F.Bdd G x) {a v} (ha : m.Pays a (fun _ => v)) :
    F.Bdd G (a • x) := by
  obtain ⟨u,h⟩ := h
  exact ⟨u-v, fun _ w hb k => by rw [← mul_smul]; exact h (hb.mul ha) (le_sub_iff_add_le.mp k)⟩

theorem wrap (h : F.Bdd G x) {a b} (ha : H.Free F a) (hb : G.Free L b) :
    H.Bdd L (a ◆ x ◆ b) := by
  obtain ⟨w,h⟩ := h
  exact ⟨_, fun _ _ hs k => by rw [← mm_smul, ← smul_mm]; exact ha.mm ((h hs k).mm hb)⟩

theorem after (h : F.Bdd G x) (H : Col m C) :
    (H.prod F).Bdd (H.prod G) (1 ⍟ x) := by
  obtain ⟨w,h⟩ := h
  exact ⟨_, fun _ _ hs k => by rw [← kron_smul]; exact H.free_one.kron (h hs k)⟩

/-- The cash perturbation of a square-zero matrix has a localized inverse. -/
theorem inverse {x : Mat A A K} (h : F.Bdd F x) (k : x ◆ x = 0) (s : ℝ) :
    ∃ y, F.Bdd F y ∧ (x + m.cash s • 1) ◆ y = 1 ∧ y ◆ (x + m.cash s • 1) = 1 := by
  have p := m.pays_cash s
  have p' : m.Pays (m.cash s)⁻¹ (fun _ => -s) := p.inv
  let z := (m.cash s)⁻¹ • x
  have kz : z ◆ z = 0 := by simp [z, k]
  refine ⟨(m.cash s)⁻¹ • (-z+1), ((h.smul p').neg.add F.free_one.bdd).smul p', ?_⟩
  rw [show x + m.cash s • 1 = m.cash s • (z+1) by
    rw [smul_add, ← mul_smul, p.mul_inv, one_smul]]
  constructor
  · rw [smul_mm, mm_smul, ← mul_smul, p.mul_inv]; simp [kz]
  · rw [smul_mm, mm_smul, ← mul_smul, p.inv_mul]; simp [kz]

end Bdd
end Col

namespace Pulse.Tune

variable (t : r.Tune I)

def step (t : r.Tune I) (F : Col m A) (G : Col m B) (H : Col m C) (L : Col m D)
    (x : I → Mat A B K) (b : I → Mat C B K) (c : I → Mat A D K) (s : ℝ) :=
  t.residual F G H L x (m.cash s • b) (m.cash s • c)

/-- Residual rank. -/
def depth (t : r.Tune I) (F : Col m A) (G : Col m B) (H : Col m C) (L : Col m D)
    (x : I → Mat A B K) (b : I → Mat C B K) (c : I → Mat A D K) :=
  ⨅ s, t.step F G H L x b c s

variable {F' : Col m A'} {G' : Col m B'} {H' : Col m C'} {L' : Col m D'}
  {x y : I → Mat A B K} {b : I → Mat C B K} {c : I → Mat A D K}
  {x' : I → Mat A' B' K} {b' : I → Mat C' B' K} {c' : I → Mat A' D' K}

theorem step_compress (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c)
    (hb' : r.Sound H' G' b') (hc' : r.Sound F' L' c')
    {p q u v} (hp : F'.Free F p) (hq : G.Free G' q)
    {l k} (hu : H.Within H' u l) (hv : L'.Within L v k)
    (h : ∀ i, b i ◆ q = u ◆ b' i) (g : ∀ i, p ◆ c i = c' i ◆ v)
    (e : ∀ i, p ◆ x i ◆ q = x' i)
    {s s' : ℝ} (hl : s-s' ≤ l) (hk : s-s' ≤ k) :
    t.step F' G' H' L' x' b' c' s' ≤ t.step F G H L x b c s := by
  have hcsh := m.pays_cash s'
  have hm : m.Pays (m.cash s * (m.cash s')⁻¹) (fun _ => s-s') := (m.pays_cash s).mul hcsh.inv
  refine t.compress hx (hb.cash _) (hc.cash _) (hb'.cash _) (hc'.cash _)
    hp hq (hu hm hl) (hv hm hk) ?_ ?_ e
  · intro i
    rw [Pi.smul_apply, Pi.smul_apply, smul_mm, h, smul_mm, mm_smul,
      ← mul_smul, mul_assoc, hcsh.inv_mul, mul_one]
  · intro i
    rw [Pi.smul_apply, Pi.smul_apply, mm_smul, g, mm_smul, smul_mm,
      ← mul_smul, mul_assoc, hcsh.inv_mul, mul_one]

theorem tendsto_depth (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c) :
    Tendsto (t.step F G H L x b c) atTop (𝓝 (t.depth F G H L x b c)) := by
  apply tendsto_atTop_ciInf
  · intro s s' h
    exact t.step_compress hx hb hc hb hc F.free_one G.free_one H.free_one.within L.free_one.within
      (by simp) (by simp) (by simp) (sub_nonpos.mpr h) (sub_nonpos.mpr h)
  · exact ⟨0, Set.forall_mem_range.mpr fun _ => t.residual_nonneg hx (hb.cash _) (hc.cash _)⟩

theorem depth_compress (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c)
    (hb' : r.Sound H' G' b') (hc' : r.Sound F' L' c')
    {p q u v} (hp : F'.Free F p) (hq : G.Free G' q)
    (hu : H.Bdd H' u) (hv : L'.Bdd L v)
    (h : ∀ i, b i ◆ q = u ◆ b' i) (g : ∀ i, p ◆ c i = c' i ◆ v)
    (e : ∀ i, p ◆ x i ◆ q = x' i) :
    t.depth F' G' H' L' x' b' c' ≤ t.depth F G H L x b c := by
  have hx' : r.Sound F' G' x' := by rw [← funext e]; exact (hx.right hq).left hp
  obtain ⟨l,hu⟩ := hu
  obtain ⟨k,hv⟩ := hv
  have ht : Tendsto (fun s => s - min l k) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine le_of_tendsto_of_tendsto' ((t.tendsto_depth hx' hb' hc').comp ht)
    (t.tendsto_depth hx hb hc) (fun s => ?_)
  exact t.step_compress hx hb hc hb' hc' hp hq hu hv h g e (by simp) (by simp)

theorem depth_nonneg (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c) :
    0 ≤ t.depth F G H L x b c :=
  ge_of_tendsto' (t.tendsto_depth hx hb hc) fun _ => t.residual_nonneg hx (hb.cash _) (hc.cash _)

theorem depth_le (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c) :
    t.depth F G H L x b c ≤ t.price F G x :=
  le_of_tendsto' (t.tendsto_depth hx hb hc) fun _ => t.residual_le hx (hb.cash _) (hc.cash _)

theorem depth_add (hx : r.Sound F G x) (hy : r.Sound F G y)
    (hb : r.Sound H G b) (hc : r.Sound F L c) :
    t.depth F G H L (x+y) b c ≤ t.depth F G H L x b c + t.depth F G H L y b c :=
  le_of_tendsto_of_tendsto' (t.tendsto_depth (hx.add hy) hb hc)
    ((t.tendsto_depth hx hb hc).add (t.tendsto_depth hy hb hc))
    fun _ => t.residual_add hx hy (hb.cash _) (hc.cash _)

theorem depth_bidi (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c)
    (hx' : r.Sound F' G' x') (hb' : r.Sound H' G' b') (hc' : r.Sound F' L' c') :
    t.depth (F.sum F') (G.sum G') (H.sum H') (L.sum L')
        (fun i => Mat.bidi (x i) (x' i)) (fun i => Mat.bidi (b i) (b' i))
        (fun i => Mat.bidi (c i) (c' i)) =
      t.depth F G H L x b c + t.depth F' G' H' L' x' b' c' := by
  refine tendsto_nhds_unique (t.tendsto_depth (hx.bidi hx') (hb.bidi hb') (hc.bidi hc'))
    (((t.tendsto_depth hx hb hc).add (t.tendsto_depth hx' hb' hc')).congr ?_)
  intro s
  unfold step
  rw [← t.residual_bidi hx (hb.cash _) (hc.cash _) hx' (hb'.cash _) (hc'.cash _)]
  congr 1 <;> funext i <;> apply ext_rows <;> apply ext_cols <;> simp

theorem price_neg (hx : r.Sound F G x) : t.price F G (-x) = t.price F G x := by
  apply le_antisymm
  · exact t.budget hx F.free_one.neg G.free_one (by simp)
  · exact t.budget hx.neg F.free_one.neg G.free_one (by simp)

theorem perturb (f : (I → Mat A B K) → ℝ)
    (hf : ∀ ⦃x y⦄, r.Sound F G x → r.Sound F G y → f (x+y) ≤ f x + t.price F G y)
    (hx : r.Sound F G x) (hy : r.Sound F G y) :
    Tendsto (fun s => f (x + m.cash s • y)) atBot (𝓝 (f x)) := by
  have h : Tendsto (fun s => t.price F G (m.cash s • y)) atBot (𝓝 0) := by
    simp_rw [t.price_smul hy (m.pays_cash _)]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.atBot_div_const r.pos)).mul_const (t.price F G y)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [Real.norm_eq_abs, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨hf hx (hy.cash _), by
    simpa [t.price_neg (hy.cash s)] using hf (hx.add (hy.cash s)) (hy.cash s).neg⟩

theorem price_tendsto (hx : r.Sound F G x) (hy : r.Sound F G y) :
    Tendsto (fun s => t.price F G (x + m.cash s • y)) atBot (𝓝 (t.price F G x)) :=
  t.perturb _ (fun _ _ => t.add) hx hy

theorem depth_tendsto (hx : r.Sound F G x) (hy : r.Sound F G y)
    (hb : r.Sound H G b) (hc : r.Sound F L c) :
    Tendsto (fun s => t.depth F G H L (x + m.cash s • y) b c) atBot
      (𝓝 (t.depth F G H L x b c)) :=
  t.perturb (fun z => t.depth F G H L z b c) (fun _ _ h g => (t.depth_add h g hb hc).trans
    (add_le_add le_rfl (t.depth_le g hb hc))) hx hy

end Pulse.Tune
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
