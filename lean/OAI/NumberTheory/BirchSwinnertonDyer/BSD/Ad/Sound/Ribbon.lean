module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Meter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix

/-!
# Harmonically parametrized geodesics are free
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Set Metric
variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {X : Type} [MetricSpace X] [Surface X]

open CAT

lemma grid_step {m y Y X v : Cloud e A}
    (h₁ : m ≤ v ⊔ y) (h₂ : m ≤ X ⊔ Y) (hx : v ≤ X) (hy : Y ≤ y) :
    m ≤ v ⊔ (X ⊓ y) ⊔ Y := by
  refine (le_inf h₁ h₂).trans ?_
  rw [(near _ _).modular (hx.trans le_sup_left), inf_comm y, sup_comm X,
    (near _ _).modular hy, sup_comm Y, sup_assoc]

namespace Ribbon

/-- Readiness of the positive piece up to a grid position. -/
structure Ready (x y : Cloud e A) (t s ε : ℝ) (v : Cloud e A) : Prop where
  lower : mix t x y ≤ v ⊔ shift (s*(t-1)) y
  left : v ≤ shift (s*t) x
  upper : v ≤ shift ε (mix t x y)

variable {x y v : Cloud e A} {t s ε : ℝ}

lemma center (ht : t ∈ Icc 0 1) (s : ℝ) (x y : Cloud e A) :
    mix t (shift (s*t) x) (shift (s*(t-1)) y) = mix t x y := by
  rw [mix_shift_shift ht]
  convert shift_zero _ using 2
  ring

lemma start (ht : t ∈ Icc 0 1) (hxy : shift s x ≤ y) (hε : 0 ≤ ε) :
    Ready x y t s ε (shift (s*t) x) := by
  constructor
  · rw [← center ht s x y]
    exact mix_le_sup ..
  · exact le_rfl

  · rw [← center ht s x y]
    have : shift (s*t) x ≤ shift (s*(t-1)) y := by
      rw [show s*t = s*(t-1)+s by ring, ← shift_shift]
      exact shift_mono le_rfl hxy
    exact ((le_inf le_rfl this).trans (inf_le_mix ..)).trans (le_shift_self hε _)

lemma Ready.step (hv : Ready x y t s ε v) (ht : t ∈ Icc 0 1) (hε : 0 ≤ ε) :
    Ready x y t (s+ε) ε (v ⊔ shift ((s+ε)*t) (x ⊓ shift (-s) y)) := by
  rw [shift_inf,shift_shift]
  have l1 : s*(t-1) ≤ (s+ε)*t + -s := by nlinarith [ht.1]
  have l2 : (s+ε)*(t-1) ≤ s*(t-1) := by nlinarith [ht.2]
  have l3 : s*t ≤ (s+ε)*t := by nlinarith [ht.1]
  have hx := hv.left.trans (shift_mono l3 le_rfl)
  constructor
  · refine (grid_step hv.lower ?_ hx (shift_mono l2 le_rfl)).trans ?_
    · rw [← center ht (s+ε) x y]
      exact mix_le_sup ..
    exact sup_le_sup (sup_le_sup le_rfl (inf_le_inf le_rfl (shift_mono l1 le_rfl))) le_rfl
  · exact sup_le hx inf_le_left
  · refine sup_le hv.upper ?_
    rw [← center ht (s+ε) x y]
    refine le_trans ?_ (shift_mono le_rfl (inf_le_mix ..))
    rw [shift_inf, shift_shift, shift_shift]
    exact inf_le_inf (shift_mono (by linarith) le_rfl) (shift_mono (by linarith) le_rfl)

lemma Ready.finish (hv : Ready x y t s ε v) (ht : t ∈ Icc 0 1)
    (hyx : y ≤ shift s x) (hε : 0 ≤ ε) :
    dist (mix t x y) (v ⊔ shift (s*(t-1)) y) ≤ ε := by
  suffices v ⊔ shift (s*(t-1)) y ≤ shift ε (mix t x y) by
    simpa using dist_le_shift hε hv.lower this
  refine sup_le hv.upper ?_
  rw [← center ht s x y]
  have : shift (s*(t-1)) y ≤ shift (s*t) x := by
    rw [show s*t = s*(t-1)+s by ring, ← shift_shift]
    exact shift_mono le_rfl hyx
  exact ((le_inf this le_rfl).trans (inf_le_mix ..)).trans (le_shift_self hε _)

variable {f : ℂ → ℝ}

lemma positive_bound (hf : Glint W.disk f) (hm : MapsTo f W.disk (Icc 0 1))
    (hb : Bound x y) :
    Positive (plot W.disk) (fun z => mix (f (st e z)) x y) := by
  obtain ⟨R,_,hx,hy⟩ := hb
  apply Positive.approx_dist
  intro ε hε
  let s (n : ℕ) := -R + n*ε
  have ht z := hm (venue_disk.st_mem e z)
  have aux (n : ℕ) : ∃ V, Positive (plot W.disk) V ∧
      ∀ z, Ready x y (f (st e z)) (s n) ε (V z) := by
    induction n with
    | zero =>
      rw [show s 0 = -R by simp [s]]
      exact ⟨_,(hf.mul (-R)).shift_pos (.const x),fun z => start (ht z) hx hε.le⟩

    | succ n ih =>
      rw [show s (n+1) = s n + ε by unfold s; push_cast; ring]
      obtain ⟨V,hV,h⟩ := ih
      exact ⟨_, hV.sup ((hf.mul (s n + ε)).shift_pos (.const (x ⊓ shift (-(s n)) y))),
        fun z => (h z).step (ht z) hε.le⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*R)/ε)
  have hs : R ≤ s n := by unfold s; linarith [(div_lt_iff₀ hε).mp hn]
  obtain ⟨V,hV,h⟩ := aux n
  exact ⟨_,hV.sup (((hf.sub (.const 1)).mul (s n)).shift_pos (.const y)),
    fun z => (h z).finish (ht z) (hy.trans (shift_mono hs le_rfl)) hε.le⟩

lemma positive (hf : Glint W.disk f) (hm : MapsTo f W.disk (Icc 0 1)) (x y : Cloud e A) :
    Positive (plot W.disk) (fun z => mix (f (st e z)) x y) := by
  apply Positive.approx_dist
  intro ε hε
  obtain ⟨y',hb,ha⟩ := (near x y).approx hε
  refine ⟨_,positive_bound hf hm hb,fun z => ?_⟩
  have ht := hm (venue_disk.st_mem e z)
  refine (dist_mix_mix_le ht x y x y').trans ?_
  rw [dist_self,mul_zero,zero_add]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans ha.le

end Ribbon

lemma silk_mix {f : ℂ → ℝ} (hf : Glint W.disk f) (hm : MapsTo f W.disk (Icc 0 1))
    (x y : Cloud e A) :
    Silk W.disk (fun z => mix (f z) x y) := by
  refine ⟨fun _ hz => Filter.Tendsto.catMix (hf.cont _ hz) tendsto_const_nhds tendsto_const_nhds,
    Ribbon.positive hf hm x y, ?_⟩
  refine ((((Glint.const 1).sub hf).mul (vol x)).add (hf.mul (vol y))).congr ?_
  intro z hz
  dsimp only
  rw [vol_mix (hm hz)]
  ring

lemma Silk.subOn_mix {K : Set X} {u : X → Cloud e A} (hu : Silk K u)
    {t : X → ℝ} (ht : Glint K t) (hm : MapsTo t K (Icc 0 1)) (x y : Cloud e A) :
    SubOn (fun z => dist (u z) (mix (t z) x y)) (interior K) := by
  refine Silk.subOn_of_disk isOpen_interior (hu.cont.mono interior_subset)
    (fun _ hz => Filter.Tendsto.catMix ((ht.cont.mono interior_subset) _ hz)
      tendsto_const_nhds tendsto_const_nhds) ?_
  intro d hd hi
  have h := ht.harm.comp hd hi
  exact ⟨hu.disk hd hi,silk_mix ⟨h.continuousOn,h.mono interior_subset⟩
    (hm.comp (hi.mono_right interior_subset)) x y⟩

variable {K : Set X}

lemma glint_log {f : X → ℂ} (hf : HolOn f K) (hn : ∀ z ∈ K, f z ≠ 0) :
    Glint K (fun z => Real.log ‖f z‖) := by
  have h : HarmOn (fun z => Real.log ‖f z‖) K := fun z hz => (hf z hz).log_norm (hn z hz)
  exact ⟨h.continuousOn,h.mono interior_subset⟩

lemma Sheen.shift_log {p : (ℕ → K) → Cloud e A} (hp : Sheen K p) (Kc : Venue K)
    {f : X → ℂ} (hf : HolOn f K) (hn : ∀ z ∈ K, f z ≠ 0) (s : ℝ) :
    Sheen K (fun x => H2.shift (s * Real.log ‖f (st e x)‖) (p x)) := by
  obtain ⟨h,hh,he⟩ := hp.glint
  have gl := glint_log hf hn
  refine ⟨?_,_, hh.add (gl.mul s),by simp [he]⟩
  let k (i : ℕ) := ⌊s / e.lam i⌋
  apply glow hp.pos _ (fun i z => f z ^ k i)
  · intro i z hz
    cases k i with
    | ofNat n => simpa using (hf z hz).fun_pow n
    | negSucc n => simpa using ((hf z hz).fun_pow (n+1)).fun_inv (pow_ne_zero _ (hn z hz))
  · exact fun i z hz => zpow_ne_zero _ (hn z hz)
  intro x
  simp only [norm_zpow,Real.log_zpow, ← mul_assoc]

  refine Tendsto.mul ?_ (Kc.tendsto_comp e x gl.cont)
  have l : Tendsto (fun i => s - e.lam i) (e.u : Filter ℕ) (𝓝 s) := by
    simpa using e.tendsto.const_sub s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun i => ?_)
    (fun i => ?_) <;> dsimp [k]
  · linarith [(div_lt_iff₀ (e.pos i)).mp (Int.lt_floor_add_one (s / e.lam i))]
  · linarith [(le_div_iff₀ (e.pos i)).mp (Int.floor_le (s / e.lam i))]

/-- A closed standard annulus of log width t. -/
def ann (t : ℝ) : Set ℂ := {z | ‖z‖ ∈ Icc 1 (Real.exp t)}

namespace ann

lemma venue (t : ℝ) : Venue (ann t) := by
  have hc : IsClosed (ann t) := isClosed_Icc.preimage continuous_norm
  refine ⟨(isCompact_closedBall (0:ℂ) (Real.exp t)).of_isClosed_subset hc
    (fun _ hz => mem_closedBall_zero_iff.mpr hz.2), ?_⟩
  intro h
  have : 0 ∈ ann t := h.symm ▸ mem_univ _
  have := this.1
  norm_num at this

variable {t : ℝ} {z : ℂ}

lemma ne (h : z ∈ ann t) : z ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le h.1)

lemma inner : z ∈ interior (ann t) ↔ 1 < ‖z‖ ∧ ‖z‖ < Real.exp t := by
  rw [show ann t = (ball 0 1)ᶜ ∩ closedBall 0 (Real.exp t) by ext; simp [ann],
    interior_inter, interior_compl, closure_ball _ one_ne_zero,
    interior_closedBall _ (Real.exp_pos _).ne']
  simp

lemma edge (h : z ∈ frontier (ann t)) : ‖z‖ = 1 ∨ ‖z‖ = Real.exp t := by
  obtain ⟨hm,hi⟩ := h
  rw [(venue t).compact.isClosed.closure_eq] at hm
  rw [inner] at hi
  rcases hm.1.eq_or_lt with e|l
  · exact .inl e.symm
  · exact .inr (le_antisymm hm.2 (not_lt.mp fun a => hi ⟨l,a⟩))

lemma log_mem (h : z ∈ ann t) : Real.log ‖z‖ ∈ Icc 0 t :=
  ⟨Real.log_nonneg h.1,(Real.log_le_iff_le_exp (norm_pos_iff.mpr (ne h))).mpr h.2⟩

lemma glint (t : ℝ) : Glint (ann t) (fun z => Real.log ‖z‖) :=
  glint_log (f:=id) (fun _ _ => holAt_id) (fun _ h => ne h)

lemma shift_pos {p : (ℕ → ann t) → Cloud e A} (hp : Sheen (ann t) p) (s : ℝ) :
    Sheen (ann t) (fun x => shift (s * Real.log ‖st e x‖) (p x)) :=
  hp.shift_log (f:=id) (venue t) (fun _ _ => holAt_id) (fun _ h => ne h) s

variable {s : ℝ} {u v : ℂ → Cloud e A}

/-- Linear distance bound from the two edges. -/
lemma linear_dist (hu : Silk (ann t) u) (hv : Silk (ann t) v)
    (h : ∀ z, ‖z‖ = 1 → u z = v z)
    (k : ∀ z, ‖z‖ = Real.exp t → dist (u z) (v z) ≤ s*t) :
    ∀ z ∈ ann t, dist (u z) (v z) ≤ s * Real.log ‖z‖ := by
  apply hu.maximum hv (venue t) ((glint t).mul s)
  intro z hz
  rcases edge hz with he|he
  · simp [he,h z he]
  · simpa [he] using k z he

/-- Linear order-shift bound from the two edges. -/
lemma linear_order (hu : Silk (ann t) u) (hv : Silk (ann t) v)
    (h : ∀ z, ‖z‖ = 1 → u z ≤ v z)
    (k : ∀ z, ‖z‖ = Real.exp t → u z ≤ shift (s*t) (v z)) :
    ∀ z ∈ ann t, u z ≤ shift (s * Real.log ‖z‖) (v z) := by
  intro z hz
  have hb (w : ℂ) (hw : w ∈ frontier (ann t)) :
      u w ≤ shift (s * Real.log ‖w‖) (v w) := by
    rcases edge hw with he|he
    · simpa [he] using h w he
    · simpa [he] using k w he
  simpa using (shift_pos hv.sheen s).compare hu.pos (venue t)
    (fun y hy => hb _ (isClosed_frontier.mem_of_tendsto
      ((venue t).tendsto ..) (.of_forall hy))) (fun _ => ⟨z,hz⟩)

end ann
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
