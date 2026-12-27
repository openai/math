module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CapPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountDefs

/-!
# Index conventions and samples

`σ` always denotes a counting `Scale`. In `shot σ`, take the limit
in `N` at fixed `n` and `R`, then in `R`, and finally in `n`.
Definitional iterated limits, temperature `t` innermost. Algorithms:

* `Shot`: `n`, then `R`, then `N`. Ultrafilter `shot σ`.
* `Tick`: add `t`. Ultrafilter `tick σ`.
* `Draw v`: add `ω`, indexing a specific local functional.
* `Sample v`: at each R,N a choice of supported asymptotic sample of
  local functionals at place `v`.
* `Site v`: a sample and a fixed `n`. At a Site use `Site.u`, on `Draw v`.

The type of samples carries a mean `sampleMean v` representing asymptotic
expectations for bounded observables. All individual samples are supported:
any upper bound on asymptotic expectations under arbitrary bounded reweightings
also bounds the sample limits (`Pick.bound`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open Filter Topology
open BSD.P2.Count (Scale)

structure Shot where
  n : ℕ
  R : ℕ+
  N : ℕ+

structure Tick extends Shot where
  t : Temp

/-- R,N. -/
abbrev Draft := ℕ+ × ℕ+

def Draft.shoot (n : ℕ) (d : Draft) : Shot := ⟨n, d.1, d.2⟩

def U (σ : Scale) (b : Shot) : ℝ := σ.k b.n * Real.sqrt (σ.s b.n * b.N / 2)

lemma U_pos (σ : Scale) (b : Shot) : 0 < U σ b := by
  unfold U
  have := σ.k_pos b.n
  have := σ.s_pos b.n
  positivity

def uMany : Ultrafilter ℕ+ := uTemp

lemma uMany_top : (uMany : Filter ℕ+) ≤ atTop := by
  rw [← tendsto_id']
  exact tendsto_atTop.2 fun b => uTemp_nat.eventually (eventually_ge_atTop (b : ℕ))

lemma uMany_real : Tendsto (fun x : ℕ+ => (x : ℝ)) uMany atTop := uTemp_real

def uDraft : Ultrafilter Draft :=
  uMany.bind (fun R => uMany.map (Prod.mk R))

def shot (σ : Scale) : Ultrafilter Shot :=
  σ.u.bind (fun n => uDraft.map (Draft.shoot n))

def tickAt (n : ℕ) : Ultrafilter Tick :=
  uDraft.bind (fun d => uTemp.map (Tick.mk (d.shoot n)))

def tick (σ : Scale) : Ultrafilter Tick :=
  (shot σ).bind (fun b => uTemp.map (Tick.mk b))

lemma eventually_shot {σ : Scale} {P : Shot → Prop} :
    (∀ᶠ b in (shot σ).toFilter, P b) ↔
      ∀ᶠ n in σ.f, ∀ᶠ R in uMany.toFilter, ∀ᶠ N in uMany.toFilter, P ⟨n,R,N⟩ := Iff.rfl

lemma eventually_tick {σ : Scale} {P : Tick → Prop} :
    (∀ᶠ i in (tick σ).toFilter, P i) ↔
      ∀ᶠ n in σ.f, ∀ᶠ i in (tickAt n).toFilter, P i := Iff.rfl

lemma tendsto_shot_n (σ : Scale) : Tendsto Shot.n (shot σ) σ.f :=
  fun s h => (eventually_shot (P := fun b => b.n ∈ s)).mpr
    ((eventually_mem_set.mpr h).mono fun _ h => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => h)

lemma tendsto_shot_R (σ : Scale) : Tendsto Shot.R (shot σ) uMany := by
  intro s h
  refine (eventually_shot (P := fun b => b.R ∈ s)).mpr ?_
  exact Eventually.of_forall fun _ => (eventually_mem_set.mpr h).mono fun _ h =>
    Eventually.of_forall fun _ => h

lemma tendsto_shot_N (σ : Scale) : Tendsto Shot.N (shot σ) uMany := by
  intro s h
  refine (eventually_shot (P := fun b => b.N ∈ s)).mpr ?_
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => h

lemma tendsto_U_N (σ : Scale) (n : ℕ) (R : ℕ+) :
    Tendsto (fun N => U σ ⟨n,R,N⟩) uMany atTop :=
  (Real.tendsto_sqrt_atTop.comp ((uMany_real.const_mul_atTop (σ.s_pos n)).atTop_div_const
    (by norm_num : (0:ℝ)<2))).const_mul_atTop (Nat.cast_pos.mpr (σ.k_pos n))

lemma tendsto_U_draft (σ : Scale) (n : ℕ) :
    Tendsto (fun d : Draft => U σ (d.shoot n)) uDraft atTop := by
  intro s h
  exact show ∀ᶠ R in uMany.toFilter, ∀ᶠ N in uMany.toFilter, U σ ⟨n,R,N⟩ ∈ s from
    Eventually.of_forall fun R => tendsto_U_N σ n R h

lemma tendsto_U (σ : Scale) : Tendsto (U σ) (shot σ) atTop := by
  intro s h
  refine (eventually_shot (P := fun b => U σ b ∈ s)).mpr ?_
  exact Eventually.of_forall fun n => tendsto_U_draft σ n h

lemma eventually_tick_shot {σ : Scale} {P : Tick → Prop} :
    (∀ᶠ i in (tick σ).toFilter, P i) ↔
      ∀ᶠ b in (shot σ).toFilter, ∀ᶠ t in uTemp.toFilter, P ⟨b,t⟩ := Iff.rfl

lemma eventually_tickAt {n : ℕ} {P : Tick → Prop} :
    (∀ᶠ i in (tickAt n).toFilter, P i) ↔
      ∀ᶠ d : Draft in uDraft.toFilter, ∀ᶠ t in uTemp.toFilter, P ⟨d.shoot n,t⟩ := Iff.rfl

lemma tick_shot (σ : Scale) : Tendsto Tick.toShot (tick σ) (shot σ) :=
  fun s h => (eventually_tick_shot (P := fun i => i.toShot ∈ s)).mpr
    ((eventually_mem_set.mpr h).mono fun _ h => Eventually.of_forall fun _ => h)

lemma tickAt_n (n : ℕ) : ∀ᶠ i in (tickAt n).toFilter, i.n = n :=
  eventually_tickAt.mpr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl)

lemma tickAt_t (n : ℕ) : Tendsto Tick.t (tickAt n) uTemp :=
  fun s h => (eventually_tickAt (P := fun i => i.t ∈ s)).mpr (Eventually.of_forall fun _ => h)

lemma tickAt_U (σ : Scale) (n : ℕ) :
    Tendsto (U σ ∘ Tick.toShot) (tickAt n) atTop := by
  intro s h
  refine (eventually_tickAt (P := fun i => U σ i.toShot ∈ s)).mpr ?_
  exact ((tendsto_U_draft σ n).eventually (eventually_mem_set.mpr h)).mono fun d hd =>
    Eventually.of_forall fun _ => hd

variable {F : Type} [Field F] [NumberField F] [Places F] (v : FPlace F)

abbrev Coin (t : Temp) : Type := (supply F).Ω v t

structure Toss where
  t : Temp
  ω : Coin v t

structure Draw extends Tick where
  ω : Coin v t

variable {v}

def Toss.draw (b : Shot) (x : Toss v) : Draw v := ⟨⟨b,x.t⟩,x.ω⟩

def ave (f : Toss v → ℝ) (t : Temp) : ℝ :=
  (supply F).mean v t fun ω => f ⟨t,ω⟩

lemma ave_dom {f : Toss v → ℝ} (h : Dom f) : Dom (ave f) := by
  obtain ⟨c,h⟩ := h
  exact ⟨_, fun _ => Mean.abs_le_of _ (fun _ => h _)⟩

lemma converges {ι : Type*} (u : Ultrafilter ι) {f : ι → ℝ}
    (h : ∃ C, ∀ᶠ i in u.toFilter, |f i| ≤ C) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
    (u.map f) (h.mono fun _ hi => abs_le.mp hi)
  change Tendsto f u (𝓝 x) at hx
  rwa [hx.limUnder_eq]

lemma converges_dom {ι : Type*} (u : Ultrafilter ι) {f : ι → ℝ} (h : Dom f) :
    Tendsto f u (𝓝 (limUnder u f)) :=
  converges u ⟨_, Eventually.of_forall h.choose_spec⟩

/-- Asymptotically full events. -/
def sure (v : FPlace F) : Filter (Toss v) where
  sets := {s | ∃ c : Toss v → ℝ, (∀ t, Dom (c ∘ Toss.mk t)) ∧ 0 ≤ c ∧
    Tendsto (ave c) uTemp (𝓝 0) ∧ ∀ x ∉ s, 1 ≤ c x}
  univ_sets := ⟨0, fun _ => .zero, le_rfl, by
    simp [show ave (v:=v) 0 = fun _ => 0 by ext; simp [ave]], by simp⟩
  sets_of_superset := by
    rintro s t ⟨c,h,p,l,b⟩ e
    exact ⟨c,h,p,l, fun x a => b x (mt (@e x) a)⟩
  inter_sets := by
    rintro s t ⟨c,h,p,l,b⟩ ⟨d,k,q,m,e⟩
    refine ⟨c+d, fun t => (h t).add (k t), add_nonneg p q, ?_, ?_⟩
    · rw [show ave (c+d) = ave c + ave d from funext fun t =>
        map_add ((supply F).mean v t) (c ∘ Toss.mk t) (d ∘ Toss.mk t)]
      simpa [← Pi.add_def] using l.add m
    · intro x hx
      rcases not_and_or.mp hx with h | h
      · exact le_add_of_le_of_nonneg (b x h) (q x)
      · exact le_add_of_nonneg_of_le (p x) (e x h)

/-- A supported ultralimit. -/
structure Pick (v : FPlace F) where
  u : Ultrafilter (Toss v)
  le : u.toFilter ≤ sure v

lemma Pick.temp (p : Pick v) : Tendsto Toss.t p.u.toFilter uTemp := by
  classical
  intro s h
  exact p.le (U := Toss.t ⁻¹' s) ⟨fun x => if x.t ∈ s then 0 else 1,
    fun t => Dom.const (if t ∈ s then 0 else 1), fun x => by simp; split <;> norm_num,
    tendsto_const_nhds.congr' ((eventually_mem_set.mpr h).mono fun t ht => by simp [ave, ht]),
    fun x hx => by simp [show x.t ∉ s from hx]⟩

/-- If the asymptotic mean exceeds `a` there is a supported ultrafilter
giving a limit at least `a`. -/
lemma exists_pick {f : Toss v → ℝ} (d : Dom f) {a : ℝ} (h : a < limUnder uTemp (ave f)) :
    ∃ p : Pick v, a ≤ limUnder p.u f := by
  let s := {x | a ≤ f x}
  have : (sure v ⊓ 𝓟 s).NeBot := by
    constructor
    intro eq
    obtain ⟨c,dc,p,l,b⟩ := inf_principal_eq_bot.mp eq
    let K := |d.choose| + |a|
    have hL := le_of_tendsto_of_tendsto' (converges_dom uTemp (ave_dom d))
      ((l.const_mul K).const_add a) (fun t => by
        let m := (supply F).mean v t
        change m (f ∘ Toss.mk t) ≤ a + K * m (c ∘ Toss.mk t)
        rw [← smul_eq_mul, ← map_smul, ← m.const a, ← map_add]
        refine m.mono (d.comp _) ((Dom.const _).add ((dc t).smul K)) ?_
        suffices ∀ x, f x ≤ a + K*c x by exact fun ω => this _
        intro x
        by_cases hx : a ≤ f x
        · calc f x ≤ a + K := by
                  dsimp [K]
                  linarith [d.choose_spec x, le_abs_self (f x), le_abs_self d.choose, neg_le_abs a]
               _ ≤ _ := by
                  gcongr
                  exact le_mul_of_one_le_right (by unfold K; positivity) (b x (not_not_intro hx))
        · exact (not_le.mp hx).le.trans
            (le_add_of_nonneg_right (mul_nonneg (by unfold K; positivity) (p x))))
    exact h.not_ge (by simpa using hL)
  let p : Pick v := ⟨Ultrafilter.of (sure v ⊓ 𝓟 s), (Ultrafilter.of_le _).trans inf_le_left⟩
  exact ⟨p, ge_of_tendsto (converges_dom p.u d)
    (le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right))⟩

instance : Nonempty (Pick v) :=
  (exists_pick (v:=v) .zero (sub_one_lt _)).nonempty

/-- Choices independently at each draft. -/
abbrev Sample (v : FPlace F) := Draft → Pick v

structure Site (v : FPlace F) where
  n : ℕ
  sample : Sample v

def Site.u (z : Site v) : Ultrafilter (Draw v) :=
  uDraft.bind fun d => (z.sample d).u.map (Toss.draw (d.shoot z.n))

lemma Site.eventually {z : Site v} {P : Draw v → Prop} :
    (∀ᶠ i in z.u.toFilter, P i) ↔
      ∀ᶠ d in uDraft.toFilter, ∀ᶠ x in (z.sample d).u.toFilter, P (x.draw (d.shoot z.n)) :=
  Iff.rfl

lemma Site.tick (z : Site v) : Tendsto Draw.toTick z.u.toFilter (tickAt z.n) := by
  intro s h
  refine Site.eventually.mpr ?_
  filter_upwards [eventually_tickAt.mp (eventually_mem_set.mpr h)] with d hd
  exact (z.sample d).temp.eventually hd

section SampleMean

def sampleLimit (f : Draft → Toss v → ℝ) (s : Sample v) :=
  limUnder uDraft fun d => limUnder (s d).u (f d)

lemma sample_tendsto {C : ℝ} {f : Draft → Toss v → ℝ}
    (h : ∀ d x, |f d x| ≤ C) (s : Sample v) :
    Tendsto (fun d => limUnder (s d).u (f d)) uDraft (𝓝 (sampleLimit f s)) :=
  converges_dom uDraft ⟨C, fun d => le_of_tendsto_of_tendsto'
    ((converges_dom (s d).u ⟨_, h d⟩).abs) tendsto_const_nhds (h d)⟩

lemma Site.tendsto {Y : Type*} [TopologicalSpace Y]
    (z : Site v) {f : Draw v → Y} {g : Draft → Y} {a : Y}
    (h : Tendsto g uDraft (𝓝 a))
    (k : ∀ᶠ d in uDraft.toFilter, Tendsto (f ∘ Toss.draw (d.shoot z.n)) (z.sample d).u (𝓝 (g d))) :
    Tendsto f z.u (𝓝 a) := by
  intro s hs
  obtain ⟨b, hb, o, m⟩ := mem_nhds_iff.mp hs
  refine Site.eventually.mpr ?_
  filter_upwards [k, h.eventually (eventually_mem_set.mpr (o.mem_nhds m))] with d k hd
  exact k (mem_of_superset (o.mem_nhds hd) hb)

private theorem exists_sampleMean (v : FPlace F) :
    ∃ m : Mean (Sample v), ∀ (C : ℝ) (f : Draft → Toss v → ℝ), (∀ d x, |f d x| ≤ C) →
      Tendsto (fun d => limUnder uTemp (ave (f d))) uDraft (𝓝 (m (sampleLimit f))) := by
  let I := {f : Draft → Toss v → ℝ // ∃ C, ∀ d x, |f d x| ≤ C}
  let target (i : I) d := limUnder uTemp (ave (i.val d))
  have dom (i : I) d : Dom (i.val d) := ⟨_, i.property.choose_spec d⟩
  have at_target (i : I) d : Tendsto (ave (i.val d)) uTemp (𝓝 (target i d)) :=
    converges_dom uTemp (ave_dom (dom i d))
  have converges_target (i : I) :
      Tendsto (target i) uDraft (𝓝 (limUnder uDraft (target i))) :=
    converges_dom uDraft ⟨_, fun d => le_of_tendsto_of_tendsto' (at_target i d).abs
      tendsto_const_nhds fun t => Mean.abs_le_of _ (fun ω => i.property.choose_spec d _)⟩
  refine (Mean.exists_eq (fun i : I => sampleLimit i.val)
    (fun i => limUnder uDraft (target i)) ?_ ?_).elim ?_
  · intro i
    obtain ⟨C,h⟩ := i.property
    refine ⟨C, fun s => le_of_tendsto_of_tendsto' (sample_tendsto h s).abs tendsto_const_nhds ?_⟩
    exact fun d => le_of_tendsto_of_tendsto' ((converges_dom _ (dom i d)).abs) tendsto_const_nhds (h d)
  · intro A _ g p x hx
    by_contra! h
    -- For each draft pick a supported sample reversing (up to slack)
    -- the inequality on this finite family.
    let w d (b : Pick v) := ∑ a, p a * limUnder b.u ((g a).val d)
    have ex (d : Draft) : ∃ b, (∑ a, p a * target (g a) d) + x/2 ≤ w d b := by
      let f := ∑ a, p a • (g a).val d
      have D : Dom f := (bounded _).sum_mem fun a _ => (dom _ _).smul _
      have m : Tendsto (ave f) uTemp (𝓝 (∑ a, p a * target (g a) d)) := by
        convert tendsto_finsetSum _ (fun a _ => (at_target (g a) d).const_mul (p a)) using 1
        ext t
        let L := ((supply F).mean v t).map (Toss.mk t)
        change L f = ∑ a, p a * L ((g a).val d)
        simp [f]
      obtain ⟨b,hb⟩ := exists_pick D (show (∑ a, p a * target (g a) d) + x/2 < _
        from m.limUnder_eq.symm ▸ by linarith)
      have l : Tendsto f b.u (𝓝 (w d b)) := by
        convert
          tendsto_finsetSum Finset.univ
            (fun a _ => (converges_dom b.u (dom (g a) d)).const_mul (p a)) using 1
        ext; simp [f,Finset.sum_apply]
      exact ⟨b, hb.trans_eq l.limUnder_eq⟩
    choose s hs using ex
    have L := le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum Finset.univ fun a _ => (converges_target (g a)).const_mul (p a)).add_const (x/2))
      (tendsto_finsetSum Finset.univ
        fun a _ => (sample_tendsto (g a).property.choose_spec s).const_mul (p a))
      hs
    specialize hx s
    simp only [mul_sub, Finset.sum_sub_distrib] at hx
    linarith
  · intro m hm
    refine ⟨m, fun C f h => ?_⟩
    exact hm ⟨f,C,h⟩ ▸ converges_target ⟨f,C,h⟩

@[no_expose] def sampleMean (v : FPlace F) : Mean (Sample v) := (exists_sampleMean v).choose

theorem sampleMean_eq (n : ℕ) {f : Draw v → ℝ} (h : Dom f) :
    Tendsto (fun d : Draft => limUnder uTemp (ave (f ∘ Toss.draw (d.shoot n))))
      uDraft (𝓝 (sampleMean v (fun s => limUnder (Site.mk n s).u f))) := by
  let g (d : Draft) := f ∘ Toss.draw (d.shoot n)
  have eq (s : Sample v) :
      limUnder (Site.mk n s).u f = sampleLimit g s :=
    ((Site.mk n s).tendsto (sample_tendsto (f:=g) (fun _ _ => h.choose_spec _) s)
      (Eventually.of_forall fun _ => converges_dom _ (h.comp _))).limUnder_eq
  simp_rw [eq]
  exact (exists_sampleMean v).choose_spec _ g (fun _ _ => h.choose_spec _)
end SampleMean

section Bound

structure Reweight (v : FPlace F) where
  mean : ∀ t, Mean (Coin v t)
  bound : ℝ
  pos : 0 < bound
  dom : ∀ t f, Dom f → 0 ≤ f → mean t f ≤ bound * (supply F).mean v t f

def Reweight.sub (r : Reweight v) : Submean F := ⟨v,r.mean,r.bound,r.pos,r.dom⟩

private lemma condition {Ω : Type} (m : Mean Ω) (w : Ω → ℝ)
    (hw : 0 ≤ w) (le : w ≤ 1) {c : ℝ} (pos : 0 < c) (lc : c ≤ 1) :
    ∃ m' : Mean Ω,
      (∀ f, Dom f → 0 ≤ f → m' f ≤ c⁻¹ * m f) ∧
      (c ≤ m w → ∀ a f, Dom f → (∀ i, w i ≠ 0 → a ≤ f i) → a ≤ m' f) := by
  by_cases h : c ≤ m w
  · have d : Dom w := Dom.zero.sandwich Dom.one hw le
    have l := pos.trans_le h
    let M : Mean Ω := {
      toFun f := (m w)⁻¹ * m (w * f)
      map_add' f g := by simp [mul_add]
      map_smul' a f := by simp [mul_left_comm]
      one' := by simpa using inv_mul_cancel₀ l.ne'
      nonneg' := by
        intro f df hf
        exact mul_nonneg (by positivity)
          (m.nonneg (d.mul df) (fun i => mul_nonneg (hw i) (hf i)))
    }
    refine ⟨M, ?_, ?_⟩
    · intro f df hf
      calc M f ≤ (m w)⁻¹ * m f :=
            mul_le_mul_of_nonneg_left (m.mono (d.mul df) df
              fun i => mul_le_of_le_one_left (hf i) (le i)) (by positivity)
           _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ pos h) (m.nonneg df hf)
    · intro _ a f df e
      change a ≤ (m w)⁻¹ * m (w * f)
      rw [le_inv_mul_iff₀ l, mul_comm, ← smul_eq_mul, ← map_smul]
      refine m.mono (d.smul _) (d.mul df) fun i => ?_
      change a * w i ≤ w i * f i
      by_cases z : w i = 0
      · simp [z]
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (e i z) (hw i)
  · exact ⟨m, fun f df hf => le_mul_of_one_le_left (m.nonneg df hf) ((one_le_inv₀ pos).mpr lc),
      fun hc => (h hc).elim⟩

lemma Pick.exists_above (p : Pick v) {f : Toss v → ℝ}
    (d : ∀ᶠ t in uTemp.toFilter, Dom (f ∘ Toss.mk t)) {a : ℝ}
    (h : ∀ᶠ x in p.u.toFilter, a ≤ f x) :
    ∃ r : Reweight v, ∀ᶠ t in uTemp.toFilter, a ≤ r.mean t (f ∘ Toss.mk t) := by
  classical
  let w (x : Toss v) : ℝ := if a ≤ f x then 1 else 0
  have hw : 0 ≤ w := by intro; dsimp [w]; split <;> norm_num
  have lw : w ≤ 1 := by intro; dsimp [w]; split <;> norm_num
  have dw : Dom w := Dom.zero.sandwich Dom.one hw lw
  have l := converges_dom uTemp (ave_dom dw)
  have pos : 0 < limUnder uTemp (ave w) := by
    by_contra! h'
    have e := le_antisymm h' (ge_of_tendsto' l fun t =>
      Mean.nonneg _ (dw.comp _) (fun ω => hw _))
    rw [e] at l
    have j : ∀ᶠ x in p.u.toFilter, ¬ a ≤ f x :=
      p.le ⟨w, fun _ => dw.comp _, hw, l, fun x hx => by
        simp [w,show a ≤ f x from not_not.mp hx]⟩
    obtain ⟨_,hx,hj⟩ := (h.and j).exists
    exact hj hx
  obtain ⟨c,cpos,k⟩ := exists_between pos
  have lc : c ≤ 1 := k.le.trans (le_of_tendsto' l fun t =>
    Mean.le _ (dw.comp _) (fun ω => lw _))
  choose m j reach using fun t => condition ((supply F).mean v t)
    (w ∘ Toss.mk t) (fun ω => hw _) (fun ω => lw _) cpos lc
  refine ⟨⟨m,_,inv_pos.mpr cpos,j⟩, ?_⟩
  filter_upwards [l.eventually (lt_mem_nhds k),d] with t tpos dt
  apply reach t tpos.le _ _ dt
  simp [w]

lemma Pick.bound (p : Pick v) {f : Toss v → ℝ}
    (d : Dom f) {c : ℝ}
    (h : ∀ r : Reweight v, limUnder uTemp (fun t => r.mean t (f ∘ Toss.mk t)) ≤ c) :
    limUnder p.u f ≤ c := by
  by_contra! j
  obtain ⟨a,k,l⟩ := exists_between j
  obtain ⟨r,e⟩ := p.exists_above (Eventually.of_forall fun _ => d.comp _)
    ((converges_dom p.u d).eventually (le_mem_nhds l))
  exact k.not_ge ((ge_of_tendsto (converges_dom uTemp
    ⟨_, fun t => Mean.abs_le_of (r.mean t) (fun ω => d.choose_spec (Toss.mk t ω))⟩) e).trans (h r))

lemma Pick.vanish (p : Pick v) {f : Toss v → ℝ}
    (d : ∀ t, Dom (f ∘ Toss.mk t)) (pos : 0 ≤ f)
    (l : Tendsto (ave f) uTemp (𝓝 0)) :
    Tendsto f p.u (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun x => ha.trans_le (pos x),
    fun a ha => ?_⟩
  refine p.le ⟨a⁻¹ • f, fun t => (d t).smul _, fun x => mul_nonneg (by positivity) (pos x),
    ?_, fun x h => (le_inv_mul_iff₀ ha).mpr (by simpa using (show a ≤ f x from not_lt.mp h))⟩
  have E : ave (a⁻¹ • f) = fun t => a⁻¹ * ave f t :=
    funext fun t => map_smul ((supply F).mean v t) _ (f ∘ Toss.mk t)
  rw [E]
  simpa using l.const_mul a⁻¹
end Bound

section Thermal

open BSD.Flat

variable {d : Type} [Fintype d] (atlas : AdelicAtlas (supply F).toSampling d)

/-- In any supported sample, for a fixed everywhere-integral tensor,
the local pressures tend to the geometric one. -/
lemma Pick.tensor (p : Pick v) (a : Ten (Space Base d) F) (h : ∀ w, a.BasicAt w) :
    Tendsto (fun x : Toss v => (atlas.loc v x.t x.ω).real (a.mapCoeff (CPlus.embed v)))
      p.u (𝓝 (atlas.geo.real a)) := by
  have nz : (a.mapCoeff (CPlus.embed v)).NZ ↔ a.NZ := by
    rw [Ten.nz_iff,Ten.nz_iff]
    exact exists_congr fun i => show CPlus.embed v (a.val i) ≠ 0 ↔ _ by simp
  by_cases ha : a.NZ
  swap
  · have hm : ¬ (a.mapCoeff (CPlus.embed v)).NZ := mt nz.mp ha
    simp [TF.real_eq_zero _ ha, TF.real_eq_zero _ hm]
  let c := atlas.geo.real a
  let f (x : Toss v) := (atlas.loc v x.t x.ω).real (a.mapCoeff (CPlus.embed v))
  let g x := c - f x
  have D (t) : Dom (g ∘ Toss.mk t) :=
    (Dom.const c).sub (atlas.loc_dom v t _)
  have P : 0 ≤ g := by
    intro x
    apply sub_nonneg.mpr
    unfold c f
    rw [← WithBot.coe_le_coe, TF.coe_real _ ha, TF.coe_real _ (nz.mpr ha)]
    exact atlas.loc_le _ _ _ _ (h v)
  have L : Tendsto (ave g) uTemp (𝓝 0) := by
    have K : Tendsto (fun t : Temp => a.logHeight / t / wf v) uTemp (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=a.logHeight)).div_atTop uTemp_real).div_const (wf v)
    refine squeeze_zero (fun t => Mean.nonneg _ (D t) (fun _ => P _)) (fun t => ?_) K
    change (supply F).mean v t ((fun _ => c) - f ∘ Toss.mk t) ≤ _
    rw [map_sub,Mean.const,le_div_iff₀ (wf_pos v),mul_comm]
    have := atlas.formula t a ha {v} (fun w _ => h w)
    rw [Finset.sum_singleton] at this
    exact this
  have := (p.vanish D P L).const_sub c
  simpa only [g,sub_sub_cancel,sub_zero] using this

lemma Site.tensor (z : Site v) (σ : Scale) (a : Ten (Space Base d) F) (h : ∀ w, a.BasicAt w) :
    Tendsto (fun i : Draw v =>
        (atlas.loc v i.t i.ω).real
          ((a.push (Space.dilate (U σ i.toShot))).mapCoeff (CPlus.embed v))
          / U σ i.toShot)
      z.u (𝓝 (atlas.geo.real a)) := by
  refine z.tendsto tendsto_const_nhds (Eventually.of_forall fun b => ?_)
  let L := U σ (b.shoot z.n)
  have hL : 0 < L := U_pos _ _
  have := ((z.sample b).tensor atlas (a.push (Space.dilate L)) h).div_const L
  rw [atlas.geo_homogeneous hL, mul_div_cancel_left₀ _ hL.ne'] at this
  exact this

end Thermal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
