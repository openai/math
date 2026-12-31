module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig.Scene
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Contraction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig.Flight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.SeamJets

/-!
# Ancient solutions and periodic solutions

Exterior application of the contraction estimate. We prescribe a sequence
of small modifications of payload on blocks numbered into the past. We start
with zero sufficiently far in the past and propagate; contracting over a
rolling window of fixed size gives a uniform bound. Passing to the limit
on each block using classical compactness (at slightly lower order) gives
an ancient solution.

This gives the periodic case too, by a contraction argument applied at a
lower order to a difference. Finally we extract physical solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

noncomputable section

open scoped EO

open Set Filter Topology ER Cyl Cyl.Stow
open Wave hiding tube

variable {m : ℕ} {R a L : ℝ} {s₀ : Settings} {g₀ : TenF}
  (r : Rig m .supp R a L s₀ g₀)

local notation "W" => (strip a (a+L))

/-! ## Long-time bound

The central estimate `back_bound`: control the size of a return on a tail
of an ancient chain. This will serve twice:

* To construct the approximate solution one block at a time, controlling
  the returned Cauchy data.
* To prove matching of periodic seams: compare two solutions for the same
  payload (zero cost).
-/

variable {r} in
/-- Apply the contraction at the end of an (already ancient) chain. -/
theorem Contracts.back {N n : ℕ} {δ q D : ℝ} (h : r.Contracts n N δ q D)
    (hN : 0 < N) {i : ℕ} {ε : ℝ} (u : ℕ → TenF)
    (hc : ∀ j ≥ i, r.Shift n δ ε (u j))
    (hs : ∀ j ≥ i, ydata (u (j+1)) (a+L) = ydata (u j) a) :
    ynorm n (ydata (u i) (a+L)) ≤
      q * ynorm n (ydata (u (i+N)) (a+L)) + D*ε := by
  let f (k : ℕ) := i + (N - 1 - k)
  have hf k : i ≤ f k := Nat.le_add_right ..
  have key := h (fun k => u (f k))
    (fun k _ => hc _ (hf k)) (by
      intro k hk
      rw [show f k = f (k+1) + 1 by dsimp [f]; omega]
      exact hs _ (hf _))
  rw [show f (N-1) = i by simp [f], ← hs _ (hf 0),
    show f 0 + 1 = i + N by dsimp [f]; omega] at key
  exact key

theorem decay_sup {a : ℕ → ℝ} {i N : ℕ} {c M : ℝ}
    (hb : ∀ j ≥ i, a j ≤ M) (hc : ∀ j ≥ i, a j ≤ 1/2 * a (j+N) + c) :
    a i ≤ 2 * c := by
  let S := a '' Ici i
  have hs : BddAbove S := ⟨M, forall_mem_image.mpr hb⟩
  have le j (hj : i ≤ j) : a j ≤ sSup S := le_csSup hs (mem_image_of_mem _ hj)
  have h : sSup S ≤ 1/2 * sSup S + c :=
    csSup_le (nonempty_Ici.image a) <| forall_mem_image.mpr fun j hj =>
      (hc j hj).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le _ (le_trans hj (Nat.le_add_right ..))) (by norm_num)) le_rfl)
  exact (le i le_rfl).trans (by linarith only [h])

variable {r} in
theorem Shift.bound {n δ ε w} (h : r.Shift n δ ε w) :
    ynorm n (ydata w (a+L)) ≤ δ + δ := by
  obtain ⟨_, _, _, h, rfl⟩ := h
  have h₁ := h.light
  have h₂ := h.light'
  rw [data_sub h₁.reg h₂.reg r.right]
  exact ((h₁.path.has _ r.right).ynorm_sub_le (h₂.path.has _ r.right)).trans
    (add_le_add (h₁.bound _ r.right) (h₂.bound _ r.right))

/-- Many-step contraction gives a uniform estimate on each return at or
before the newest index i. Index increases into the past. -/
theorem back_bound {n : ℕ} (hn : 101 ≤ n) (hm : n ≤ m) (hd : Decay R a L s₀ g₀ n) :
    ∃ δ > 0, ∃ K, 1 ≤ K ∧ ∀ {ε i} (w : ℕ → TenF),
      (∀ j ≥ i, r.Shift n δ ε (w j)) →
      (∀ j ≥ i, ydata (w (j+1)) (a+L) = ydata (w j) a) →
      ynorm n (ydata (w i) (a+L)) ≤ K * ε := by
  obtain ⟨N, hN, δ, hδ, D, hD, c⟩ := r.contraction hn hm hd (show 0 < 1/2 by norm_num)
  refine ⟨δ, hδ, 2 * D, one_le_mul_of_one_le_of_one_le (by norm_num) hD, ?_⟩
  intro ε i w hw hs
  rw [mul_assoc]
  exact decay_sup (fun j hj => (hw j hj).bound) fun j hj =>
    c.back hN w (fun k hk => hw k (hj.trans hk)) (fun k hk => hs k (hj.trans hk))

/-! ## Histories with finite cutoff -/

/-- Backward construction where each next step is justified on the
basis of the entire preceding tail. -/
theorem backward {α : Type} (S : ℕ → α → α → Prop)
    (b : ℕ) (z : α) (hz : ∀ j ≥ b, S j z z)
    (next : ∀ i (w : ℕ → α), (∀ j > i, S j (w j) (w (j+1))) → ∃ x, S i x (w (i+1))) :
    ∃ w : ℕ → α, ∀ i, S i (w i) (w (i+1)) := by
  let Q i := ∃ w : ℕ → α, ∀ j ≥ i, S j (w j) (w (j+1))
  suffices Q 0 from this.imp fun _ h i => h i (Nat.zero_le _)
  refine Nat.decreasingInduction' (P := Q) ?_ (Nat.zero_le b) ⟨fun _ => z, hz⟩
  rintro i _ _ ⟨v, hv⟩
  obtain ⟨x, hx⟩ := next i _ hv
  let w := Function.update v i x
  have e j (h : i < j) : w j = v j := Function.update_of_ne h.ne' _ _
  refine ⟨w, fun j hj => ?_⟩
  rw [e (j+1) (by omega)]
  rcases hj.eq_or_lt with rfl | hl
  · rwa [show w i = x from Function.update_self ..]
  · rw [e _ hl]; exact hv j hl

variable {r} in
theorem Record.seed {y α w ε} (h : r.Record y α w)
    (hb : ynorm m (ydata w (a+L)) ≤ ε) : r.Seed ε (ydata w (a+L)) :=
  ⟨h.light.path.has _ r.right, hb, fun he =>
    (h.keeps he).data r.lt (h.light.reg.lower (by decide)) r.right⟩

/-! Some bookkeeping for thresholds. -/

public theorem threshold {P : ℝ → Prop} (h : ∀ᶠ d in 𝓝[>] 0, P d) : ∃ d > 0, P d :=
  ((eventually_mem_set.mpr self_mem_nhdsWithin).and h).exists

/-- Padding a smallness threshold to make room for a constant multiplier
on all smaller sizes. -/
@[expose] public def Pad (f : ℝ → ℝ) : Prop :=
  ∀ ⦃δ⦄, 0 < δ → ∀ᶠ d in 𝓝[>] 0, ∀ {x}, x ≤ d → f x ≤ δ

public theorem pad : Pad (fun x => x) := fun {_} h => by
  filter_upwards [Ioc_mem_nhdsGT h] with d hd x hx
  exact hx.trans hd.2

public theorem Pad.mul {f} (h : Pad f) {K : ℝ} (hk : 0 < K) : Pad (fun x => K * f x) :=
  fun {_} hd => (h (div_pos hd hk)).mono fun _ b {_} hx => (le_div_iff₀' hk).mp (b hx)

/-- Cut off the payload far in the past; start with the reference solution.
Construct block-by-block, with a rolling-window estimate for the terminal
Cauchy data. -/
theorem finite_history (hd : Decay R a L s₀ g₀ m) :
    ∃ d > 0, ∃ C > 0, ∀ (η : ℕ → ℝ) (p : ℕ → Payload) (b : ℕ),
      Antitone η → (∀ i, η i ≤ d) → (∀ i, r.Allows (η i) (p i)) →
      (∀ i ≥ b, p i = r.ref) →
      ∃ w : ℕ → TenF, ∀ i,
        r.Record (ydata (w (i+1)) (a+L)) (C * η i) (w i) ∧ r.Flight (p i) (w i) := by
  obtain ⟨δ, hδ, K, hK, est⟩ := r.back_bound ((by decide : 101 ≤ 300).trans r.order) le_rfl hd
  obtain ⟨σ, hσ, B, hB, hf⟩ := r.fly
  have hK' : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hl : 0 < B*K := by positivity
  refine threshold ?_
  filter_upwards [pad hδ, pad.mul hK' hσ, pad.mul hl hδ] with d small seed light
  refine ⟨B*K, hl, ?_⟩
  intro η p b hanti hη hp href
  have hn i := (hp i).nonneg
  refine backward (fun i w v =>
    r.Record (ydata v (a+L)) (B*K*η i) w ∧ r.Flight (p i) w) b 0 ?_ ?_
  · intro i hi
    rw [href i hi, data_zero]
    exact ⟨r.record_zero.mono (mul_nonneg hl.le (hn i)), r.allows_ref.flight_zero⟩
  · intro i w hw
    -- Contract on the preceding history, at the current payload scale.
    have term : ynorm m (ydata (w (i+1)) (a+L)) ≤ K * η i := by
      refine est w ?_ (fun j hj => (hw j hj).1.init.symm)
      intro j hj
      have le : i ≤ j := by omega
      exact (hw j hj).2.shift (small (hη i)) ((hp j).mono (hanti le))
        ((hw j hj).1.light.mono (light (hη j)))
    simp only [mul_assoc]
    exact hf (seed (hη i)) ((hp i).mono (le_mul_of_one_le_left (hn i) hK))
      ((hw _ (Nat.lt_succ_self _)).1.seed term)

/-! ## Passing to limits on each closed block

Classical compactness at one order lower, via `extract` on all spacetime,
extending fields classically from a finite slab first. To retain the
flight equation in the limit, we use convergence of readings (good
regularity of the fixed sensors in this regime).
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℋ (X 4 → E)} {u : X 4 → E} {D : Set (X 4)} {k : ℕ∞} {M : ℝ}

theorem point (h : JetsCv k D v u) {x} (hx : x ∈ D) : CvJet k v x u x :=
  h x (.all hx) x hx cv_const

theorem jbd_limit (h : JetsCv k D v u) (hb : Ev (JetsBd k v D M)) :
    JetsBd k u D M :=
  ⟨fun _ hx => (point h hx).reg, fun d hd _ hx =>
    le_of_tendsto ((point h hx).cv d hd).norm (hb.mono fun e => e.bound d hd _ hx)⟩

theorem jcv_lower (h : JetsCv k D v u) {l} (hl : l ≤ k) : JetsCv l D v u :=
  fun _ hx _ hy cx => (h _ hx _ hy cx).lower hl

variable [ProperSpace E] {b : ℝ} {n : ℕ}

theorem extend_jbd (hab : a < b) (hm : 0 ≤ M) (n : ℕ) :
    ∃ (e : (X 4 → E) → X 4 → E) (A : ℝ), ∀ f, JetsBd n f (strip a b) M →
      JetsBd n (e f) univ A ∧ EqOn (e f) f (strip a b) := by
  obtain ⟨_, hc⟩ := Cauchy.slab_cones hab
  have hsub := closure_minimal interior_subset (strip_closed a b)
  have ck (f : X 4 → E) (h : JetsBd n f (strip a b) M) : CKBd n f (strip a b) M :=
    .of_cOn hm (fun _ hx => h.smooth _ (hsub hx))
      (fun d hd _ hx => h.bound d (by exact_mod_cast hd) _ (interior_subset hx))
  have bridge (f : X 4 → E) A (h : CBd n f A) : JetsBd n f univ A :=
    ⟨fun _ _ => h.reg.contDiffAt, fun d hd _ _ => h.bound d (by exact_mod_cast hd) _⟩
  exact ⟨_, _, fun f h => ⟨bridge _ _ (hc.ckExtend_cb (ck f h)),
    (hc.ckExtend_eqOn f).mono subset_closure⟩⟩

theorem extract_strip (hab : a < b) (hm : 0 ≤ M)
    (h : Ev (JetsBd (n+1 : ℕ) v (strip a b) M)) :
    ∃ u, JetsCv n (strip a b) v u := by
  obtain ⟨e, A, he⟩ := extend_jbd (E := E) hab hm (n+1)
  obtain ⟨u, hu⟩ := extract (k := ↑n) (h.mono fun hv => (he _ hv).1)
    (fun _ _ _ => Ev.all (mem_univ _))
  refine ⟨u, ?_⟩
  intro x hx y _ hc
  have cv := hu x (.all (mem_univ _)) y (mem_univ _) hc
  have eq : Ev (JEq x n (e v) v) := by
    evt [h, hx]
    obtain ⟨jets, agree⟩ := he _ h
    exact (jets_strip_all hab (fun _ _ => jets.smooth _ (mem_univ _)) h.smooth agree hx).lower
      (by enat_omega)
  exact ⟨.of_ev (eq.mono JEq.right), cv.reg,
    fun d hd => (cv.cv d hd).congr_ev (eq.mono fun h => h.jets d hd)⟩

end

section

variable {u : ℋ TenF} {v : TenF} {x : X 4} {p : Payload}

theorem acceleration (p w x) : (r.recipe p).acc w x =
    r.sym.rhs (r.pack p x, r.read w) (second w x) := by
  rw [Recipe.acc, read_eq, QSym.acc, ← QSym.rhs_slots]
  rfl

theorem second_cv (h : CvJet 2 u x v x) : Cv (second u x) (second v x) := by
  simp only [second, ← SecondJet.fst]
  exact (SecondJet.at_cv (k := 0) h).fst.val

theorem acc_cv (h : CvJet 2 u x v x) (hc : Cv (r.read u) (r.read v))
    (hs : (r.pack p x).Safe (v x)) :
    Cv ((r.recipe p).acc u x) ((r.recipe p).acc v x) := by
  have reg : r.sym.Reg 0 (r.pack p x, r.read v) (Slot.lower (second v x) none) :=
    r.sym_reg hs _
  simp only [acceleration]
  exact (Cv.post ((cv_const.prodMk_nhds hc).prodMk_nhds (second_cv h))
    reg.rhs.continuousAt : _)

theorem limit_flight {μ} (hm : r.Margin μ) (hp : r.Allows μ p)
    (hc : JetsCv 2 W u v) (hb : ∀ x ∈ W, ‖v x‖ ≤ μ)
    (h : Ev (r.Flight p u)) : r.Flight p v where
  per t ht y k := by
    have cv z : Cv (slice u t z) (slice v t z) :=
      (point hc (x := X.cons t z) ht).val
    exact tendsto_nhds_unique_of_eventuallyEq (cv _) (cv _) (h.mono fun e => e.per t ht y k)
  reg _ hx := (point hc hx).reg
  solves x hx := by
    have cv := point hc hx
    have read := r.read_cv (jcv_lower hc (by decide)) (fun y hy => hm.safe_ref hy (hb y hy.1))
    exact tendsto_nhds_unique_of_eventuallyEq (cv.cv _ (by decide))
      (r.acc_cv cv read (hp.safe hm le_rfl hx (hb _ hx)))
      (h.mono fun e => e.solves x hx)
  keeps he _ hx hy :=
    Cv.mem_closed (point hc hx).val isClosed_singleton (h.mono fun e => e.keeps he _ hx hy)

theorem data_cv (h : JetsCv 2 W u v) {t} (ht : t ∈ Icc a (a+L)) :
    Cv (ydata u t) (ydata v t) := by
  have cv y := point h (x := X.cons t y) ht
  unfold ydata
  exact Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr (fun y => (cv y).val))
    (tendsto_pi_nhds.mpr (fun y => (cv y).cv [0] (by decide)))

end

theorem extract_flight {μ} (hm : r.Margin μ) {p} (hp : r.Allows μ p)
    {u : ℋ TenF} {α} (hα : 0 ≤ α) (hle : α ≤ μ)
    (hj : Ev (JetsBd (m-3 : ℕ) u W α)) (h : Ev (r.Flight p u)) :
    ∃ v, r.Good p α v ∧ JetsCv 2 W u v := by
  have := r.order
  obtain ⟨v, cv⟩ := extract_strip r.lt hα (n := m-4)
    (hj.mono fun j => j.lower (by enat_omega))
  have b := jbd_limit cv (hj.mono fun j => j.lower (by enat_omega))
  have c := jcv_lower cv (l := 2) (by enat_omega)
  exact ⟨v, ⟨r.limit_flight hm hp c (fun _ hx => (b.norm_le hx).trans hle) h, b⟩, c⟩

def Chain (a L : ℝ) (w : ℕ → TenF) : Prop :=
  ∀ i, ydata (w (i+1)) (a+L) = ydata (w i) a

/-- With payloads small (monotone envelope), an ancient chain of flights,
controlled through m−4 classical derivatives. -/
theorem ancient (hd : Decay R a L s₀ g₀ m) :
    ∃ d > 0, ∃ C > 0, ∀ (η : ℕ → ℝ) (p : ℕ → Payload),
      Antitone η → (∀ i, η i ≤ d) → (∀ i, r.Allows (η i) (p i)) →
      ∃ w, Chain a L w ∧ ∀ i, r.Good (p i) (C * η i) (w i) := by
  obtain ⟨δ, hδ, C, hC, hf⟩ := r.finite_history hd
  obtain ⟨μ, hμ, hm⟩ := r.margin
  refine threshold ?_
  filter_upwards [pad hδ, pad hμ, pad.mul hC hμ] with d cut allows jets
  refine ⟨C, hC, ?_⟩
  intro η p hanti hη hp
  let q b i := if b ≤ i then r.ref else p i
  have hq b i : r.Allows (η i) (q b i) := by
    unfold q
    split
    · exact r.allows_ref.mono (hp i).nonneg
    · exact hp i
  choose u hu using fun b => hf η (q b) b hanti (fun i => cut (hη i)) (hq b)
    (fun _ hi => ite_eq_left hi)
  -- Take the ultralimit b → ∞: extract on each closed block.
  have ev i : Ev (r.Flight (p i) (u Cur.n i)) := by
    refine (follows_n.ev (eventually_gt_atTop i)).mono ?_
    intro _ hi
    simpa only [q, ite_eq_right hi.not_ge] using (hu Cur.n i).2
  choose w hw cv using fun i => r.extract_flight hm ((hp i).mono (allows (hη i)))
    (mul_nonneg hC.le (hp i).nonneg) (jets (hη i)) (.all (hu Cur.n i).1.jets) (ev i)
  exact ⟨w, fun i => tendsto_nhds_unique_of_eventuallyEq (data_cv (cv _) r.right)
    (data_cv (cv _) r.left) (Ev.all (hu Cur.n i).1.init.symm), hw⟩

/-! ## Stationary payload gives periodic seams

With payload independent of the step index, any sufficiently small
ancient chain has periodic Cauchy seams. Compare the chain with its own
shift one slot; contract at lower order so we have classical control
with derivatives to spare.
-/

theorem light_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p w, r.Good p d w → Light a L (m-25) δ w := by
  have := r.order
  obtain ⟨C, hC, hb⟩ := yHas_of_jetBound (Ten ℝ) (m-25)
  have hK : 0 < (4 : ℝ)^(m-4) := by positivity
  filter_upwards [Ioc_mem_nhdsGT hδ, (pad.mul hK).mul hC hδ] with d hd small p w h
  have path := yPath_ydata r.lt (show 1 ≤ m-25 by omega)
    (h.jets.smooth.lower (by enat_omega)) h.flight.per
  refine ⟨(h.jets.lower (by enat_omega)).mono hd.2, path, ?_⟩
  intro t ht
  have has := path.has t ht
  have jet x := h.jets.jetBound (x := X.cons t x) ht
  apply le_trans _ (small le_rfl)
  exact (hb has.1.per has.2.per (fun x => (jet x).slice.lower (by omega))
    (fun x => ((jet x).pd 0 (by omega)).slice)).2

theorem loop (hd : Decay R a L s₀ g₀ (m-25)) :
    ∃ d > 0, ∀ p w, r.Allows d p → Chain a L w →
      (∀ i, r.Good p d (w i)) → ydata (w 0) (a+L) = ydata (w 0) a := by
  have := r.order
  obtain ⟨δ, hδ, K, _, est⟩ := r.back_bound (by omega) (by omega) hd
  refine threshold ?_
  filter_upwards [Ioc_mem_nhdsGT hδ, r.light_small hδ] with d hpos light p w hp hs hw
  have hle := hpos.2
  have comp i : r.Compare (m-25) δ 0 p (w i) (w (i+1)) :=
    ⟨⟨hp.mono hle, light _ _ (hw i), light _ _ (hw _),
      ((hw _).jets.lower (by enat_omega)).mono hle⟩,
      le_rfl, (hw i).flight, .inl (hw _).flight⟩
  have sub i {t} := data_sub (t := t) (comp i).light.reg (comp i).light'.reg
  have zero := est (i := 0) (fun i => w i - w (i+1))
    (fun i _ => ⟨_, _, _, comp i, rfl⟩)
    (fun i _ => by rw [sub _ r.right, sub _ r.left, hs i, hs (i+1)])
  rw [mul_zero] at zero
  rw [← hs 0, ← sub_eq_zero, ← sub _ r.right]
  exact ((comp 0).path.has _ r.right).ynorm_eq_zero.mp (le_antisymm zero (ynorm_nonneg ..))

/-! ## Extraction of physical solutions -/

variable {r}

namespace Splice

variable {b : ℝ} (q : r.Splice b)

/-- Successful flight in response to an input. Uniform d caps both payload
and flight size; sharper estimate for the physical output. -/
structure Hit (d : ℝ) (s : Settings) (v : TenF) (β : ℝ) (w : TenF) : Prop where
  allows : r.Allows d (q.load s v)
  good : r.Good (q.load s v) d w
  traced : q.Traced v w
  output : r.Output s v β (q.fill v w)

theorem hits (h : Decay R a L s₀ g₀ m) {d : ℝ} (hd : 0 < d) :
    ∃ δ > 0, ∃ C > 0, ∀ (η : ℕ → ℝ) (s : ℕ → Settings) (v : ℕ → TenF),
      Antitone η → (∀ i, η i ∈ Ioc 0 δ) → (∀ i, q.Input (η i) (s i) (v i)) →
      ∃ w, Chain a L w ∧ ∀ i, q.Hit d (s i) (v i) (C * η i) (w i) := by
  obtain ⟨S, hS, scene⟩ := q.scene
  obtain ⟨ε, hε, P, hP, prod⟩ := r.produce
  obtain ⟨σ, hσ, A, hA, anc⟩ := r.ancient h
  obtain ⟨μ, hμ, hm⟩ := r.margin
  have ps : 0 < S := by positivity
  have pp : 0 < P := by positivity
  -- scene size: S * η; payload size: e = P * (S * η); flight size: A * e.
  have pay : Pad _ := (pad.mul ps).mul pp
  refine threshold ?_
  filter_upwards [pad.mul ps hε, pad.mul ps hμ, pay hσ, pay hd, pay.mul hA hμ, pay.mul hA hd]
    with δ can core run small safe tiny
  refine ⟨S + A*(P*S), add_pos ps (mul_pos hA (mul_pos pp ps)), ?_⟩
  intro η s v ha he hi
  have room i := (he i).2
  have hs i := scene _ (he i).1 _ _ (hi i)
  let e := fun i => P * (S * η i)
  have hp i : r.Allows (e i) (q.load (s i) (v i)) :=
    prod _ ⟨mul_pos ps (he i).1, can (room i)⟩ _ _ (hs i)
  have ae : Antitone e := (ha.const_mul ps.le).const_mul pp.le
  obtain ⟨w, chain, good⟩ := anc e _ ae (fun i => run (room i)) hp
  refine ⟨w, chain, fun i => ?_⟩
  have out := q.output hm (core (room i)) (safe (room i)) (hs i) (good i)
  simp only [add_mul, mul_assoc]
  exact ⟨(hp i).mono (small (room i)),
    ⟨(good i).flight, (good i).jets.mono (tiny (room i))⟩,
    q.traced (hi i) out (good i).flight.reg, out⟩

/-- Ancient physical extension of a perturbed buffer sequence. -/
public theorem extend_ancient (h : Decay R a L s₀ g₀ m) :
    ∃ δ > 0, ∃ C > 0, ∀ (η : ℕ → ℝ) (s : ℕ → Settings) (v : ℕ → TenF),
      Antitone η → (∀ i, η i ∈ Ioc 0 δ) → (∀ i, q.Input (η i) (s i) (v i)) →
      Joins (ann b R) a L v →
      ∃ g, Joins (ball R) a L g ∧ ∀ i, r.Output (s i) (v i) (C * η i) (g i) := by
  obtain ⟨δ, hδ, C, hC, hf⟩ := q.hits h zero_lt_one
  refine ⟨δ, hδ, C, hC, fun η s v ha he hi hj => ?_⟩
  obtain ⟨w, hw, hit⟩ := hf η s v ha he hi
  exact ⟨_, fun i => (hit _).traced.seam (hit _).traced (hj i) (hw i),
    fun i => (hit i).output⟩

/-- Stationary input (periodic buffer): single physical output with matching
Cauchy data. -/
theorem loop_block
    (h : Decay R a L s₀ g₀ m) (h' : Decay R a L s₀ g₀ (m-25)) :
    ∃ δ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 δ, ∀ s v, q.Input ε s v → Periodic v L →
      ∃ u, r.Output s v (C * ε) u ∧ PairOn (ball R) (ydata u (a+L)) (ydata u a) := by
  obtain ⟨_, hd, seam⟩ := r.loop h'
  obtain ⟨δ, hδ, C, hC, hf⟩ := q.hits h hd
  refine ⟨δ, hδ, C, hC, fun ε he s v hi hp => ?_⟩
  obtain ⟨w, hw, hit⟩ := hf (fun _ => ε) (fun _ => s) (fun _ => v)
    antitone_const (fun _ => he) (fun _ => hi)
  refine ⟨_, (hit 0).output, (hit 0).traced.seam (hit 0).traced ?_
    (seam _ w (hit 0).allows hw (fun i => (hit i).good))⟩
  rw [periodic_data hp]
  exact PairOn.refl ..

end Splice
/-! ## Closing the seam

We show that any regular block solution with matching Cauchy data has
matching ordinary jets. At the two time ends no cap actuation is on, so
we can work with the base PDE.
-/

local notation "B" => (box R a L)
namespace Block

theorem shift_cons (a L : ℝ) (y : X 3) : X.cons a y + X.cons L 0 = X.cons (a+L) y := by
  rw [← X.cons_add, add_zero]
variable {k n : ℕ∞} {s : Settings} {u v : TenF} {x : X 4}

-- Prediction of ∂ₜ²u from the other slots in the base equation.

def predict (s : Settings) (u : TenF) (x : X 4) :=
  qsym.rhs (s.base.data x) (second u x)

theorem predict_shift (hp : s.Periodic L) (u) :
    predict s (shift L u) = shift L (predict s u) := by
  have per : shift L s.base.data = s.base.data := by simpa using (hp.base 1).data.shift_eq
  funext x
  have jet : second (shift L u) x = second u (x + X.cons L 0) := by
    funext i
    simp only [second, Slot.slots_pds, pds_shift]
    rfl
  change predict _ _ _ = predict _ _ _
  rw [predict, predict, jet]
  exact congrArg (qsym.rhs · _) (congrFun per x).symm

theorem predict_congr (hu : JEq x n (second u) (second v))
    (ht : Temporal (unpack (u x))) (hd : CAt n s.base.data x) :
    JEq x n (predict s u) (predict s v) :=
  ((JEq.refl hd).prodMk hu).post (((qsym_reg ht _).rhs (u := second u x)).lower le_top)

theorem second_eq (hu : JEq x n u v) (hd : ∀ i, JEq x n (pd i u) (pd i v))
    (hh : ∀ (i : Fin 3) j, JEq x n (pds [i.succ, j] u) (pds [i.succ, j] v)) :
    JEq x n (second u) (second v) := by
  refine JEq.pi (fun i => ?_)
  simp only [second, Slot.slots_pds]
  have h : JEq x n (pds i.word u) (pds i.word v) := by
    rcases i with ⟨(_|j)|⟨i, j⟩, _⟩
    · exact hu
    · exact hd j
    · exact hh i j
  exact h.post (CAt.pi_iff.mp (show CAt n (fun y => y) _ from contDiffAt_id) i.2)

variable (h : Block k R a L s u)
include h

theorem tt (hk : 2 ≤ k) (hx : x ∈ B) (he : response s.cap u x = 0) :
    pds [0, 0] u x = predict s u x := by
  have eq := h.solves x hx
  rw [Law.F, SecondJet.frozen _ (h.temporal x hx) ((h.field x hx).lower hk),
    h.cap.law, plus_f, he, addCap_zero, SecondJet.F, SecondJet.fst, sub_eq_zero] at eq
  exact eq

theorem base_data (hn : n+2 ≤ k) (hx : x ∈ B) : CAt n s.base.data x :=
  Ports.base_data (h.base.lower (by enat_omega)) hx

variable (hR : Radius R) (hlt : a < a+L)
include hR hlt

-- On either time edge actually have equality with the prediction, through
-- n derivatives. Cap actuation is off nearby; use density of the interior.

theorem edge (hn : n+2 ≤ k) (hx : x ∈ B) (he : x 0 = a ∨ x 0 = a+L) :
    JEq x n (pds [0, 0] u) (predict s u) := by
  have reg := h.field x hx
  refine JEq.of_closure (reg.pds _ hn) (predict_congr (.refl (second_reg (reg.lower hn)))
    (h.temporal x hx) (h.base_data hn hx)).left ?_
  obtain ⟨_, _, hc⟩ := h.channels
  have off : x ∉ interior B := by
    rw [interior_box]; rintro ⟨⟨l, r⟩, _⟩
    exact he.elim l.ne' r.ne
  have hz : response s.cap u =ᶠ[𝓝 x] 0 := response_zero_near u fun c hmem hx =>
    off ((hc.cap c hmem).actSupp hx)
  obtain ⟨S, hs, ho, hxS⟩ := mem_nhds_iff.mp hz
  have cl : x ∈ closure (interior B) := (hR.domain.regular_cyl hlt).symm ▸ hx
  refine closure_mono (interior_maximal ?_ (ho.inter isOpen_interior))
    (ho.inter_closure ⟨hxS, cl⟩)
  rintro y ⟨hy, hm⟩
  exact h.tt (by enat_omega) (interior_subset hm) (hs hy)

theorem seam (hp : s.Periodic L) (hs : PairOn (ball R) (ydata u (a+L)) (ydata u a)) :
    JetsSeam k (ball R) a (a+L) u := by
  suffices ∀ y ∈ ball R, JEq (X.cons a y) k u (shift L u) by
    intro d hd y hy
    rw [(this y hy).jets d hd, pds_shift, shift, shift_cons]
  have l y (hy : y ∈ ball R) : X.cons a y ∈ B :=
    ⟨left_mem_Icc.mpr hlt.le, by simpa only [X.tail_cons]⟩
  have r y (hy : y ∈ ball R) : X.cons a y + X.cons L 0 ∈ B := by
    rw [shift_cons]
    exact ⟨right_mem_Icc.mpr hlt.le, by simpa only [X.tail_cons]⟩
  refine jEq_seam ?_ (fun _ hy => h.field _ (l _ hy))
    (fun _ hy => (shift_cAt_iff ..).mpr (h.field _ (r _ hy))) ?_ ?_
  · rw [hR.domain.lip.closure_interior]; exact subset_closure
  · intro y hy
    rw [pd_shift, shift, shift, shift_cons]
    exact ⟨(hs.1 hy).symm, (hs.2 hy).symm⟩
  · -- Once the other slots match as jets, so do both predictions.
    intro j hj y hy hu hd hh
    have hy' := l _ hy
    refine (h.edge hR hlt hj hy' (.inl rfl)).trans
      ((predict_congr (second_eq hu hd hh) (h.temporal _ hy') (h.base_data hj hy')).trans ?_)
    rw [predict_shift hp, pds_shift]
    exact (h.edge hR hlt hj (r _ hy) (.inr rfl)).symm.pre
      (p := (· + X.cons L 0)) (contDiffAt_id.add contDiffAt_const)

end Block

/-! ## Carrying to the tube -/

-- Periodize from the cylinder, preserving agreement far out.

theorem periodize {k : ℕ} {u v : TenF} {b : ℝ} (hR : Radius R) (hL : 0 < L) (hb : b < R)
    (hu : COn k u B) (hs : JetsSeam k (ball R) a (a+L) u)
    (hp : Periodic v L) (hf : ∀ x, b ≤ rad x → u x = v x) :
    ∃ g, Periodic g L ∧ EqOn g u B ∧ COn k g B ∧ ∀ x, b ≤ rad x → g x = v x := by
  have reg : CylReg k .out (ball R) a (a+L) u := ⟨hu, nofun⟩
  obtain ⟨f, hreg, heq, hp'⟩ := reg.periodic hR.domain (lt_add_of_pos_right a hL) hs
  rw [add_sub_cancel_left] at hp'
  let g x := if rad x < R then f x else v x
  have p : Periodic g L := fun x => by simp only [g, rad_shift, hp' x, hp x]
  have e : EqOn g u B := by
    intro x hx
    unfold g
    split
    · exact heq hx
    · exact (hf x (hb.le.trans (le_of_not_gt ‹_›))).symm
  have far x (h : b ≤ rad x) : g x = v x := by
    by_cases hx : rad x < R
    · obtain ⟨y, hy, j, rfl⟩ := fold_box a hL (tube_mem.mpr hx.le)
      rw [p.int_mul j y, hp.int_mul j y, e hy, hf y (by simpa only [rad_shift] using h)]
    · exact ite_eq_right hx
  refine ⟨g, p, e, fun x hx => ?_, far⟩
  rcases lt_or_ge (rad x) R with h | h
  · apply (hreg.smooth x hx).congr_of_eventuallyEq
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hi => ite_eq_left hi
  · apply (hu x hx).congr_of_eventuallyEq
    exact (continuous_rad.continuousAt.eventually (le_mem_nhds (hb.trans_le h))).mono
      fun y hi => (far y hi).trans (hf y hi).symm

-- Any periodization actually solves the repeated law. Fold back to the
-- block, where channel agreement only needs matching fields on the block
-- (and the local equation can be transferred using matching jets).

theorem Block.solve_periodic {k s u g} (h : Block k R a L s u)
    (hR : Radius R) (hL : 0 < L) (hk : 2 ≤ k) (hs : s.Periodic L)
    (hp : Periodic g L) (hg : COn k g B) (he : EqOn g u B) :
    ∀ x ∈ tube R, (s.repeated a L).F g x = 0 := by
  intro x hx
  obtain ⟨y, hy, j, rfl⟩ := fold_box a hL hx
  have e := ((hs.move a hL j).F (ER.Match.of_eq (funext (hp.int_mul j)))).shift_eq
  refine (congrFun e y).trans (Eq.trans ?_ (h.solves y hy))
  have jet : JEq y k g u :=
    ⟨hg y hy, h.field y hy,
      fun _ hd => hR.domain.pds_cyl (lt_add_of_pos_right a hL) hg h.field he hd hy⟩
  have ht := h.temporal y hy
  have ht' : Temporal (unpack (g y)) := by rwa [he hy]
  obtain ⟨_, _, hc⟩ := h.channels
  rw [Law.F, Law.F,
    SecondJet.frozen _ ht' (jet.left.lower hk), SecondJet.frozen _ ht (jet.right.lower hk),
    SecondJet.congr (jet.lower hk),
    h.cap.repeated, h.cap.law, plus_f, plus_f, ((capRepeat hc hL).base g hy.1).eq_of_nhds,
    hc.cap_on.congr (he.mono interior_subset)]

theorem tube_jbd {k} {u v : TenF} {β} (hR : Radius R) (hL : 0 < L)
    (hu : JetsBd k u B β) (hp : Periodic v L) (hv : COn k v B) (he : EqOn v u B) :
    JetsBd k v (tube R) β where
  smooth x hx := by
    obtain ⟨y, hy, j, rfl⟩ := fold_box a hL hx
    have e : shift (j*L) v = v := funext (hp.int_mul j)
    rw [← shift_cAt_iff, e]
    exact hv y hy
  bound d hd x hx := by
    obtain ⟨y, hy, j, rfl⟩ := fold_box a hL hx
    rw [(periodic_pds hp d).int_mul j y,
      hR.domain.pds_cyl (lt_add_of_pos_right a hL) hv hu.smooth he hd hy]
    exact hu.bound d hd y hy

variable (r) in
@[expose] public def Result (s : Settings) (v g : TenF) : Prop :=
  Periodic g L ∧ COn (m-10 : ℕ) g (tube R) ∧
    (∀ x ∈ tube R, (s.repeated a L).F g x = 0) ∧
    (∀ x, r.tight ≤ rad x → g x = v x)

variable (r) in
include r in
theorem ref_tube : COn (m-10 : ℕ) g₀ (tube R) :=
  r.cycle.field.lower (by enat_omega)

theorem Output.finish {s v β u} (h : r.Output s v β u)
    (hd : PairOn (ball R) (ydata u (a+L)) (ydata u a))
    (hs : s.Periodic L) (hp : Periodic v L) :
    ∃ g, JetsBd (m-10 : ℕ) (g-g₀) (tube R) β ∧ r.Result s v g := by
  have hR := r.cycle.radius
  have hL := r.cycle.period
  obtain ⟨g, pg, he, hg, hf⟩ := periodize hR hL (r.small rfl) h.field
    (h.seam hR r.lt hs hd) hp h.far
  have jets : JetsBd (m-10 : ℕ) (g-g₀) (tube R) β :=
    tube_jbd hR hL h.jets (fun x => congrArg₂ (· - ·) (pg x) (r.cycle.periodic_g x))
      (fun x hx => (hg x hx).sub (r.ref_tube _ hx.2)) (fun _ hx => congrArg (· - _) (he hx))
  exact ⟨g, jets, pg, reg_of_sub r.ref_tube jets,
    h.solve_periodic hR hL (by have := r.order; enat_omega) hs pg hg he, hf⟩

/-- Extension of a periodic buffer, retaining convergence as perturbations
go to zero. -/
public theorem Splice.extend_periodic {b} (q : r.Splice b)
    (h : Decay R a L s₀ g₀ m) (h' : Decay R a L s₀ g₀ (m-25))
    {s : ℋ Settings} {v : ℋ TenF} (hs : Ev (s.Periodic L)) (hp : Ev (Periodic v L))
    (hi : ∀ ε > 0, Ev (q.Input ε s v)) :
    ∃ g : ℋ TenF, JetsCv (m-10 : ℕ) (tube R) g g₀ ∧ Ev (r.Result s v g) := by
  obtain ⟨δ, hδ, C, _, block⟩ := q.loop_block h h'
  obtain ⟨ε, ht, he⟩ := exists_tiny hi
  have e : Ev (∃ g, JetsBd (m-10 : ℕ) (g-g₀) (tube R) (C*ε) ∧ r.Result s v g) := by
    have small : Ev (ε ∈ Ioc 0 δ) := ht.pos.and (tiny_le ht hδ)
    evt [hs, hp, he, small]
    obtain ⟨_, hw, seam⟩ := block ε small s v he hp
    exact hw.finish seam hs hp
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp e
  have cv : Cv (C*ε) 0 := by simpa using ht.cv.const_mul C
  exact ⟨g, (JetDom.of_bd (hg.mono And.left)).cv cv r.ref_tube, hg.mono And.right⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig
