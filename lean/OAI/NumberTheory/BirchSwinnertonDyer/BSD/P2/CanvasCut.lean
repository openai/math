module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Realizing jet cuts via Taylor matrices
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Topology

namespace Count

variable {σ : Scale}

theorem cost_zero_iff_delta {I A : ℕ → Type} [∀ n, Finite (I n)]
    [∀ n, AddCommGroup (A n)] (x : ∀ n, I n → A n) :
    cost σ x = 0 ↔ ∀ᶠ r in pairs σ I, delta x r = 0 := by
  simp only [delta, sub_eq_zero, cost_zero_iff_pairs]

theorem delta_run {I A B : ℕ → Type} [∀ n, Fintype (A n)]
    {K : Type} [Ring K] (M : ∀ n, Matrix (B n) (A n) K) (x : Lists I A K) (r) :
    delta (run M x) r = (M r.n).mulVec (delta x r) :=
  (Matrix.mulVec_sub ..).symm

theorem roomRead_eq_zero {F : Level} {p : Pole} {c : Coords σ}
    {I : Index} {x : Lists I c} (hp : p.Valid F) (hx : BB σ F p x) :
    roomRead c F p I x = 0 ↔ cost σ x = 0 := by
  rw [← roomRead_zero hp, roomRead_eq hp hx BB.zero, sub_zero]

theorem in_kernel_roomMap {F : Level} {p q : Pole} {c d : Coords σ}
    {M : Mat c d} {I : Index} {x : Lists I c}
    (hp : p.Valid F) (hq : q.Valid F)
    (hM : MatBound σ F (q-p) M) (hx : BB σ F p x) :
    In (roomRead c F p I x) (kernelSubobject (roomMap c d F p q M)) ↔
    ∀ᶠ r in pairs σ I, (M r.n).mulVec (delta x r) = 0 := by
  rw [in_kernel, roomMap_read hp hq hM hx, roomRead_eq_zero hq (hM.run hx)]
  simp only [cost_zero_iff_delta, delta_run]

end Count

namespace Canvas

@[expose] def Rows (C : Canvas) (m : ℕ → ℕ) (t : ℝ) : Prop :=
  Tendsto (fun n => (m n : ℝ) / n.factorial) C.u.f (𝓝 t)

theorem Rows.nonneg {C : Canvas} {m t} (h : C.Rows m t) : 0 ≤ t :=
  ge_of_tendsto' h fun _ => by positivity

theorem Rows.rows (C : Canvas) (t) : C.Rows (Canvas.rows t) t⁺ :=
  tendsto_rows C.u _

theorem Rows.sub {C : Canvas} {m m' : ℕ → ℕ} {s t}
    (h : C.Rows m s) (h' : C.Rows m' t) :
    C.Rows (fun n => m n - m' n) (s-t)⁺ := by
  apply ((Filter.Tendsto.sub h h').max tendsto_const_nhds).congr
  intro n
  rw [← sub_div, ← zero_div (n.factorial : ℝ), max_div_div_right (by positivity)]
  congr 1
  dsimp only
  rcases le_total (m n) (m' n) with he|he
  · rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr he)), Nat.sub_eq_zero_of_le he]
    simp
  · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr he)), Nat.cast_sub he]

end Canvas

/-- Uniform growth bound for Taylor matrices with bounded normalized degrees and row counts.
The pole can be taken valid at every level. -/
theorem Pencil.bound_coeff_term (P : Pencil) [P.IsArith] (x : P.Point) (D : ℝ) :
    ∃ p : Pole, (∀ F, p.Valid F) ∧ 0 ≤ p ∧
      ∀ (k : ℕ) (v : AbsPlace) (m : P.Mon) (j : ℕ),
        ((j : ℝ) + P.weight m + 1 ≤ k * D) →
        v.abs (PowerSeries.coeff j (P.term x m)) ≤ Real.exp ((k : ℝ) * p (.inl v)) := by
  have ht : ∃ p : Pole, p.IsPin ∧ 0 ≤ p ∧ ∀ (v : AbsPlace) (m : P.Mon) (n : ℕ),
      v.abs (PowerSeries.coeff n (P.term x m)) ≤
        Real.exp (((n:ℝ) + P.weight m + 1) * p (.inl v)) := by
    exact P.exists_term_bound x
  obtain ⟨p,-,-,h⟩ := ht
  obtain ⟨b,hv,hb,he⟩ := p.exists_valid_envelope
  refine ⟨D⁺ • b, fun F => (hv F).smul _, smul_nonneg (posPart_nonneg _) hb, ?_⟩
  intro k v m j hj
  refine (h v m j).trans (Real.exp_le_exp.mpr ?_)
  rw [Pole.smul_apply, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (he v) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_left
      (le_posPart D) (by positivity))) (hb _))

namespace Canvas

variable {C : Canvas} {ι : Type} [DecidableEq ι] {P : ι → Pencil} {a : ι → ℚ}
  {i : ι} {b : (P i).Point} {p : Pole} {m m' : ℕ → ℕ} {s t : ℝ}

variable (a) in
theorem matrix_bound [(P i).IsArith] (hb : (P i).GoodPoint b C.F) (D : ℝ) :
    ∃ p : Pole, p.Valid C.F ∧ 0 ≤ p ∧
      ∀ {m t} (_ : C.Rows m t) (_ : t ≤ D) (u : ℕ → ℕ),
        MatBound (C.scale ι) C.F p (fun n => matrix P a i b n (u n) (m n - u n)) := by
  obtain ⟨p,hv,hp,h⟩ := (P i).bound_coeff_term b (D + 1 + ((a i)⁺ : ℚ))
  refine ⟨p,hv _,hp,?_⟩
  intro m t hm ht u
  apply Bound.of_exact
  have ht' : t < D+1 := by linarith
  filter_upwards [Tendsto.eventually_le_const ht' hm] with n hn
  rintro ⟨j,k⟩
  change Exact _ _ _ _ (matrix _ _ _ _ _ _ _ j k)
  rcases matrix_entry P a i b n (u n) (m n - u n) j k with hz|he
  · rw [hz]; exact Exact.zero
  rw [he]
  refine ⟨hb.term _ _, fun v => h n.factorial v _ _ ?_⟩
  rw [(k i).2, add_right_comm, mul_add]
  apply add_le_add
  · have hj : ((u n + j.1.val : ℕ) : ℝ) + 1 ≤ m n := by
      exact_mod_cast (show u n + j.1.val + 1 ≤ m n by omega)
    rw [mul_comm]
    exact hj.trans ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mp hn)
  · rw [mul_comm, degrees, ← Pencil.power_posPart]
    exact (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (P i).deg_pos)).trans
      ((P i).power_upper (posPart_nonneg _) _)

variable [Fintype ι]

theorem JetTest.unique (hp : p.Valid C.F) {U V}
    (h : C.JetTest P a p i b m U) (h' : C.JetTest P a p i b m V) : U = V := by
  apply eq_of_in
  intro I x
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hp x
  exact (h I x hx).trans (h' I x hx).symm

theorem JetTest.jetCut (hp : p.Valid C.F) {U} (h : C.JetTest P a p i b m U) :
    C.jetCut P a p i b m = U := by
  have he : ∃ U, C.JetTest P a p i b m U := ⟨U,h⟩
  rw [Canvas.jetCut, _root_.dite_eq_left he]
  exact unique hp he.choose_spec h

/-- Any bounded family of matrices testing vanishing at depth m identifies
the jet cut as a kernel. -/
theorem jetTest_kernel {d : Coords (C.scale ι)} {q : Pole} {M : Mat (C.coords P a) d}
    (hp : p.Valid C.F) (hq : q.Valid C.F) (hM : MatBound (C.scale ι) C.F (q-p) M)
    (he : ∀ᶠ n in C.u.f, ∀ z, Vanish P (degrees P a n) i b (m n) z ↔ (M n).mulVec z = 0) :
    C.JetTest P a p i b m (kernelSubobject (roomMap (C.coords P a) d C.F p q M)) := by
  intro I x hx
  rw [in_kernel_roomMap hp hq hM hx]
  apply eventually_congr
  filter_upwards [(pairs_tendsto (C.scale ι) I).eventually he] with r hr
  exact (hr _).symm

variable [(P i).IsArith]

theorem jetTest_jetCut (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) (hm : C.Rows m t) :
    C.JetTest P a p i b m (C.jetCut P a p i b m) := by
  obtain ⟨q,hq,-,h⟩ := matrix_bound a hb t
  let d := C.window P a i hm
  let M : Mat (C.coords P a) d := fun n => matrix P a i b n 0 (m n)
  have hM : MatBound (C.scale ι) C.F (p+q-p) M := by
    rw [add_sub_cancel_left]
    exact h hm le_rfl (fun _ => 0)
  have ht := jetTest_kernel (i := i) (b := b) (m := m) hp (hp.add hq) hM
    (Eventually.of_forall fun _ _ => vanish_matrix ..)
  rwa [ht.jetCut hp]

theorem in_jetCut (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) (hm : C.Rows m t)
    {I : Index} {x : Lists I (Box P a)} (hx : BB (C.scale ι) C.F p x) :
    In (C.read P a p I x) (C.jetCut P a p i b m) ↔
      ∀ᶠ r in pairs (C.scale ι) I, Vanish P (degrees P a r.n) i b (m r.n) (delta x r) :=
  jetTest_jetCut hp hb hm I x hx

/-- One-sided continuity bound. -/
theorem dirDist_jetCut (a : ι → ℚ) (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) (D : ℝ) :
    ∃ K : ℝ, ∀ {m m' : ℕ → ℕ} {s t : ℝ}, C.Rows m s → C.Rows m' t → t ≤ D →
      dirDist (C.jetCut P a p i b m) (C.jetCut P a p i b m') ≤ (t-s)⁺ * K := by
  obtain ⟨q,hq,-,h⟩ := matrix_bound a hb D
  refine ⟨volume (fun j : {j // j ≠ i} => a j)⁺ / (C.F.degree * C.c)
    * C.F.degree * (p+q).width⁺, ?_⟩
  intro m m' s t hm hm' ht
  let d := C.window P a i (hm'.sub hm)
  let M : Mat (C.coords P a) d := fun n => matrix P a i b n (m n) (m' n - m n)
  have hM : MatBound (C.scale ι) C.F (p+q-p) M := by
    rw [add_sub_cancel_left]; exact h hm' ht m
  let f := roomMap (C.coords P a) d C.F p (p+q) M
  let U := C.jetCut P a p i b m
  let V := C.jetCut P a p i b m'
  have he : U ⊓ kernelSubobject f ≤ V := by
    apply le_of_in
    intro I x
    obtain ⟨x,hx,rfl⟩ := roomRead_surj hp x
    rw [in_inf, in_kernel_roomMap hp (hp.add hq) hM hx,
      in_jetCut hp hb hm hx, in_jetCut hp hb hm' hx]
    rintro ⟨hu,hk⟩
    exact (hu.and hk).mono fun _ ⟨h₁,h₂⟩ => vanish_extend _ _ _ _ _ h₁ h₂
  calc
    dirDist U V ≤ dirDist U (kernelSubobject f) :=
      sub_le_sub_left (size_mono (le_inf inf_le_left he)) _
    _ ≤ rk f := by
      rw [dirDist_eq_size_sup_sub, sub_le_iff_le_add', size_kernel_add_rk]
      exact size_le_len _
    _ ≤ _ := (rk_le_len_target f).trans (by rw [len_room, volume_window]; exact le_of_eq (by ring))

theorem jetCut_le (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F)
    (hm : C.Rows m s) (hm' : C.Rows m' t) (h : t ≤ s) :
    C.jetCut P a p i b m ≤ C.jetCut P a p i b m' := by
  obtain ⟨K,hK⟩ := dirDist_jetCut a hp hb t
  apply dirDist_eq_zero.mp
  apply le_antisymm _ (dirDist_nonneg ..)
  simpa [posPart_of_nonpos (sub_nonpos.mpr h)] using hK hm hm' le_rfl

theorem jetCut_eq (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F)
    (hm : C.Rows m t) (hm' : C.Rows m' t) :
    C.jetCut P a p i b m = C.jetCut P a p i b m' :=
  le_antisymm (jetCut_le hp hb hm hm' le_rfl) (jetCut_le hp hb hm' hm le_rfl)

theorem continuous_jetCut (a : ι → ℚ) (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) :
    Continuous (fun t => C.jetCut P a p i b (rows t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨K,hK⟩ := dirDist_jetCut a hp hb (t⁺+1)
  have hc : Tendsto (fun s => (t⁺-s⁺)⁺ * K + (s⁺-t⁺)⁺ * K) (𝓝 t) (𝓝 0) := by
    have h : Continuous (fun s => (t⁺-s⁺)⁺ * K + (s⁺-t⁺)⁺ * K) := by
      simp_rw [posPart_def]; fun_prop
    simpa using h.tendsto t
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hc
  have ht : t⁺ < t⁺+1 := by simp
  have hp' : Continuous (fun s : ℝ => s⁺) := continuous_id.max continuous_const
  filter_upwards [(hp'.tendsto t).eventually_le_const ht] with s hs
  rw [dist_eq_dirDist_add]
  exact add_le_add (hK (.rows _ _) (.rows _ _) ht.le) (hK (.rows _ _) (.rows _ _) hs)

theorem jetCut_zero (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) :
    C.jetCut P a p i b (rows 0) = ⊤ := by
  apply top_unique
  apply le_of_in
  intro I x _
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hp x
  rw [in_jetCut hp hb (.rows _ _) hx]
  exact Eventually.of_forall fun _ => by rw [rows_of_nonpos le_rfl]; exact vanish_zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
