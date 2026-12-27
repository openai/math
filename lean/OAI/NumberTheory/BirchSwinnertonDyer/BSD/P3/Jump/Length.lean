module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass

/-!
## Valuation length: additivity and comparisons
Given a chain, refine along a third submodule; this can only increase
its score. Consequently the supremal score is additive on intervals.
We also compare lengths via linear maps. No presentations or coherence
are needed here (even for arbitrary lattices).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
open BSD.Common.Hodge
open scoped ENNReal

variable (p : Nat.Primes) {K : Type*} [NormedField K] [IsUltrametricDist K]
  {M : Type*} [AddCommGroup M] [Module (LocalInt K) M]
  {N : Type*} [AddCommGroup N] [Module (LocalInt K) N]
  {A B C : Submodule (LocalInt K) M}

@[simp] theorem vNN_one : vNN p (1 : LocalInt K) = 0 := by
  simp [vNN]
  exact ENNReal.ofReal_zero

theorem vNN_mul (x y : LocalInt K) :
    vNN p (x * y) = vNN p x + vNN p y := by
  have hx := (valp_nonneg p).mpr x.property
  have hy := (valp_nonneg p).mpr y.property
  unfold vNN
  rw [show ↑(x * y) = (x : K) * y from rfl, AddValuation.map_mul]
  generalize (valp p) (x : K) = a at *
  generalize (valp p) (y : K) = b at *
  cases a <;> cases b <;> simp [← WithTop.coe_add] at *
  exact ENNReal.ofReal_add hx hy

theorem vHeight_le {c : LocalInt K} (h : ∀ x ∈ B, c • x ∈ A) :
    vHeight p A B ≤ vNN p c := iInf₂_le c h

@[simp] theorem vHeight_self (A : Submodule (LocalInt K) M) :
    vHeight p A A = 0 :=
  by
    apply le_zero_iff.mp
    rw [← vNN_one (K := K) p]
    apply vHeight_le
    simp

/-- Refine the interval along C. -/
theorem vHeight_split (h : A ≤ B) (C : Submodule (LocalInt K) M) :
    vHeight p A B ≤ vHeight p (A ⊓ C) (B ⊓ C) +
      vHeight p (A ⊔ C) (B ⊔ C) := by
  simp only [vHeight, ENNReal.add_iInf]
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun c hc => le_iInf₂ fun d hd => ?_
  rw [← vNN_mul]
  apply vHeight_le
  intro x hx
  obtain ⟨y, hy, z, hz, eq⟩ :=
    Submodule.mem_sup.mp (hc x (Submodule.mem_sup_left hx))
  have hz' : z ∈ B := by
    rw [show z = c • x - y by rw [← eq]; abel]
    exact B.sub_mem (B.smul_mem c hx) (h hy)
  rw [mul_smul, ← eq, smul_add]
  exact A.add_mem (A.smul_mem d hy) (hd z ⟨hz',hz⟩).1

variable {p} {s : ℝ≥0∞}

theorem VChain.le (h : VChain p A B s) : A ≤ B := by
  induction h with
  | atom h => exact h
  | trans _ _ ih jh => exact ih.trans jh

theorem VChain.eq_zero (h : VChain p A B s) (e : B ≤ A) : s = 0 := by
  induction h with
  | atom h => rw [le_antisymm h e, vHeight_self]
  | trans h g ih jh => rw [ih (g.le.trans e), jh (e.trans h.le), add_zero]

theorem VChain.le_length (h : VChain p A B s) : s ≤ vLength p A B :=
  le_iSup₂_of_le s h le_rfl

theorem vLength_le (h : ∀ r, VChain p A B r → r ≤ s) :
    vLength p A B ≤ s := iSup₂_le h

theorem vLength_eq_iSup :
    vLength p A B = ⨆ x : {s // VChain p A B s}, x.val :=
  le_antisymm (vLength_le fun r h => le_iSup_of_le ⟨r,h⟩ le_rfl)
    (iSup_le fun x => x.property.le_length)

variable (p)

@[simp] theorem vLength_self (A : Submodule (LocalInt K) M) :
    vLength p A A = 0 :=
  le_zero_iff.mp (vLength_le fun _ h => (h.eq_zero le_rfl).le)

theorem vHeight_le_length (h : A ≤ B) :
    vHeight p A B ≤ vLength p A B :=
  (VChain.atom h).le_length

theorem vLength_add_le (h : A ≤ B) (g : B ≤ C) :
    vLength p A B + vLength p B C ≤ vLength p A C := by
  have : Nonempty {s // VChain p A B s} := ⟨⟨_,.atom h⟩⟩
  have : Nonempty {s // VChain p B C s} := ⟨⟨_,.atom g⟩⟩
  rw [vLength_eq_iSup, vLength_eq_iSup, ENNReal.iSup_add]
  apply iSup_le
  intro x
  rw [ENNReal.add_iSup]
  exact iSup_le fun y => (x.property.trans y.property).le_length

theorem vLength_mono {D : Submodule (LocalInt K) M} (h : A ≤ B) (g : B ≤ C)
    (i : C ≤ D) : vLength p B C ≤ vLength p A D :=
  calc
    _ ≤ vLength p A C := le_add_self.trans (vLength_add_le p h g)
    _ ≤ _ := le_self_add.trans (vLength_add_le p (h.trans g) i)

theorem vLength_split (C : Submodule (LocalInt K) M) :
    vLength p A B ≤ vLength p (A ⊓ C) (B ⊓ C) +
      vLength p (A ⊔ C) (B ⊔ C) := by
  apply vLength_le
  intro r hr
  induction hr with
  | atom h =>
    exact (vHeight_split p h C).trans
      (add_le_add (vHeight_le_length p (inf_le_inf_right _ h))
        (vHeight_le_length p (sup_le_sup_right h _)))
  | trans h g ih jh =>
    refine (add_le_add ih jh).trans ?_
    rw [add_add_add_comm]
    exact add_le_add
      (vLength_add_le p (inf_le_inf_right _ h.le) (inf_le_inf_right _ g.le))
      (vLength_add_le p (sup_le_sup_right h.le _) (sup_le_sup_right g.le _))

theorem vLength_add (h : A ≤ B) (g : B ≤ C) :
    vLength p A B + vLength p B C = vLength p A C := by
  refine le_antisymm (vLength_add_le p h g) ?_
  simpa only [inf_of_le_left h, inf_of_le_right g,
    sup_of_le_right h, sup_of_le_left g] using
      vLength_split (A := A) (B := C) p B

theorem vLength_exchange (A B : Submodule (LocalInt K) M) :
    vLength p (A ⊓ B) B = vLength p A (A ⊔ B) := by
  apply le_antisymm
  · simpa [sup_comm B A, inf_comm B A] using
      vLength_split (A := A ⊓ B) (B := B) p A
  · simpa using vLength_split (A := A) (B := A ⊔ B) p B

theorem vLength_modular {Z : Submodule (LocalInt K) M} (h : Z ≤ A) (g : Z ≤ B) :
    vLength p Z A + vLength p Z B =
      vLength p Z (A ⊔ B) + vLength p Z (A ⊓ B) := by
  rw [← vLength_add p (le_inf h g) inf_le_right,
    ← vLength_add p h le_sup_left, vLength_exchange, add_comm
      (vLength p Z (A ⊓ B)), add_assoc]

section comparison

variable {D E : Submodule (LocalInt K) N}

/-- Move a chain along an order map that detects annihilators. -/
theorem vLength_le_transfer (h : A ≤ B)
    (F : Submodule (LocalInt K) M → Submodule (LocalInt K) N)
    (mono : Monotone F) (hA : D ≤ F A) (hB : F B ≤ E)
    (tr : ∀ X Y, A ≤ X → X ≤ Y → Y ≤ B →
      ∀ c : LocalInt K, (∀ y ∈ F Y, c • y ∈ F X) → ∀ y ∈ Y, c • y ∈ X) :
    vLength p A B ≤ vLength p D E := by
  have aux {X Y : Submodule (LocalInt K) M} {r} (chain : VChain p X Y r)
      (hX : A ≤ X) (hY : Y ≤ B) : r ≤ vLength p (F X) (F Y) := by
    induction chain with
    | atom g =>
      apply le_trans _ (vHeight_le_length p (mono g))
      exact le_iInf₂ fun c hc => vHeight_le p (tr _ _ hX g hY c hc)
    | trans i j ih jh =>
      exact (add_le_add (ih hX (j.le.trans hY)) (jh (hX.trans i.le) hY)).trans
        (vLength_add_le p (mono i.le) (mono j.le))
  exact vLength_le fun _ g => (aux g le_rfl le_rfl).trans
    (vLength_mono p hA (mono h) hB)

/-- Detect the interval via mapped coordinates. -/
theorem vLength_le_detect (f : M →ₗ[LocalInt K] N) (h : A ≤ B) (g : D ≤ E)
    (maps : ∀ y ∈ B, f y ∈ E)
    (det : ∀ y ∈ B, f y ∈ D → y ∈ A) :
    vLength p A B ≤ vLength p D E := by
  refine vLength_le_transfer p h (fun X => D ⊔ X.map f)
    (fun _ _ hi => sup_le_sup le_rfl (Submodule.map_mono hi)) le_sup_left
    (sup_le g (Submodule.map_le_iff_le_comap.mpr fun y hy => maps y hy)) ?_
  intro X Y hX hXY hY c hc y hy
  have hb := hc (f y) (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨y,hy,rfl⟩))
  obtain ⟨d,hd,z,hz,e⟩ := Submodule.mem_sup.mp hb
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
  rw [← sub_add_cancel (c • y) x]
  refine X.add_mem (hX (det _ ?_ ?_)) hx
  · exact B.sub_mem (B.smul_mem c (hY hy)) (hY (hXY hx))
  · rw [map_sub, map_smul, ← e, add_sub_cancel_right]
    exact hd

/-- Realize the interval via lifts. -/
theorem vLength_le_lift (f : N →ₗ[LocalInt K] M) (h : A ≤ B) (g : D ≤ E)
    (maps : ∀ y ∈ D, f y ∈ A)
    (lift : ∀ x ∈ B, ∃ y ∈ E, f y - x ∈ A) :
    vLength p A B ≤ vLength p D E := by
  refine vLength_le_transfer p h (fun X => E ⊓ X.comap f)
    (fun _ _ hi => inf_le_inf le_rfl (Submodule.comap_mono hi))
    (le_inf g fun y hy => maps y hy) inf_le_left ?_
  intro X Y hX hXY hY c hc x hx
  obtain ⟨y,hy,hy'⟩ := lift x (hY hx)
  have hfy : f y ∈ Y := by
    simpa using Y.add_mem (hXY (hX hy')) hx
  have : f (c • y) ∈ X := (hc y ⟨hy,hfy⟩).2
  rw [map_smul] at this
  simpa only [smul_sub, sub_sub_cancel] using X.sub_mem this (X.smul_mem c (hX hy'))

end comparison

section pi

variable {ι : Type*} {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  [∀ i, Module (LocalInt K) (X i)] {P Q : ∀ i, Submodule (LocalInt K) (X i)}

theorem vLength_pi_coord (h : ∀ i, P i ≤ Q i) (i : ι)
    (e : ∀ j, j ≠ i → P j = Q j) :
    vLength p (Submodule.pi Set.univ P) (Submodule.pi Set.univ Q) =
      vLength p (P i) (Q i) := by
  classical
  have mono := (Submodule.pi_mono (s := Set.univ) (fun i _ => h i))
  apply le_antisymm
  · refine vLength_le_detect p (LinearMap.proj i) mono (h i)
      (fun y hy => hy i trivial) ?_
    intro y hy hyi j _
    by_cases he : j = i
    · subst j; exact hyi
    · change y j ∈ P j
      rw [e j he]
      exact hy j trivial
  · refine vLength_le_lift p (LinearMap.proj i) (h i) mono
      (fun y hy => hy i trivial) ?_
    intro x hx
    refine ⟨Pi.single i x, ?_, by simp⟩
    intro j _
    by_cases he : j = i
    · subst j; simpa
    · simp [he]

theorem vLength_pi [Fintype ι] (h : ∀ i, P i ≤ Q i) :
    vLength p (Submodule.pi Set.univ P) (Submodule.pi Set.univ Q) =
      ∑ i, vLength p (P i) (Q i) := by
  classical
  let T (s : Finset ι) i := if i ∈ s then Q i else P i
  have aux (s : Finset ι) :
      vLength p (Submodule.pi Set.univ P) (Submodule.pi Set.univ (T s)) =
      ∑ i ∈ s, vLength p (P i) (Q i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show T ∅ = P from funext fun i => by simp [T]]
      simp
    | @insert i s hi ih =>
      have e : ∀ j, j ≠ i → T s j = T (insert i s) j := by
        intro j ne
        simp [T, ne]
      have h₁ : ∀ j, P j ≤ T s j := by
        intro j; unfold T; split
        · exact h j
        · exact le_rfl
      have h₂ : ∀ j, T s j ≤ T (insert i s) j := by
        intro j
        by_cases he : j = i
        · subst j; simpa [T, hi] using h i
        · exact (e j he).le
      rw [← vLength_add p (Submodule.pi_mono fun j _ => h₁ j)
        (Submodule.pi_mono fun j _ => h₂ j), ih, vLength_pi_coord p h₂ i e,
        add_comm, Finset.sum_insert hi]
      simp [T, hi]
  specialize aux Finset.univ
  rwa [show T Finset.univ = Q from funext fun i => by simp [T]] at aux

end pi

theorem valp_rat_exists (q : ℚ) : ∃ x : Cp p, valp p x = ↑(q : ℝ) := by
  let π : Cp p := p.val
  have hπ : π ≠ 0 := by dsimp [π]; exact_mod_cast p.prop.ne_zero
  have hπv : -Real.log ‖π‖ / Real.log p.val = 1 :=
    WithTop.coe_injective ((valp_of_ne_zero p hπ).symm.trans (valp_p p))
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ q.num) q.den_pos
  have hx' : x ≠ 0 := by
    intro e
    rw [e, zero_pow q.den_pos.ne'] at hx
    exact zpow_ne_zero _ hπ hx.symm
  refine ⟨x, ?_⟩
  rw [valp_of_ne_zero p hx', Rat.cast_def]
  apply congrArg _
  apply (eq_div_iff (by positivity)).mpr
  have h := congrArg (fun z => Real.log ‖z‖) hx
  simp only [norm_pow, Real.log_pow, norm_zpow, Real.log_zpow] at h
  calc
    _ = -(q.den * Real.log ‖x‖) / Real.log p.val := by ring
    _ = (q.num : ℝ) * (-Real.log ‖π‖ / Real.log p.val) := by rw [h]; ring
    _ = _ := by rw [hπv, mul_one]

theorem valp_between {a b : ℝ} (h : a < b) :
    ∃ (x : Cp p) (r : ℝ), valp p x = (r : WithTop ℝ) ∧ a < r ∧ r < b := by
  obtain ⟨q,hq⟩ := exists_rat_btwn h
  obtain ⟨x,hx⟩ := valp_rat_exists p q
  exact ⟨x, _, hx, hq⟩

theorem mem_valModule {x : K} {b : ℝ} :
    x ∈ valModule p K b ↔ ↑b ≤ valp p x := Iff.rfl

theorem valModule_anti : Antitone (valModule p K) :=
  fun _ _ h _ hx => (WithTop.coe_le_coe.mpr h).trans hx

/-- Submodule membership is monotone in valuation. -/
theorem mem_of_val_le {A : Submodule (LocalInt K) K} {x y}
    (hx : x ∈ A) (h : valp p x ≤ valp p y) : y ∈ A := by
  rw [valp_le_valp_iff] at h
  by_cases hx' : x = 0
  · simp [hx'] at h; exact h ▸ A.zero_mem
  have hv : ‖y / x‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hx')).mpr h
  have := A.smul_mem (⟨_,hv⟩ : LocalInt K) hx
  change y / x * x ∈ A at this
  rwa [div_mul_cancel₀ _ hx'] at this

section unit
variable {p}
variable {P Q : Submodule (LocalInt (Cp p)) (Cp p)} {a b : ℝ}

private structure Edge (P : Submodule (LocalInt (Cp p)) (Cp p)) (a : ℝ) : Prop where
  lower : P ≤ valModule p (Cp p) a
  mem {x} : ↑a < valp p x → x ∈ P

private theorem Edge.ge (hP : Edge P a) (h : P ≤ valModule p (Cp p) b) : b ≤ a := by
  by_contra! lt
  obtain ⟨x,r,hx,ha,hb⟩ := valp_between p lt
  have k := (mem_valModule p).mp (h (hP.mem (x := x) (by simpa [hx])))
  simp [hx] at k
  exact hb.not_ge k

private theorem Edge.exists_between {U} (hP : Edge P a) (hQ : Edge Q b)
    (h : P ≤ U) (g : U ≤ Q) : ∃ t, Edge U t := by
  let S := {r | U ≤ valModule p (Cp p) r}
  have bd : BddAbove S := ⟨a, fun _ hr => hP.ge (h.trans hr)⟩
  have ne : S.Nonempty := ⟨b, g.trans hQ.lower⟩
  refine ⟨sSup S, ?_, ?_⟩
  · intro x hx
    have H r (hr : r ∈ S) : ↑r ≤ valp p x := hr hx
    rw [mem_valModule]
    generalize valp p x = v at *
    cases v
    · exact le_top
    · exact WithTop.coe_le_coe.mpr (csSup_le ne fun r hr => WithTop.coe_le_coe.mp (H r hr))
  · intro x hx
    obtain ⟨r,hr,hx'⟩ := _root_.exists_between hx
    lift r to ℝ using (hx'.trans_le le_top).ne
    by_contra bad
    apply hr.not_ge
    refine WithTop.coe_le_coe.mpr (le_csSup bd ?_)
    intro y hy
    rw [mem_valModule]
    by_contra! lt
    exact bad (mem_of_val_le p hy (lt.trans hx').le)

private theorem Edge.height_le (hP : Edge P a) (hQ : Edge Q b) (h : P ≤ Q) :
    vHeight p P Q ≤ ENNReal.ofReal (a - b) := by
  have hab := sub_nonneg.mpr (hP.ge (h.trans hQ.lower))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have : a - b < a - b + (ε : ℝ) := lt_add_of_pos_right _ (by exact_mod_cast hε)
  obtain ⟨x,r,hx,hr,hr'⟩ := valp_between p this
  let c : LocalInt (Cp p) := ⟨x, (valp_nonneg p).mp (by rw [hx]; exact WithTop.coe_le_coe.mpr (hab.trans hr.le))⟩
  refine le_trans (vHeight_le (c := c) p ?_) ?_
  · intro y hy
    apply hP.mem
    change _ < valp p (x * y)
    rw [AddValuation.map_mul, hx]
    have h' : ↑a < (r : WithTop ℝ) + (b : WithTop ℝ) := by
      rw [← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by linarith)
    exact h'.trans_le (add_le_add le_rfl (hQ.lower hy))
  · unfold vNN
    rw [show (c : Cp p) = x from rfl, hx]
    change ENNReal.ofReal r ≤ _
    simpa only [ENNReal.ofReal_add hab (show (0:ℝ) ≤ ε by positivity),
      ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hr'.le

private theorem Edge.height_ge (hP : Edge P a) (hQ : Edge Q b) :
    ENNReal.ofReal (a - b) ≤ vHeight p P Q := by
  refine le_iInf₂ fun c hc => ?_
  unfold vNN
  cases hval : valp p c.val with
  | top => exact le_top
  | coe r =>
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! lt
    obtain ⟨y,t,hy,hb,ht⟩ := valp_between p (show b < a - r by linarith)
    have H : (a : WithTop ℝ) ≤ valp p (c.val * y) :=
      hP.lower (hc y (hQ.mem (by simpa [hy])))
    rw [AddValuation.map_mul, hy, hval, ← WithTop.coe_add, WithTop.coe_le_coe] at H
    linarith

private theorem Edge.chain_le {s} (chain : VChain p P Q s)
    (hP : Edge P a) (hQ : Edge Q b) : s ≤ ENNReal.ofReal (a - b) := by
  induction chain generalizing a b with
  | atom h => exact hP.height_le hQ h
  | trans f g ih jh =>
    obtain ⟨t,ht⟩ := hP.exists_between hQ f.le g.le
    refine (add_le_add (ih hP ht) (jh ht hQ)).trans ?_
    rw [← ENNReal.ofReal_add, sub_add_sub_cancel]
    · exact sub_nonneg.mpr (hP.ge (f.le.trans ht.lower))
    · exact sub_nonneg.mpr (ht.ge (g.le.trans hQ.lower))

variable (p)

private theorem edge_valModule (r : ℝ) : Edge (valModule p (Cp p) r) r :=
  ⟨le_rfl, fun h => h.le⟩

theorem vLength_valModule (h : b ≤ a) :
    vLength p (valModule p (Cp p) a) (valModule p (Cp p) b) =
      ENNReal.ofReal (a - b) := by
  have ha := edge_valModule p a
  have hb := edge_valModule p b
  exact le_antisymm (vLength_le fun _ ch => Edge.chain_le ch ha hb)
    ((ha.height_ge hb).trans (vHeight_le_length p (valModule_anti p h)))

end unit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
