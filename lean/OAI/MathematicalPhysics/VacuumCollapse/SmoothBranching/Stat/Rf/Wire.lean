module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Cash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Stability

/-!
Raw vertices. Finish the atom and localization arguments of `Cash`
for the quadratic and cubic terms and assemble the estimates on
the vertices, before any normal form gain is sought.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix FilterAll

open Ultra Micro Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate FastInstances FastInstances.Elementwise
sb_fix_matrix

open Freq (N)
variable {I J : Type}

/-! ## Filters -/

section

variable [Fintype I] (b : Budget)

private theorem peakLow {p : Hy ℝ} (hp : Ev (0 < p)) :
    PeakBd b (I := I) (n := 3) (lpLow p) 1 := by
  intro u A hu
  simp only [one_mul]
  obtain ⟨R, hr, hr0, hi⟩ := hu.out
  refine (Peak.of_exact ?_ ?_).trans
    (.mul_left (.const (profileMass (n := 3) lowProfile 0)) hr)
  · exact hu.fin.mono fun h ↦ h.mono fun i hz ↦ by rw [lpLow_apply, hz, mul_zero]
  filter_upwards [hi, hr0, hp, hu.fin] with _ h r hp hf x i
  exact (norm_le_pi_norm _ i).trans (norm_vsynth_lpLow (fun j ↦ (hf.pr j).summable) hp
    (fun y ↦ (pi_norm_le_iff_of_nonneg r).2 (h y)) x)

theorem mkPass : PassAPI := by
  constructor
  intro J _ A h c
  change Pass @A at h
  induction h with
  | id => exact .id
  | low hp => exact peakLow c (hp.mono fun h ↦ zero_lt_one.trans_le h)
  | @band p hp =>
    have h := hp.mono fun h ↦ zero_lt_one.trans_le h
    by_cases e : Ev (p = 1)
    · exact (peakLow c h).congr (e.mono fun he ↦ by rw [he, lpBand_one])
    refine ((peakLow c h).sub (peakLow c (h.mono fun hp ↦ half_pos hp))).congr ?_
    filter_upwards [ev_not.mpr e] with _ h
    ext y i
    rw [LinearMap.sub_apply, Pi.sub_apply, lpBand_apply, lpLow_apply, lpLow_apply,
      lpBandSym_sub _ h, Complex.ofReal_sub, sub_mul]
  | @buf M p hm hp =>
    have hm' := hm.mono fun h ↦ zero_lt_one.trans_le h
    have hp' := hp.mono fun h ↦ zero_lt_one.trans_le h
    have h := peakLow (I := J) c (filter_all _ => mul_pos ¡hm' ¡hp')
    by_cases e : Ev (4 * M < p)
    · exact (h.sub (peakLow c (filter_all _ => div_pos ¡hp' (mul_pos (by norm_num : (0 : ℝ) < 4) ¡hm')))).congr
        (e.mono fun he ↦ by rw [buf_def, ite_eq_left he])
    · exact h.congr ((ev_not.2 e).mono fun he ↦ by rw [buf_def, ite_eq_right he])
  | sub _ _ f g => exact f.sub g
  | comp _ _ f g => simpa only [one_mul] using f.comp g
  | congr _ e f => exact f.congr e

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.mkPass

private theorem scaleOne {p : Hy ℝ} (h : Ev (1 ≤ p)) : 1 ≲[sharp] p :=
  .of_le (.of_forall zero_le_one) h

theorem leadingBuf [DecidableEq I] {M p : Hy ℝ} (hm : Ev (1 ≤ M)) (hp : Ev (1 ≤ p)) :
    Leading sharp 0 (buf (I := I) M p) (fun z ↦ bufSym M p z.2 • 1) := by
  have h := Leading.lpLow (n := 3) (I := I) (scaleOne
    (filter_all _ => one_le_mul_of_one_le_of_one_le ¡hm ¡hp))
  by_cases e : Ev (4 * M < p)
  · have l : Ev (1 ≤ p / (4 * M)) := by
      filter_upwards [e, hm] with _ hi hm
      exact (one_le_div (mul_pos (by norm_num) (zero_lt_one.trans_le hm))).2 hi.le
    refine (h.sub (.lpLow (scaleOne l))).congr (e.mono fun hi ↦ by rw [buf_def, ite_eq_left hi]) ?_
    filter_upwards [e] with _ hi
    funext z
    rw [Pi.sub_apply, bufSym, ite_eq_left hi, sub_smul]
  · have e' := ev_not.2 e
    refine h.congr (e'.mono fun hi ↦ by rw [buf_def, ite_eq_right hi]) ?_
    filter_upwards [e'] with _ hi
    funext z; rw [bufSym, ite_eq_right hi]

variable [QTAPI] {A : Hy (FOp 3 I I)}

theorem Pass.scalar [DecidableEq I] (h : Pass @A) :
    ∃ a : Hy (PS 3 → ℝ), Leading sharp 0 A (fun z ↦ a z • 1) := by
  induction h with
  | id => exact ⟨fun _ ↦ 1, by simp only [one_smul]; exact .id⟩
  | low hp => exact ⟨_, .lpLow (scaleOne hp)⟩
  | band hp => exact ⟨_, .lpBand (scaleOne hp)⟩
  | buf hm hp => exact ⟨_, leadingBuf hm hp⟩
  | sub _ _ f g =>
    obtain ⟨a, ha⟩ := f
    obtain ⟨d, hd⟩ := g
    exact ⟨fun z ↦ a z - d z, by simp only [sub_smul]; exact ha.sub hd⟩
  | comp _ _ f g =>
    obtain ⟨a, ha⟩ := f
    obtain ⟨d, hd⟩ := g
    refine ⟨fun z ↦ a z * d z, ?_⟩
    simpa only [add_zero, smul_mul_assoc, one_mul, mul_smul] using ha.comp hd
  | congr _ e f =>
    obtain ⟨a, ha⟩ := f
    exact ⟨a, ha.congr e (.of_forall rfl)⟩

theorem Pass.zeroth (h : Pass A) : StdOp sharp 0 A := by
  classical
  exact h.scalar.choose_spec.std

end

def StandardSlot [Fintype I] [Fintype J] (m : ℝ) (S : Hy (Slot I J)) : Prop :=
  ∀ t : Hy ℝ, StdOp sharp m (S.op t)

/-- Ordinary slots and coefficients suffice (no requirements on
realness, modes or principal parts). -/
structure Station [Fintype I] {X : Indices} (s : Hy (Sys I X)) : Prop where
  L : StandardSlot (-1) s.L
  U₀ : StandardSlot 0 s.U₀
  U₁ : StandardSlot 1 s.U₁
  V₀ : StandardSlot 0 s.V₀
  V₁ : StandardSlot 1 s.V₁
  q₀ : Macro s.q₀
  q₁ : Macro s.q₁
  q₂ : Macro s.q₂
  t₀ : Macro s.t₀
  t₁ : Macro s.t₁
  t₂ : Macro s.t₂

namespace Cash
open scoped Ultra.Grow

theorem peak_sup [Fintype I] {u : Hy (FSeq 3 I)} {b : Budget} {S : Hy ℝ}
    (hu : Peak b u S) (x : Hy (V 3)) : ‖vsynth u x‖ ≲[b] S := by
  obtain ⟨R, hr, hr0, h⟩ := hu.out
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (filter_all _ =>
    (pi_norm_le_iff_of_nonneg ¡hr0).2 ((¡h) x))) hr

theorem law [QTAPI] : PeakLaw := by
  intro I J _ _ w p s A m ha hs b hb u S h x j
  have hin : AnnularIn b p A :=
    ⟨{k | (k, ()) ∈ ann w p}, fun k hk ↦
      let z := s.same (i := (k, ())) hk
      ⟨z.1.mono hb, z.2.mono hb⟩, hs⟩
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..)))
    ((ha.mono_budget hb).sup_synth s.one hin (h.fin.mono fun h ↦ h.summable) (peak_sup h) x)

/-! ## Cash on localized vertices -/

/-- Input band at scale `p`, working up to a joint max `M`. -/
structure Pin (M p : Hy ℝ) (A : Hy (FOp 3 I I)) : Prop where
  band : ∃ w, Band w p A
  le : Ev (p ≤ M)

variable {p q r M : Hy ℝ} {A B C D : Hy (FOp 3 I I)}

theorem Pin.pos (h : Pin M p A) : Ev (0 < p) := h.band.choose_spec.pos
theorem Pin.one (h : Pin M p A) : Ev (1 ≤ M) :=
  filter_all _ => (¡(h.band.choose_spec.one_le)).trans ¡(h.le)

variable [QTAPI] [Fintype I] [Fintype J]

theorem pinch (h : Pin M p A) (t : Hy ℝ) {S : Hy (Slot I J)} {m}
    (hs : StandardSlot m S) :
    Forge M (S.op t ∘ₗ A) (p ^ m) := by
  obtain ⟨w, hw⟩ := h.band
  have ht := (hs t).comp hw.pass.zeroth
  rw [add_zero] at ht
  exact (sleeve_band hw).forge law ht (hw.box.mono fun h ↦ h.inp.comp _)
    (.of_le (h.pos.mono fun hi ↦ hi.le) h.le)

variable {K L R : Type} [Fintype K] [Fintype L] [Fintype R]

theorem stamp (hm : Ev (1 ≤ M)) (h : Pass D) (t : Hy ℝ)
    {S : Hy (Slot R I)} {m} (hs : StandardSlot m S)
    {f : Hy (ℝ → V 3 → Matrix R J ℂ)} (hf : Macro f) (e : m = 0 ∨ m = 1) :
    Printer M ((D ∘ₗ S.op t) ∘ₗ vmulOp (f t)) (M ^ m) := by
  have ht := (h.zeroth.comp (hs t)).comp ((hf.opSmooth 0).std t)
  rw [add_zero, zero_add] at ht
  rcases e with rfl | rfl
  · simpa only [Real.rpow_zero] using printer_zero ht hm
  · simpa only [Real.rpow_one] using printer_one ht hm

variable {S : Hy (Slot I J)} {T : Hy (Slot I K)} {U : Hy (Slot I L)}
  {W : Hy (Slot R I)} {s t u w : ℝ}

private theorem two (h : Pin M p A) (g : Pin M q B)
    (d : Pass D) (a : Hy ℝ) {f : Hy (ℝ → V 3 → Matrix R (J × K) ℂ)}
    (hs : StandardSlot s S) (ht : StandardSlot t T) (hf : Macro f)
    (hw : StandardSlot w W) (e : w = 0 ∨ w = 1) :
    Pair M (fun x y ↦ D (atom₂ (S.op a) (T.op a) (f a) (W.op a) (A x) (B y)))
      (p ^ s * q ^ t * M ^ w) := by
  simpa only [atom₂_apply, LinearMap.comp_apply] using
    pair_atom (pinch h a hs) (pinch g a ht)
      (((hf.nice a).smooth 0).mono fun hi ↦ hi.continuous) (stamp h.one d a hw hf e)

private theorem three (h : Pin M p A) (g : Pin M q B) (k : Pin M r C)
    (d : Pass D) (a : Hy ℝ) {f : Hy (ℝ → V 3 → Matrix R (J × K × L) ℂ)}
    (hs : StandardSlot s S) (ht : StandardSlot t T) (hu : StandardSlot u U) (hf : Macro f)
    (hw : StandardSlot w W) (e : w = 0 ∨ w = 1) :
    Triple M (fun x y z ↦
      D (atom₃ (S.op a) (T.op a) (U.op a) (f a) (W.op a) (A x) (B y) (C z)))
      (p ^ s * (q ^ t * r ^ u) * M ^ w) := by
  simpa only [atom₃_apply, LinearMap.comp_apply] using
    triple_atom (pinch h a hs) (pinch g a ht) (pinch k a hu)
      (((hf.nice a).smooth 0).mono fun hi ↦ hi.continuous) (stamp h.one d a hw hf e)

variable {X : Indices} {σ : Hy (Sys I X)}

theorem pair_raw (hs : Station σ) (a : Hy ℝ) (h : Pin M p A) (g : Pin M q B) (d : Pass D) :
    Pair M (fun x y ↦ D (σ.rawQ a (A x) (B y))) (M ^ 2 / (p*q)) := by
  simp only [Sys.rawQ, LinearMap.add_apply, map_add]
  refine Paid.add (.add
    ((two h g d a hs.L hs.U₀ hs.q₀ hs.V₁ (.inr rfl)).trans ?_)
    ((two h g d a hs.L hs.U₁ hs.q₁ hs.V₀ (.inl rfl)).trans ?_))
    ((two h g d a hs.U₀ hs.U₀ hs.q₂ hs.V₀ (.inl rfl)).trans ?_)
  all_goals ugrow [h.pos, g.pos, h.le, g.le]

theorem triple_raw (hs : Station σ) (a : Hy ℝ) (h : Pin M p A) (g : Pin M q B)
    (k : Pin M r C) (d : Pass D) {l : Hy ℝ} (e : Ev (l = p*q*r)) :
    Triple M (fun x y z ↦ D (σ.rawT a (A x) (B y) (C z))) (M ^ 2 / l) := by
  simp only [Sys.rawT, LinearMap.add_apply, map_add]
  refine Paid.add (.add
    ((three h g k d a hs.L hs.L hs.U₀ hs.t₀ hs.V₁ (.inr rfl)).trans ?_)
    ((three h g k d a hs.L hs.L hs.U₁ hs.t₁ hs.V₀ (.inl rfl)).trans ?_))
    ((three h g k d a hs.L hs.U₀ hs.U₀ hs.t₂ hs.V₀ (.inl rfl)).trans ?_)
  all_goals ugrow [h.pos, g.pos, k.pos, h.le, g.le, k.le, e]

theorem pair_Q (hs : Station σ) (a : Hy ℝ) (h : Pin M p A) (g : Pin M q B) (d : Pass D) :
    Pair M (fun x y ↦ D (σ.Q a (A x) (B y))) (M ^ 2 / (p*q)) := by
  have z := (pair_raw hs a g h d).swap
  simp only [Sys.Q, sym₂_apply, map_smul, map_add]
  exact ((pair_raw hs a h g d).add (z.trans (.of_ev_eq (.of_forall (by intro; rw [mul_comm q]))))).smul _

theorem triple_T (hs : Station σ) (a : Hy ℝ) (h : Pin M p A) (g : Pin M q B)
    (k : Pin M r C) (d : Pass D) :
    Triple M (fun x y z ↦ D (σ.T a (A x) (B y) (C z))) (M ^ 2 / (p*q*r)) := by
  simp only [Sys.T, sym₃_apply, map_smul, map_add]
  refine Paid.smul (.add (.add
    (.add (triple_raw hs a h g k d ?_) (triple_raw hs a g h k d ?_).swap₁₂)
    (.add (triple_raw hs a k h g d ?_).swap₁₂.swap₂₃ (triple_raw hs a h k g d ?_).swap₂₃))
    (.add (triple_raw hs a g k h d ?_).swap₂₃.swap₁₂
      (triple_raw hs a k g h d ?_).swap₁₂.swap₂₃.swap₁₂)) _
  all_goals exact .of_forall (by intro; ac_rfl)

end Cash

namespace Wire

variable {X : Indices} {σ : Hy (Sys I X)}
variable [Freq]

theorem capPass : Pass (I := I) (lpLow (N ^ 2)) :=
  .low (Freq.huge.one_lt.mono fun h ↦ one_le_pow₀ h.le)

variable [Fintype I] [QTAPI]

open Cash

variable {p q r u v w : Hy ℝ} {A B C D : Hy (FOp 3 I I)}

theorem pair (hs : Station σ) (a : Hy ℝ)
    (h : Band u p A) (g : Band v q B) (d : Pass D) :
    Pair (max p q) (fun x y ↦ D (σ.q N a (A x) (B y))) (qCost p q) := by
  simpa only [Sys.q_apply, qCost, LinearMap.comp_apply] using pair_Q (M := max p q) hs a
    ⟨⟨_, h.post capPass⟩, .of_forall (le_max_left ..)⟩
    ⟨⟨_, g.post capPass⟩, .of_forall (le_max_right ..)⟩
    (d.comp capPass)

theorem triple (hs : Station σ) (a : Hy ℝ)
    (h : Band u p A) (g : Band v q B) (k : Band w r C) (d : Pass D) :
    Triple (max (max p q) r) (fun x y z ↦ D (σ.c N a (A x) (B y) (C z))) (cCost p q r) := by
  simpa only [Sys.c_apply, cCost, LinearMap.comp_apply] using triple_T (M := max (max p q) r) hs a
    ⟨⟨_, h.post capPass⟩, .of_forall ((le_max_left ..).trans (le_max_left ..))⟩
    ⟨⟨_, g.post capPass⟩, .of_forall ((le_max_right ..).trans (le_max_left ..))⟩
    ⟨⟨_, k.post capPass⟩, .of_forall (le_max_right ..)⟩ (d.comp capPass)

theorem pair_vertex (hs : Station σ) (a : Hy ℝ)
    (h : Band u p A) (g : Band v q B) (d : Pass D) :
    Pair (max p q) (fun x y ↦ fire (σ.vertex N a A B D) x y) (qCost p q) :=
  Paid.congr (pair hs a h g d)
    (Freq.huge.one_lt.mono fun hn _ ↦ (σ.fire_vertex hn.le ..).symm)

section

omit [Freq] [QTAPI] [Fintype I]

private theorem cut (i : Hy (Port I)) :
    Band (4 * 1) (brk (freq i.1)) (buf (I := I) 1 (brk (freq i.1))) :=
  .buf (.of_forall le_rfl) .rfl (.of_forall (one_le_brk ..))

private theorem cut_unit (i : Port I) : buf 1 (brk (freq i.1)) (unit i) = unit i :=
  buf_eq le_rfl (one_le_brk ..) (supported_unit ⟨(div_one _).le, (one_mul _).ge⟩)

private theorem near {k : Hy (Λ 3)} (hp : Ev (brk (freq k) ≤ p)) :
    Cash.Near p k := Budget.Bound.of_le (.of_forall (brk_pos _).le) hp

end

theorem entry_q (hs : Station σ) (a : Hy ℝ) (k l m : Hy (Port I)) (d : ℝ) :
    ‖σ.q N a (unit l) (unit m) k‖ ≲[sharp]
      qCost (brk (freq l.1)) (brk (freq m.1)) /
        brk (freq k.1 - freq l.1 - freq m.1) ^ d := by
  simpa only [LinearMap.id_apply, cut_unit] using
    (pair hs a (cut l) (cut m) .id).entry (a := l) (b' := m)
      (.of_forall (le_max_of_le_left (one_le_brk ..)))
      (near (.of_forall (le_max_left ..))) (near (.of_forall (le_max_right ..))) k d

theorem entry_c (hs : Station σ) (a : Hy ℝ) (k l m n : Hy (Port I)) (d : ℝ) :
    ‖σ.c N a (unit l) (unit m) (unit n) k‖ ≲[sharp]
      cCost (brk (freq l.1)) (brk (freq m.1)) (brk (freq n.1)) /
        brk (freq k.1 - freq l.1 - freq m.1 - freq n.1) ^ d := by
  simpa only [LinearMap.id_apply, cut_unit] using
    (triple hs a (cut l) (cut m) (cut n) .id).entry (a := l) (b' := m) (c := n)
      (.of_forall (le_max_of_le_right (one_le_brk ..)))
      (near (.of_forall (le_max_of_le_left (le_max_left ..))))
      (near (.of_forall (le_max_of_le_left (le_max_right ..))))
      (near (.of_forall (le_max_right ..))) k d

omit [Freq] [QTAPI] in
private theorem nn (h : Ev (1 ≤ p)) : Ev (0 ≤ p) := h.mono (le_trans zero_le_one)

theorem nonlinear [Later] [VertexAPI] (hs : Station σ) : RawNonlinear σ where
  vertex_tiny t := Mismatch.vertex_tiny (entry_q hs t)
  c_tiny t := Mismatch.c_tiny (entry_c hs t)
  mask t _ _ _ _ _ _ _ _ h g d :=
    (pair_vertex hs t h g d.pass).mask (nn h.one_le) (nn g.one_le) (nn d.one_le)
      (h.one_le.mono le_max_of_le_left)
      (.of_le (nn h.one_le) (.of_forall (le_max_left ..)))
      (.of_le (nn g.one_le) (.of_forall (le_max_right ..)))
      (Sys.boxAt_vertex σ t h g d)
  peak t _ _ _ _ _ _ _ h g d := (pair_vertex hs t h g d).peak le_rfl
  split t p q r o _ _ _ A B C D h g k d := by
    simp only [← Sys.cube_apply]
    apply Triple.split _ (k.one_le.mono le_max_of_le_right) (nn h.one_le)
      (nn g.one_le) (nn k.one_le) (nn d.one_le)
      (.of_le (nn h.one_le) (.of_forall (le_max_of_le_left (le_max_left ..))))
      (.of_le (nn g.one_le) (.of_forall (le_max_of_le_left (le_max_right ..))))
      (.of_le (nn k.one_le) (.of_forall (le_max_right ..)))
      (Sys.cubeAt_cube σ t h g k d)
    simp only [Sys.cube_apply]
    exact triple hs t h g k d.pass
  c_peak t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h g k hb u v w :=
    (triple hs t h g k .id).bound hb u v w

end Wire

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
