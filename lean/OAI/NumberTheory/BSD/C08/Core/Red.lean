module

public import OAI.NumberTheory.BSD.C08.Core.UP
public import OAI.NumberTheory.BSD.C08.RotGerm

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}

namespace PlaceEnv.Sample

variable (s : V.Sample) (B : A.Bundle)

theorem ok_R (b : ℝ) : s.e.slice.ok ((V.place s.p).R (b * s.delta) B) :=
  (V.place s.p).isLocal_R ..

theorem cancel_delta (b x : ℝ) :
    max (b * s.delta) 0 * x / s.delta = max b 0 * x := by
  apply (div_eq_iff s.delta_pos.ne').2
  rw [mul_right_comm (max b 0)]
  have h : max b 0 * s.delta = max (b * s.delta) 0 := by
    simpa only [zero_mul] using
      (show Monotone (· * s.delta) from fun _ _ h =>
        mul_le_mul_of_nonneg_right h s.delta_pos.le).map_sup (x := b) (y := 0)
  rw [h]

@[simp] theorem len_red (b : ℝ) (X : B.Cut) :
    s.len B b (s.red B b X) = max b 0 * HeckeWeil.AR.len X := by
  rw [len, red, AC.Place.eval_len_spec, cancel_delta]

theorem gap_red_le (b : ℝ) (X Y : B.Cut) :
    s.gap B b (s.red B b X) (s.red B b Y) ≤ max b 0 * HeckeWeil.AR.gap X Y := by
  rw [gap, ← s.cancel_delta]
  exact div_le_div_of_nonneg_right ((V.place s.p).eval_gap_spec_le ..) s.delta_pos.le

theorem d1_red_le (b : ℝ) (X Y : B.Cut) :
    s.d1 B b (s.red B b X) (s.red B b Y) ≤ max b 0 * dist X Y := by
  rw [d1, dist_eq_d1, ← s.cancel_delta]
  exact div_le_div_of_nonneg_right ((V.place s.p).eval_d1_spec_le ..) s.delta_pos.le

@[simp] theorem len_bot (b : ℝ) : s.len B b ⊥ = 0 := by simp [len]

@[simp] theorem len_top (b : ℝ) : s.len B b ⊤ = max b 0 * B.rank := by
  rw [len, s.e.slice.len_top (s.ok_R B b), AC.BarePlace.Eval.wt_R, cancel_delta]

section

open ShaFiniteness Stage Obj

variable {b c d : ℝ}

@[simp] theorem proj_bot (h : c ≤ b) : s.proj B h ⊥ = ⊥ := Hom.map_bot _

@[simp] theorem proj_top (h : c ≤ b) : s.proj B h ⊤ = ⊤ := by
  rw [proj, Hom.map_top]
  exact Hom.range_eq_top.mpr ((V.place s.p).shorter_surjective _ _)

theorem proj_sup (h : c ≤ b) (x y) :
    s.proj B h (x ⊔ y) = s.proj B h x ⊔ s.proj B h y :=
  Hom.map_sup ..

@[simp] theorem proj_self (x) : s.proj B (le_refl b) x = x := by
  simp [proj]

theorem proj_proj (hd : d ≤ c) (hc : c ≤ b) (x) :
    s.proj B hd (s.proj B hc x) = s.proj B (hd.trans hc) x := by
  unfold proj
  rw [← Hom.comp_map, AC.BarePlace.shorter_comp]

theorem gap_proj_le (h : c ≤ b) (x y) :
    s.gap B c (s.proj B h x) (s.proj B h y) ≤ s.gap B b x y :=
  div_le_div_of_nonneg_right (s.e.slice.gap_map_le (s.ok_R B b) ..) s.delta_pos.le

end

/-- Internal type synonym giving RLim the *evaluated* valuation. -/
def EvalCut (b : ℝ) := s.Cut B b

instance (b : ℝ) : ValLat (s.EvalCut B b) where
  toLattice := inferInstanceAs (Lattice (s.Cut B b))
  len := s.e.slice.len
  len_mono := s.e.slice.len_mono (s.ok_R B b)
  len_val := s.e.slice.len_val (s.ok_R B b)

instance (b : ℝ) : BoundedOrder (s.EvalCut B b) :=
  inferInstanceAs (BoundedOrder (s.Cut B b))

end PlaceEnv.Sample

namespace Rot.Germ

variable {R : Rot V G} (g : R.Germ)

theorem tendsto_n : Tendsto PlaceEnv.Sample.n g.u.toFilter Rot.up := by
  rw [← g.pu]
  exact le_rfl

theorem tendsto_n_atTop : Tendsto PlaceEnv.Sample.n g.u.toFilter atTop :=
  g.tendsto_n.mono_right Rot.up_le

instance : UFree g.u :=
  ⟨_, tendsto_nat_floor_atTop.comp g.tendsto_n_atTop⟩

variable (B : A.Bundle)

theorem params (b : ℝ) :
    RLim.Params g.u (fun s => s.delta⁻¹) (fun s => s.EvalCut B b) where
  nonneg := .of_forall fun s => (inv_pos.mpr s.delta_pos).le
  bot := tendsto_const_nhds.congr fun s => by
    rw [inv_mul_eq_div]
    exact (s.len_bot B b).symm
  top := ⟨max b 0 * B.rank, eventually_map.mpr (.of_forall fun s => by
    dsimp only
    rw [inv_mul_eq_div]
    exact (s.len_top B b).le)⟩

/-- Germ reduction lattice of duration `b`. -/
def Red (b : ℝ) : Type 1 := (g.params B b).target.K

instance (b : ℝ) : RankLat (g.Red B b) := (g.params B b).target.lat

def rlim (b : ℝ) : RLim g.u (fun s => s.delta⁻¹) (fun s => s.EvalCut B b) (g.Red B b) :=
  (g.params B b).target.r

/-- Pack samples into the germ lattice. -/
def pack (b : ℝ) (x : ∀ s : V.Sample, s.Cut B b) : g.Red B b :=
  (g.rlim B b).lim x

theorem pack_surj (b : ℝ) : Function.Surjective (g.pack B b) := (g.rlim B b).surj

namespace Red

variable {g B} {b : ℝ}

def rep (x : g.Red B b) : ∀ s : V.Sample, s.Cut B b :=
  (g.rlim B b).rep x

@[simp] theorem pack_rep (x : g.Red B b) : g.pack B b x.rep = x :=
  (g.rlim B b).lim_rep x

@[elab_as_elim]
theorem induction {P : g.Red B b → Prop} (x : g.Red B b)
    (h : ∀ x, P (g.pack B b x)) : P x :=
  (g.rlim B b).induction x h

end Red

section

variable (b : ℝ) (x y : ∀ s : V.Sample, s.Cut B b)

theorem pack_inf :
    g.pack B b (fun s => x s ⊓ y s) = g.pack B b x ⊓ g.pack B b y :=
  (g.rlim B b).lim_inf x y

theorem pack_sup :
    g.pack B b (fun s => x s ⊔ y s) = g.pack B b x ⊔ g.pack B b y :=
  (g.rlim B b).lim_sup x y

theorem pack_bot : g.pack B b (fun _ => ⊥) = ⊥ :=
  (g.rlim B b).lim_bot

theorem pack_top : g.pack B b (fun _ => ⊤) = ⊤ :=
  (g.rlim B b).lim_top

theorem pack_len :
    Tendsto (fun s : V.Sample => s.len B b (x s)) g.u (𝓝 (len (g.pack B b x))) :=
  ((g.rlim B b).tendsto_len x).congr fun _ => inv_mul_eq_div _ _

theorem pack_gap :
    Tendsto (fun s : V.Sample => s.gap B b (x s) (y s)) g.u
      (𝓝 (gap (g.pack B b x) (g.pack B b y))) :=
  ((g.rlim B b).tendsto_gap x y).congr fun _ => inv_mul_eq_div _ _

theorem pack_d1 :
    Tendsto (fun s : V.Sample => s.d1 B b (x s) (y s)) g.u
      (𝓝 (dist (g.pack B b x) (g.pack B b y))) :=
  ((g.rlim B b).tendsto_d1_dist x y).congr fun _ => inv_mul_eq_div _ _

variable {x y}

theorem pack_le_iff :
    g.pack B b x ≤ g.pack B b y ↔
      Tendsto (fun s : V.Sample => s.gap B b (x s) (y s)) g.u (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ g.pack_gap .., tendsto_nhds_unique (g.pack_gap ..)⟩

theorem pack_eq_iff :
    g.pack B b x = g.pack B b y ↔
      Tendsto (fun s : V.Sample => s.d1 B b (x s) (y s)) g.u (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ g.pack_d1 .., tendsto_nhds_unique (g.pack_d1 ..)⟩

theorem pack_mono (h : ∀ᶠ s in g.u, x s ≤ y s) :
    g.pack B b x ≤ g.pack B b y :=
  (g.rlim B b).lim_mono h

theorem pack_congr (h : ∀ᶠ s in g.u, x s = y s) :
    g.pack B b x = g.pack B b y :=
  (g.rlim B b).lim_congr h

theorem len_top_Red : len (⊤ : g.Red B b) = max b 0 * B.rank := by
  rw [← g.pack_top]
  apply tendsto_nhds_unique (g.pack_len ..)
  simp only [PlaceEnv.Sample.len_top]
  exact tendsto_const_nhds

@[simp] theorem total_Red : total (g.Red B b) = max b 0 * B.rank :=
  g.len_top_Red ..

end

section Proj

variable {B} {b c d : ℝ}

/-- Projection from a longer duration. -/
def proj (h : c ≤ b) (x : g.Red B b) : g.Red B c :=
  g.pack B c fun s => s.proj B h (x.rep s)

theorem gap_proj_pack_le (h : c ≤ b) (x y : ∀ s : V.Sample, s.Cut B b) :
    gap (g.pack B c (fun s => s.proj B h (x s))) (g.pack B c (fun s => s.proj B h (y s))) ≤
      gap (g.pack B b x) (g.pack B b y) :=
  le_of_tendsto_of_tendsto (g.pack_gap ..) (g.pack_gap ..)
    (.of_forall fun s => s.gap_proj_le ..)

theorem proj_pack (h : c ≤ b) (x : ∀ s : V.Sample, s.Cut B b) :
    g.proj h (g.pack B b x) = g.pack B c (fun s => s.proj B h (x s)) := by
  unfold proj
  apply le_antisymm <;> apply gap_eq_zero.mp <;> apply le_antisymm _ (gap_nonneg ..)
  all_goals apply (g.gap_proj_pack_le ..).trans; simp

theorem gap_proj_le (h : c ≤ b) (x y : g.Red B b) :
    gap (g.proj h x) (g.proj h y) ≤ gap x y := by
  induction x using Red.induction
  induction y using Red.induction
  rw [proj_pack, proj_pack]
  exact g.gap_proj_pack_le ..

theorem proj_mono (h : c ≤ b) : Monotone (g.proj (B := B) h) :=
  fun _ _ hxy => gap_eq_zero.mp <| ((g.gap_proj_le ..).trans_eq (gap_of_le hxy)).antisymm
    (gap_nonneg ..)

@[simp] theorem proj_self (x : g.Red B b) : g.proj (le_refl b) x = x := by
  induction x using Red.induction
  simp [proj_pack]

@[simp] theorem proj_proj (hd : d ≤ c) (hc : c ≤ b) (x : g.Red B b) :
    g.proj hd (g.proj hc x) = g.proj (hd.trans hc) x := by
  induction x using Red.induction
  simp only [proj_pack, PlaceEnv.Sample.proj_proj]

@[simp] theorem proj_bot (h : c ≤ b) : g.proj h (⊥ : g.Red B b) = ⊥ := by
  rw [← g.pack_bot, proj_pack]
  simp [pack_bot]

@[simp] theorem proj_top (h : c ≤ b) : g.proj h (⊤ : g.Red B b) = ⊤ := by
  rw [← g.pack_top, proj_pack]
  simp [pack_top]

theorem proj_sup (h : c ≤ b) (x y : g.Red B b) :
    g.proj h (x ⊔ y) = g.proj h x ⊔ g.proj h y := by
  induction x using Red.induction
  induction y using Red.induction
  rw [← pack_sup, proj_pack, proj_pack, proj_pack]
  simp only [PlaceEnv.Sample.proj_sup, pack_sup]

end Proj

section Red

variable {B}

/-- Specialize a cut in the rank ultrapower. -/
def red (b : ℝ) (x : B.UP) : g.Red B b :=
  g.pack B b fun s => s.red B b (x.rep s.n)

variable (B)

theorem gap_pack_red_le (b : ℝ) (X Y : ℝ → B.Cut) :
    gap (g.pack B b (fun s => s.red B b (X s.n))) (g.pack B b (fun s => s.red B b (Y s.n))) ≤
      max b 0 * gap (B.up X) (B.up Y) :=
  le_of_tendsto_of_tendsto (g.pack_gap ..)
    (((B.up_gap X Y).comp g.tendsto_n).const_mul _) (.of_forall fun s => s.gap_red_le ..)

theorem red_up (b : ℝ) (X : ℝ → B.Cut) :
    g.red b (B.up X) = g.pack B b (fun s => s.red B b (X s.n)) := by
  unfold red
  apply le_antisymm <;> apply gap_eq_zero.mp <;> apply le_antisymm _ (gap_nonneg ..)
  all_goals apply (g.gap_pack_red_le ..).trans; simp

theorem red_fix (b : ℝ) (X : B.Cut) :
    g.red b (B.fix X) = g.pack B b (fun s => s.red B b X) :=
  g.red_up B b (fun _ => X)

variable {B}

@[simp] theorem proj_red {b c : ℝ} (h : c ≤ b) (x : B.UP) :
    g.proj h (g.red b x) = g.red c x := by
  unfold red
  simp only [proj_pack, PlaceEnv.Sample.proj_red]

@[simp] theorem len_red (b : ℝ) (x : B.UP) : len (g.red b x) = max b 0 * len x := by
  obtain ⟨X, rfl⟩ := B.up_surj x
  rw [red_up]
  apply tendsto_nhds_unique (g.pack_len ..)
  simp only [PlaceEnv.Sample.len_red]
  exact ((B.up_len X).comp g.tendsto_n).const_mul _

theorem gap_red_le (b : ℝ) (x y : B.UP) :
    gap (g.red b x) (g.red b y) ≤ max b 0 * gap x y := by
  obtain ⟨X, rfl⟩ := B.up_surj x
  obtain ⟨Y, rfl⟩ := B.up_surj y
  rw [red_up, red_up]
  exact g.gap_pack_red_le ..

theorem dist_red_le (b : ℝ) (x y : B.UP) :
    dist (g.red b x) (g.red b y) ≤ max b 0 * dist x y := by
  simp only [dist_eq_d1, d1_eq, mul_add]
  exact add_le_add (g.gap_red_le ..) (g.gap_red_le ..)

theorem continuous_red (b : ℝ) : Continuous (g.red b (B := B)) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, le_max_right b 0⟩) (g.dist_red_le b)).continuous

theorem red_mono (b : ℝ) : Monotone (g.red b (B := B)) := by
  intro x y h
  apply gap_eq_zero.mp
  refine le_antisymm ((g.gap_red_le ..).trans ?_) (gap_nonneg ..)
  rw [gap_of_le h, mul_zero]

@[simp] theorem red_bot (b : ℝ) : g.red b (⊥ : B.UP) = ⊥ :=
  (eq_of_len_eq bot_le (by simp)).symm

@[simp] theorem red_top (b : ℝ) : g.red b (⊤ : B.UP) = ⊤ :=
  eq_of_len_eq le_top (by rw [len_red, B.len_top_UP, g.len_top_Red])

theorem red_inf_le (b : ℝ) (x y : B.UP) :
    g.red b (x ⊓ y) ≤ g.red b x ⊓ g.red b y :=
  (g.red_mono b).map_inf_le _ _

theorem le_red_sup (b : ℝ) (x y : B.UP) :
    g.red b x ⊔ g.red b y ≤ g.red b (x ⊔ y) :=
  (g.red_mono b).le_map_sup _ _

end Red

section Excess

variable {B}

/-- Discrepancy of directed gap. -/
def excess (b : ℝ) (x y : B.UP) :=
  max b 0 * gap x y - gap (g.red b x) (g.red b y)

theorem excess_nonneg (b : ℝ) (x y : B.UP) : 0 ≤ g.excess b x y :=
  sub_nonneg.mpr (g.gap_red_le ..)

theorem excess_inf (b : ℝ) (x y : B.UP) :
    g.excess b x y = gap (g.red b x ⊓ g.red b y) (g.red b (x ⊓ y)) := by
  rw [gap_of_ge (g.red_inf_le ..), excess, gap_eq, gap_eq, len_red, len_red]
  ring

theorem excess_sup (b : ℝ) (x y : B.UP) :
    g.excess b x y = gap (g.red b (x ⊔ y)) (g.red b x ⊔ g.red b y) := by
  rw [gap_of_ge (g.le_red_sup ..), excess, gap_eq_sup, gap_eq_sup, len_red, len_red]
  ring

theorem excess_comm (b : ℝ) (x y : B.UP) : g.excess b x y = g.excess b y x := by
  rw [excess_inf, excess_inf, inf_comm, inf_comm x]

/-- Discrepancy is nondecreasing in duration. Use the join formula and
project onto the shorter interval. -/
theorem excess_mono {b c : ℝ} (h : b ≤ c) (x y : B.UP) :
    g.excess b x y ≤ g.excess c x y := by
  rw [excess_sup, excess_sup]
  simpa only [proj_sup, proj_red] using
    g.gap_proj_le h (g.red c (x ⊔ y)) (g.red c x ⊔ g.red c y)

theorem continuous_excess (b : ℝ) :
    Continuous (Function.uncurry (g.excess b (B := B))) := by
  unfold Function.uncurry excess
  exact (continuous_const.mul (continuous_fst.gap continuous_snd)).sub
    (((g.continuous_red b).comp continuous_fst).gap ((g.continuous_red b).comp continuous_snd))

/-- Exact specialization for a **pair**, at given duration. -/
def Exact (b : ℝ) (x y : B.UP) : Prop := g.excess b x y = 0

theorem isClosed_exact (b : ℝ) :
    IsClosed {q : B.UP × B.UP | g.Exact b q.1 q.2} :=
  isClosed_eq (g.continuous_excess b) continuous_const

variable {g} {b : ℝ} {x y : B.UP}

theorem exact_iff_inf :
    g.Exact b x y ↔ g.red b (x ⊓ y) = g.red b x ⊓ g.red b y := by
  rw [Exact, excess_inf, gap_eq_zero]
  exact ⟨le_antisymm (g.red_inf_le ..), ge_of_eq⟩

theorem exact_iff_sup :
    g.Exact b x y ↔ g.red b (x ⊔ y) = g.red b x ⊔ g.red b y := by
  rw [Exact, excess_sup, gap_eq_zero]
  exact ⟨fun h => le_antisymm h (g.le_red_sup ..), le_of_eq⟩

namespace Exact
variable (h : g.Exact b x y)
include h

theorem symm : g.Exact b y x := (g.excess_comm ..).trans h

theorem red_inf : g.red b (x ⊓ y) = g.red b x ⊓ g.red b y :=
  exact_iff_inf.mp h

theorem red_sup : g.red b (x ⊔ y) = g.red b x ⊔ g.red b y :=
  exact_iff_sup.mp h

theorem gap_red : gap (g.red b x) (g.red b y) = max b 0 * gap x y :=
  (sub_eq_zero.mp h).symm

theorem dist_red : dist (g.red b x) (g.red b y) = max b 0 * dist x y := by
  simp only [dist_eq_d1, d1_eq, h.gap_red, h.symm.gap_red, mul_add]

end Exact
end Excess

end Rot.Germ
end OAI.NumberTheory.BSD
