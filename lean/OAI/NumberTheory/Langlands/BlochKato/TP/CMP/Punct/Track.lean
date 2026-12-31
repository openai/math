module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Coupon

/-!
# Schedules of compact seams
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Studio Function Filter
open scoped NNReal _root_.Topology

abbrev Track (K : Type) [Group K] [TopologicalSpace K] := ℕ → Rail K

namespace Track

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  (w v : Track K)

def cut (i j : ℕ) := fun n => (w n).cut i j
def flip : Track K := fun n => (w n).flip

@[simp] theorem flip_cut (i j) : w.flip.cut i j = w.cut j i :=
  funext fun _ => Rail.flip_cut ..

theorem cut_nonneg (i j) : 0 ≤ w.cut i j := fun _ => Rail.cut_nonneg ..

@[simp] theorem zero_cut (i j) : (0 : Track K).cut i j = 0 :=
  funext fun _ => Rail.zero_cut ..

@[simp] theorem add_cut (i j) : (w+v).cut i j = w.cut i j + v.cut i j :=
  funext fun _ => Rail.add_cut ..

/-- A bounded schedule of bounded duration with left ends bounded below. -/
def Tight : Prop :=
  ∃ L, 0 ≤ L ∧ ∃ H l : ℝ, ∀ᶠ n in atTop,
    ∃ u, l ≤ u ∧ ∀ z, 0 < w n z → z.1.toAdd ∈ Set.Icc u (u+L) ∧ w n z ≤ H

def Cost (r) := Tendsto (fun n => (w n).mass) atTop (𝓝 r)

variable {w v}

theorem Cost.smul {r} (h : w.Cost r) (s : ℝ≥0) : (s • w).Cost (s*r) := by
  simpa only [Cost,Pi.smul_apply,Rail.mass_smul] using h.const_mul (s:ℝ)

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
theorem Tight.smul (h : w.Tight) (s : ℝ≥0) : (s • w).Tight := by
  obtain ⟨L,hL,H,l,t⟩ := h
  refine ⟨L,hL,s*H,l,t.mono fun n ⟨u,e,g⟩ => ⟨u,e,fun z hz => ?_⟩⟩
  obtain ⟨a,b⟩ := g z (pos_of_mul_pos_right hz s.coe_nonneg)
  exact ⟨a,mul_le_mul_of_nonneg_left b s.coe_nonneg⟩

variable {A : Finset ℕ} {i j : ℕ}

theorem Cost.price {r} (h : w.Cost r) (F : Oven K) (ij : i ≠ j) :
    F.Price i (w.cut i j) r := by
  unfold Oven.Price cut Rail.cut
  simp only [F.seam_price ij]
  exact h.mono_left F.late

variable [Stabilizers K] {F : Oven K} (o : F.Oil)
include o

theorem Tight.twig (h : w.Tight) (hi : i ∉ A) (hj : j ∈ A) (iz : i ≠ F.z) :
    F.Twig A i (w.cut i j) where
  ne := iz
  test a := by
    obtain ⟨L,hL,H,l,t⟩ := h
    obtain ⟨b,s⟩ := o.clearance (F.depth_nonneg a j) L H l hL
    refine ⟨b, (t.filter_mono F.late).mono fun n ⟨u,e,g⟩ => ?_⟩
    obtain ⟨nb,k⟩ := s _ u e g
    have ij : i ≠ j := by rintro rfl; exact hi hj
    refine ⟨.seam hi hj (w n).nn (w n).compact,nb,F.larger_guard (k ij).2 ?_⟩
    rintro _ (rfl|rfl)
    · exact Set.mem_insert ..
    exact Set.mem_insert_of_mem _ (F.tooth_mem hj a)

theorem Tight.pass (h : w.Tight) (p : A ⊆ F.I)
    (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) (iz : i ≠ F.z) :
    F.Pass A (w.cut i j) := by
  have e := Finset.insert_erase hi
  rw [← e]
  exact (h.twig o (Finset.notMem_erase _ _) (Finset.mem_erase.mpr ⟨Ne.symm ij,hj⟩)
    iz).pass (by rwa [e])

end Track

namespace Rail

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] (r : Rail K)

def repeatTrack : Track K := fun _ => r

theorem cost : r.repeatTrack.Cost r.mass := tendsto_const_nhds

omit [MeasurableSpace K] [BorelSpace K] in
theorem tight : r.repeatTrack.Tight := by
  obtain ⟨T,t⟩ := r.boxed
  let s := max T 0
  obtain ⟨H,h⟩ := r.compact.exists_bound_of_continuousOn r.val.continuous.continuousOn
  refine ⟨s+s, add_nonneg (le_max_right ..) (le_max_right ..), H, -s,
    Eventually.of_forall fun _ => ⟨-s, le_rfl, fun z hz => ?_⟩⟩
  have q := abs_le.mp ((t z hz.ne').trans (le_max_left T 0))
  exact ⟨by simpa [s] using q, le_of_abs_le (h z (subset_tsupport _ hz.ne'))⟩

end Rail

namespace Oven

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {w v r : Track K} {k : ℕ}

def Skew (w v : Track K) : Prop :=
  ∀ᶠ n in atTop, F.Miss (w n) (v n)

variable {F} (go : F.Good A d)
include go

theorem Good.less_track (o : F.Oil) (h : w.Tight)
    (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) (iz : i ≠ F.z) :
    F.Good A (d - w.cut i j) :=
  go.less (h.pass o go.sub hi hj ij iz)

theorem Good.tri (o : F.Oil) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : ∀ᶠ n in atTop, Triad (w n).val (v n).val (r n).val) :
    F.box A (d - r.cut j k) ≤
      F.box A (d - w.cut i j) ⊔ F.box A (d - v.cut i k) :=
  go.shield ((h.filter_mono F.late).mono fun _ t =>
    ⟨Rail.axes _ hi hj, Rail.axes _ hi hk, o.tri ij ik jk t⟩)

omit [Stabilizers K] in
theorem Good.buys (hi : i ∈ A) (hz : F.z ∈ A) (iz : i ≠ F.z)
    (h : ∀ᶠ n in atTop, F.Pays (w n) (F.b F.z) b) :
    F.box A (d - F.nail i b) ≤ F.box A (d - w.cut i F.z) := by
  rw [← sup_bot_eq (F.box A (d - w.cut i F.z)),← go.gone hz]
  exact go.shield ((h.filter_mono F.late).mono fun _ t =>
    ⟨Rail.axes _ hi hz, needle_axes _ _ hz, t.2 iz⟩)

theorem Good.skew (o : F.Oil) (hi : i ∈ A) (hj : j ∈ A)
    (ij : i ≠ j) (h : F.Skew w v) :
    F.box A d ≤ F.box A (d - w.cut i j) ⊔ F.box A (d - v.cut i j) := by
  obtain ⟨y,k⟩ := ((h.mono (fun _ s => o.split ij s)).choice)
  have g := k.filter_mono F.late
  have q : F.box A (d - fun n => tack K j (y n)) = F.box A d :=
    F.box_less_away (g.mono fun _ t => .tack hj t.1)
  rw [← q]
  exact go.shield (g.mono fun _ t => ⟨Rail.axes _ hi hj, Rail.axes _ hi hj, t.2⟩)

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
