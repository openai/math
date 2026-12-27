module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Pad

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P1.Room

namespace Seam

namespace Reserve

variable (T : ℝ) (i : Fin 3) (v : Bool)

def center : ℝ := (room_bank T i v 1 le_rfl).choose

lemma center_sub_le : |center T i v - T| ≤ bankConst 3 := by
  exact (room_bank T i v 1 le_rfl).choose_spec.1.trans_eq (mul_one _)

def bankBump : Seam := bump (center T i v) (1/2)

lemma bump_nonneg : 0 ≤ bankBump T i v := Seam.bump_nonneg _ _

lemma bump_atLevel (F : Level) : (bankBump T i v).AtLevel F := Seam.bump_atLevel ..

lemma bump_mu : (bankBump T i v).mu = 1 := Seam.bump_mu _ (by norm_num)

lemma bump_support {z} (h : bankBump T i v z ≠ 0) : z.t ∈ bank T i v :=
  (room_bank T i v 1 le_rfl).choose_spec.2
    (Set.Ioo_subset_Icc_self (Seam.bump_support h))

def fund : Seam := (bankBump T i v).cover T i v

lemma nonneg : 0 ≤ fund T i v :=
  (bump_nonneg T i v).trans (le_cover _ _ _ _)

lemma fund_nulls : fund T i v ∈ nulls Seam := cover_nulls ..

lemma support {z} (h : fund T i v z ≠ 0) : z.t ∈ bank T i v :=
  (cover_support h).elim (bump_support T i v) id

lemma atLevel (F : Level) : (fund T i v).AtLevel F :=
  cover_atLevel (bump_atLevel T i v F) ..

lemma mu_ge : 1 ≤ (fund T i v).mu :=
  (bump_mu T i v).symm.le.trans (Profile.mu_mono (le_cover _ _ _ _))

lemma decay : (fund T i v).HasDecay 2 :=
  ((bankBump T i v).smooth.hasDecay_of_compact (Seam.bump_compact _ _) _).add
    (panel_decay _ _ _ _)

variable {I : Type} {u T : I → ℝ}

lemma controlled (hT : Lin u T) (j : I → Fin 3) (v : I → Bool) :
    Controlled u (fun i => fund (T i) (j i) (v i)) := by
  have hc : Lin u (fun i => center (T i) (j i) (v i)) := by
    refine ((Lin.const u (bankConst 3)).add hT.abs).of_le' (fun i => ?_)
    calc
      _ ≤ |center (T i) (j i) (v i) - T i| + |T i| := by
        simpa using abs_sub_le (center (T i) (j i) (v i)) (T i) 0
      _ ≤ _ := add_le_add (center_sub_le ..) le_rfl
  exact (controlled_bump hc (Lin.const u (1/2)) (by norm_num) (ExpLin.const ..)).cover hT j v

lemma controlled_inv_mu (T : I → ℝ) (j : I → Fin 3) (v : I → Bool) :
    ExpLin u (fun i => (fund (T i) (j i) (v i)).mu⁻¹) := by
  refine (ExpLin.const u 1).of_le' (fun i => ?_)
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ ((mu_ge ..).trans (le_abs_self _))

end Reserve

variable (p : Seam) (d T : ℝ) (i : Fin 3) (v : Bool)

def panelTo : Seam :=
  p.panel T i v +
    (max 0 (d - (p.panel T i v).mu) * (Reserve.fund T i v).mu⁻¹) • Reserve.fund T i v

lemma panelTo_nonneg : 0 ≤ p.panelTo d T i v :=
  add_nonneg (p.panel_nonneg T i v)
    (smul_nonneg (mul_nonneg (le_max_left ..)
        (inv_nonneg.mpr (zero_le_one.trans (Reserve.mu_ge ..))))
      (Reserve.nonneg T i v))

lemma panelTo_nulls : p.panelTo d T i v - p ∈ nulls Seam := by
  rw [panelTo, add_sub_right_comm]
  exact (nulls Seam).add_mem (panel_nulls ..) (smul_mem_nulls _ (Reserve.fund_nulls ..))

lemma panelTo_decay : (p.panelTo d T i v).HasDecay 2 :=
  (p.panel_decay T i v).add ((Reserve.decay T i v).smul _)

lemma panelTo_mu : (p.panelTo d T i v).mu = max (p.panel T i v).mu d := by
  rw [panelTo, toProfile_add, Profile.mu_add, toProfile_smul, Profile.mu_smul, mul_assoc,
    inv_mul_cancel₀ (zero_lt_one.trans_le (Reserve.mu_ge ..)).ne', mul_one,
    add_max, add_zero, add_sub_cancel]

variable {p d T i v}

lemma panelTo_atLevel {F : Level} (hp : p.AtLevel F) (d T i v) :
    (p.panelTo d T i v).AtLevel F :=
  (panel_atLevel hp T i v).add ((Reserve.atLevel T i v F).smul _)

lemma panelTo_support {z} (h : p.panelTo d T i v z ≠ 0) :
    z.t ∈ bank T i v := by
  by_cases hn : p.panel T i v z = 0
  · exact Reserve.support T i v (fun h' => h (by simp [panelTo, hn, h']))
  · exact panel_support hn

lemma panelTo_mu_of_le {L : ℝ} (hd : 0 < d) (hT : p.padBound d L ≤ T) (i v) :
    (p.panelTo d T i v).mu = d := by
  rw [panelTo_mu, max_eq_right]
  exact (p.padBound_mass d L hd hT i v).1.trans (by linarith)

/-! ## Positive replacement of exact mass d with time bounded above -/

variable (p d) (L : ℝ)

def padUpper : Seam :=
  p.panelTo d (p.padBound d L) 0 true

lemma padUpper_nonneg : 0 ≤ p.padUpper d L := p.panelTo_nonneg d _ _ _

lemma padUpper_nulls : p.padUpper d L - p ∈ nulls Seam := panelTo_nulls ..

lemma padUpper_decay : (p.padUpper d L).HasDecay 2 := panelTo_decay ..

lemma padUpper_mu (hd : 0 < d) : (p.padUpper d L).mu = d :=
  panelTo_mu_of_le hd le_rfl ..

lemma padUpper_atLevel {p : Seam} {F : Level} (hp : p.AtLevel F) (d L) :
    (p.padUpper d L).AtLevel F := panelTo_atLevel hp ..

variable {p d L}

lemma padUpper_below {z} (h : p.padUpper d L z ≠ 0) : z.t ≤ p.padBound d L - 1 :=
  (bank_near (panelTo_support h)).1

lemma padUpper_far {z} (h : p.padUpper d L z ≠ 0) : L + 1 ≤ |z.t| := by
  have := (bank_near (panelTo_support h)).2
  linarith [p.two_mul_le_padBound d L, le_abs_self (p.padBound d L)]

lemma apart_padUpper {q : Seam} (hs : ∀ z, q z ≠ 0 → |z.t| ≤ L) :
    apart q (p.padUpper d L) := by
  intro z
  by_contra! h
  linarith [hs z h.1, padUpper_far h.2]

namespace WeakCtrl

variable {I : Type} {u d T L : I → ℝ} {p : I → Seam}

lemma panelTo (hp : WeakCtrl u p) (hd : ExpLin u d) (hT : Lin u T)
    (j : I → Fin 3) (v : I → Bool) :
    Controlled u (fun i => (p i).panelTo (d i) (T i) (j i) (v i)) := by
  have h := hp.panel hT j v
  exact h.add ((Reserve.controlled hT j v).seam_smul
    (((ExpLin.const u 0).max (hd.sub h.seam_mu)).mul (Reserve.controlled_inv_mu T j v)))

lemma padUpper (hp : WeakCtrl u p) (hd : ExpLin u d)
    (hd' : ExpLin u (fun i => (d i)⁻¹)) (hL : Lin u L) :
    Controlled u (fun i => (p i).padUpper (d i) (L i)) :=
  hp.panelTo hd (hp.padBound hd' hL) _ _

end WeakCtrl

/-! ## Null plateau and compact variant with arbitrarily small energy

Uniform over levels: we construct
everything in constant color (descends to all levels).
-/

lemma exists_null_plateau (L : ℝ) :
    ∃ p : Seam, 0 ≤ p ∧ p ∈ nulls Seam ∧ (∀ F, p.AtLevel F) ∧
      (∀ z : TimeAxis, |z.t| ≤ L → p z = 1) ∧ p.HasDecay 2 := by
  let b := plateau (-L-1) (-L) L (L+1)
  refine ⟨b.cover L 0 false, (plateau_nonneg _ _ _ _).trans (le_cover _ _ _ _),
    cover_nulls .., fun _ => cover_atLevel (plateau_atLevel ..) .., fun z hz => ?_,
    (b.smooth.hasDecay_of_compact (plateau_compact ..) _).add (panel_decay ..)⟩
  have hn : (-b).panel L 0 false z = 0 := by
    by_contra h
    linarith [panel_above h, (abs_le.mp hz).2]
  simp only [cover, toProfile_add, Profile.add_apply, hn, add_zero]
  exact plateau_one (by linarith) (by linarith) (abs_le.mp hz)

open Filter

theorem exists_small_energy_plateau (L : ℝ) :
    ∃ C > 0, ∀ ε > 0, ∃ p : Seam, 0 ≤ p ∧ p.Compact ∧ (∀ F, p.AtLevel F) ∧
      (∀ z : TimeAxis, |z.t| ≤ L → p z = 1) ∧
      p.mu ≤ C ∧ p.nu ≤ C ∧ p.energy ≤ ε := by
  obtain ⟨p,hp,hn,hl,he,_⟩ := exists_null_plateau L
  refine ⟨max 1 (max p.mu p.nu), zero_lt_one.trans_le (le_max_left ..), fun ε hε => ?_⟩
  obtain ⟨T,hT,h⟩ := ((eventually_ge_atTop L).and
    (p.tendsto_energy_cut.eventually_le_const ((energy_eq_zero.mpr hn).trans_lt hε))).exists
  exact ⟨p.cut T, cut_nonneg hp T, p.cut_compact T, fun F => cut_atLevel (hl F) T,
    fun z hz => (p.cut_eq (hz.trans hT)).trans (he _ hz),
    (Profile.mu_mono (cut_le hp T)).trans ((le_max_left ..).trans (le_max_right ..)),
    (Profile.nu_mono (cut_le hp T)).trans ((le_max_right ..).trans (le_max_right ..)), h⟩

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
