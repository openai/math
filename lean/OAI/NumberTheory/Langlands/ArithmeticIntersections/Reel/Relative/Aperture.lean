module

public import OAI.NumberTheory.Langlands.CTensor
import OAI.NumberTheory.Langlands.CLaws
import OAI.NumberTheory.Langlands.GenericCylinder

/-!
# Restricting when all excess projects away

In `CForm`, gap localized by common part and extension of upper
test by push. For localizing the relative ramp.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Relative

open CategoryTheory.Langlands

open scoped Ac ENNReal
open EBT CForm

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {P Q R : FG C}

/-- When x projects no higher than a part in common with y,
restriction sees the whole gap. -/
theorem aperture {i : Mor P Q} {p : Mor Q R} (e : ShortExactA i p)
    {x y z : CForm Q} (a : z ≤ x) (b : z ≤ y)
    (h : project e.epic x ≤ project e.epic z) :
    egap x y = egap (restrict e.monic x) (restrict e.monic y) := by
  rw [← egap_inf, egap_restrict_project e inf_le_left,
    egap_zero.mpr (h.trans (mono_project _ (le_inf a b))), add_zero, restrict_inf, egap_inf]

theorem lift {i : Mor P Q} (hi : i.Monic) (o : CForm Q) (x : CForm P)
    (h : restrict hi o ≤ x) (k : Same x (restrict hi o)) :
    ∃ y : CForm Q, o ≤ y ∧ Same y o ∧ restrict hi y = x := by
  have e := (integral_restrict_self hi o).push_eq
  have m := (lip_push i).same k (.refl o)
  rw [e] at m
  refine ⟨push i x o, le_push .., m, ?_⟩
  have u : x ≤ restrict hi (push i x o) := (le_restrict hi).mpr (integral_push ..)
  have g := egap_push i x (restrict hi o) o o
  rw [e, egap_self, add_zero] at g
  have s := (egap_restrict hi _ _).trans g
  rw [egap_chain h u] at s
  apply le_antisymm (egap_zero.mp (le_antisymm _ bot_le)) u
  exact (ENNReal.add_le_add_iff_left (egap_finite k.1).ne).mp (by simpa [add_comm] using s)


variable [LocalCore C] [SemTensor C] [TailTensor C]
  {I : Type} {o : CForm P} {b : CForm Q} {c : CForm R} {x : I → CForm P}
  {y : I → CForm Q} {z : I → CForm R}

/-- A small ramp x whose tests and positive-tail probes are
replayed on a big ramp y. -/
structure Replay (o : CForm P) (x : I → CForm P) (b : CForm Q) (y : I → CForm Q) :
    Prop where
  probe (i : I) (t : ℝ) (ht : 0 ≤ t) :
    egap (x i) (eshift o t) = egap (y i) (eshift b t)
  test {A : FG C} (u : CForm A) (g : CForm (A ⊗ₒ P))
      (hg : tensor u o ≤ g) (sg : Same g (tensor u o)) :
    ∃ f : CForm (A ⊗ₒ Q), tensor u b ≤ f ∧ Same f (tensor u b) ∧
      ∀ i v, v ≤ u → Same v u →
        egap (tensor v (x i)) g = egap (tensor v (y i)) f

theorem Replay.trans (h : Replay o x b y) (k : Replay b y c z) :
    Replay o x c z where
  probe i t ht := (h.probe i t ht).trans (k.probe i t ht)
  test u g hg sg := by
    obtain ⟨f, hf, sf, e⟩ := h.test u g hg sg
    obtain ⟨r, hr, sr, d⟩ := k.test u f hf sf
    exact ⟨r, hr, sr, fun i v a s => (e i v a s).trans (d i v a s)⟩


theorem tensor_mono {o' : CForm P} {b' : CForm Q} (h : o ≤ o') (k : b ≤ b') :
    tensor o b ≤ tensor o' b' := by
  refine le_trans (b := tensor o' b) ?_ ?_
  · rw [← inf_eq_left, ← inf_tensor, inf_eq_left.mpr h]
  · rw [← inf_eq_left, ← tensor_inf, inf_eq_left.mpr k]

theorem restricted {i : Mor P Q} {p : Mor Q R} (e : ShortExactA i p)
    (a : ∀ j, b ≤ y j) (d : ∀ j, project e.epic (y j) ≤ project e.epic b) :
    Replay (restrict e.monic b) (fun j => restrict e.monic (y j)) b y where
  probe j t ht := by
    rw [← restrict_eshift]
    symm
    exact aperture e (a j) (by simpa using eshift_mono (le_refl b) ht) (d j)
  test {A} u g hg sg := by
    have e' := tLeft_exact A e
    rw [tensor_restrict] at hg sg
    obtain ⟨f, h, s, r⟩ := lift e'.monic _ _ hg sg
    refine ⟨f, h, s, fun j v hv _ => ?_⟩
    rw [tensor_restrict, ← r]
    symm
    apply aperture e' (tensor_mono le_rfl (a j)) ((tensor_mono hv le_rfl).trans h)
    rw [← tensor_project _ _ e.epic, ← tensor_project _ _ e.epic]
    exact tensor_mono le_rfl (d j)

theorem reframed (e : IsoA P Q) : Replay o x (reframe e o) (fun i => reframe e (x i)) where
  probe i t _ := by rw [← reframe_eshift, egap_reframe]
  test {A} u g hg sg := by
    let j := (IsoA.refl A).tensor e
    have m (v : CForm A) (w : CForm P) :
        tensor v (reframe e w) = reframe j (tensor v w) := by
      have r : reframe (.refl _) v = v := (reframe_eq _).mpr
        ⟨(integral_aid ..).mpr le_rfl, (integral_aid ..).mpr le_rfl⟩
      simpa only [r] using tensor_reframe v w (.refl _) e
    rw [m]
    refine ⟨reframe j g, mono_reframe _ hg, (lip_reframe _).same sg, fun i v _ _ => ?_⟩
    rw [m, egap_reframe]


open MeasureTheory

omit [GenericKit] in
/-- Nonexpansion and exact orbits force gap preservation on
comparable pairs in one cell. Inf-preservation handles the rest. -/
private theorem exact_gap
    {X Y : Type} [Lattice X] [Lattice Y] [EMetricSpace X] [EMetricSpace Y] [EBT X] [EBT Y]
    (f : X → Y) (lip : ∀ x y, egap (f x) (f y) ≤ egap x y)
    (infs : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (orbit : ∀ y t, egap (eshift y t) y = egap (f (eshift y t)) (f y))
    (x y : X) (s : Same x y) :
    egap (f x) (f y) = egap x y := by
  refine le_antisymm (lip ..) ?_
  rw [← egap_inf x, ← egap_inf (f x), ← infs]
  have k : cost x (x ⊓ y) < ∞ := ((Same.refl x).inf s.symm).2
  have l : x ⊓ y ≤ x := inf_le_left
  generalize x ⊓ y = b at *
  by_contra! h
  have g : (∫⁻ (_ : ℝ) in Set.Ici 0, egap x b - egap (f x) (f b)) ≤ cost x b := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    let z := eshift b t
    have m : b ≤ z := (eshift_zero b).symm.le.trans (eshift_mono le_rfl ht)
    have d : egap (z ⊓ x) b ≤ egap (f x) (f b) := by
      have n : egap z x < ∞ := (egap_mono le_rfl l).trans_lt (by
        rw [egap_orbit]
        exact ENNReal.mul_lt_top (by simp) (by simp))
      apply (ENNReal.add_le_add_iff_left n.ne).mp
      conv_lhs =>
        rw [← egap_inf z x, ← egap_chain (le_inf m l) inf_le_left, orbit b t]
      exact (egap_triangle ..).trans (add_le_add (lip z x) le_rfl)
    apply tsub_le_iff_right.mpr
    rw [egap_chain (le_inf l m) inf_le_left, egap_inf, inf_comm x z]
    exact add_le_add le_rfl d
  rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (tsub_pos_of_lt h).ne'] at g
  exact k.not_ge g

variable [Subsingleton (Eval C)]

theorem pan (k : len (FG C) Q = 1) {g : CForm P} (s : Same o g) :
    egap (tensor o b) (tensor g b) = egap o g := by
  refine exact_gap (tensor · b) (fun r u => ?_) (fun r u => inf_tensor ..)
    (fun r t => ?_) _ _ s
  · simpa using egap_tensor_left (K := 1) r u b (fun e => by simp [genLen_scalar, k])
  · have h : mass (CForm (P ⊗ₒ Q)) = mass (CForm P) := by
      change (len _ _).toNNReal = (len _ _).toNNReal
      rw [FG.len_tensor_eq (fun e => genLen_scalar e P), k, mul_one]
    rw [← eshift_tensor_left, egap_orbit, egap_orbit, h]

theorem padded (k : len (FG C) Q = 1) (s : ∀ i, Same (x i) o) :
    Replay o x (tensor o b) (fun i => tensor (x i) b) where
  probe i t _ := by
    rw [eshift_tensor_left]
    exact (pan k ((s i).trans (same_eshift ..).symm)).symm
  test u g hg sg := by
    rw [← tensor_assoc]
    refine ⟨reframe _ (tensor g b), mono_reframe _ (tensor_mono hg le_rfl),
      (lip_reframe _).same (same_tensor sg (.refl _)), fun i v _ sv => ?_⟩
    rw [← tensor_assoc, egap_reframe]
    exact (pan k ((same_tensor sv (s i)).trans sg.symm)).symm


omit [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
/-- Rank-zero product: the relative call is zero. -/
theorem dark (k : len (FG C) P = 0)
    {u v : CForm P} {t} (h : u ≤ eshift v t) : egap u v = 0 := by
  have e : mass (CForm P) = 0 := by change (len _ _).toNNReal = _; simp [k]
  refine le_antisymm ((egap_mono h le_rfl).trans ?_) bot_le
  simp [egap_orbit, e]

/-- Exact scaling including outside the cell under the cap as in the relative call. -/
theorem passive_rank (b : CForm Q) {u v : CForm P} {t}
    (h : u ≤ eshift v t) (p : 0 ≤ t) :
    egap (tensor u b) (tensor v b) = ENNReal.ofReal (len (FG C) Q) * egap u v := by
  let k := ENNReal.ofReal (len (FG C) Q)
  have lip (f g : CForm P) : egap (tensor f b) (tensor g b) ≤ k * egap f g :=
    egap_tensor_left (K := (len (FG C) Q).toNNReal) f g b
      (fun e => by rw [genLen_scalar]; exact Real.le_coe_toNNReal _)
  have e : mass (CForm (P ⊗ₒ Q)) = mass (CForm P) * (len (FG C) Q).toNNReal := by
    change (len _ _).toNNReal = (len _ _).toNNReal * _
    rw [FG.len_tensor_eq (fun e => genLen_scalar e P), Real.toNNReal_mul ((len _).nonneg _)]
  let w := eshift v t
  have m : v ≤ w := (eshift_zero v).symm.le.trans (eshift_mono le_rfl p)
  have orb : egap (tensor w b) (tensor v b) = k * egap w v := by
    unfold w
    rw [← eshift_tensor_left, egap_orbit, egap_orbit, e, ENNReal.coe_mul]
    change (_ * k) * _ = k * _
    rw [mul_comm _ k, mul_assoc]
  have n : k * egap w (u ⊔ v) ≠ ∞ := by
    apply ne_of_lt
    apply ENNReal.mul_lt_top (by simp [k])
    refine (egap_mono le_rfl le_sup_right).trans_lt ?_
    unfold w
    rw [egap_orbit]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  refine le_antisymm (lip ..) ((ENNReal.add_le_add_iff_left n).mp ?_)
  change _ + k * egap u v ≤ _ + egap _ _
  rw [← egap_sup u v, ← mul_add, ← egap_chain le_sup_right (sup_le h m), ← orb,
    ← egap_sup (tensor u b), ← sup_tensor]
  exact (egap_triangle ..).trans (add_le_add (lip ..) le_rfl)

end Relative

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
