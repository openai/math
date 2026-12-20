module
public import OAI.NumberTheory.BSD.RADCOM.C14.Param
public import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# The letter calculations for the collision

Indices i: bit vectors. Fresh z. The kick by e (e.g. bit vector of i)
translates packet digits by z • e cyclically. Apart from a digit margin
of width the size of the z box, dot products behave linearly. One final
conjugation turns a slow kick into a slow displacement realizing any
small bounded digit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Gadget
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.Information
open scoped Real

def Safe {n : ℕ} (b : ℕ) (z : ZMod n) : Prop :=
  b ≤ z.val ∧ z.val + b < n

theorem Safe.val_add {n b : ℕ} [NeZero n] {z : ZMod n} (h : Safe b z)
    {c : ℤ} (hc : |c| ≤ b) : ((z + c).val : ℤ) = z.val + c := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast z.val, ← Int.cast_add]
  rw [ZMod.val_intCast]
  rcases h with ⟨h₁,h₂⟩
  rw [abs_le] at hc
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem prob_margin {n : ℕ} [NeZero n] (b : ℕ) :
    prob (fun z : ZMod n => ¬ Safe b z) ≤ (2 * b : ℝ) / n := by
  have cover (g : Fin b → ZMod n) :
      prob (fun z => ∃ i, z = g i) ≤ (b : ℝ) / n := by
    refine (prob_exists (fun i z => z = g i)).trans ?_
    change ∑ i, mass (fun z => z) (g i) ≤ _
    simp [mass_id, Nat.card_eq_fintype_card, ZMod.card, div_eq_mul_inv]
  refine le_trans (prob_mono ?_) ((prob_or _ _).trans ((add_le_add
    (cover (fun i => i.val)) (cover (fun i => (n-1-i.val : ℕ)))).trans_eq (by ring)))
  intro z h
  have := z.val_lt
  unfold Safe at h
  by_cases hz : z.val < b
  · exact Or.inl ⟨⟨_, hz⟩, z.natCast_zmod_val.symm⟩
  · refine Or.inr ⟨⟨n-1-z.val, by omega⟩, ?_⟩
    dsimp
    rw [show n-1-(n-1-z.val) = z.val by omega, ZMod.natCast_zmod_val]

abbrev Dir (p : Param) := Fin p.d → ℤ
abbrev Index (p : Param) := Fin p.d → Fin 2
abbrev Fresh (p : Param) := ZMod (p.Pn ^ 4)
abbrev Word (p : Param) (G : Type) := p.Pkt G × Fresh p

variable {p : Param} {α G : Type}

def bits (i : Index p) : Dir p := fun k => (i k).val

theorem bits_bound (i : Index p) (k) : |bits i k| ≤ 1 := by
  rw [bits, abs_le]
  omega

theorem bits_edge {i j : Index p} (h : i ≠ j) : IsEdge (bits i - bits j) := by
  refine ⟨fun k => ?_, sub_ne_zero.mpr fun hh => h (funext fun k => Fin.ext ?_)⟩
  · rw [Pi.sub_apply, bits, bits, abs_le]
    omega
  · exact Int.ofNat_inj.mp (congrFun hh k)

theorem logIndex (p : Param) :
    Real.log (Fintype.card (Index p)) ∈ Set.Icc (p.P^95) (p.P^105) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow]
  constructor
  · money
  · money

theorem logFresh (p : Param) : Real.log (Nat.card (Fresh p)) = 4 * p.L := by
  rw [Nat.card_eq_fintype_card, ZMod.card, Nat.cast_pow, p.Pn_real, Real.log_pow,
    p.log_P, Nat.cast_ofNat]

def shiftVec (e : Dir p) (c : ℤ) : p.Digits :=
  fun k => (c * e k : ℤ)

theorem shiftVec_add (e : Dir p) (c d : ℤ) :
    shiftVec e (c + d) = shiftVec e c + shiftVec e d := by
  funext k; simp [shiftVec, add_mul]

def Interior (x : p.Digits) : Prop := ∀ k, Safe (p.Pn ^ 4) (x k)

theorem prob_edge (p : Param) :
    prob (fun x : p.Digits => ¬ Interior x) ≤ 1 / p.P ^ 59000 := by
  simp only [Interior, not_forall]
  refine (prob_exists _).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((2 * (p.Pn ^ 4 : ℕ) : ℝ) / p.W) ?_) ?_
  · intro k _
    have h : Uniform (fun x : p.Digits => x k) :=
      (uniform_fst _ _).comp (uniform_equiv (Equiv.piSplitAt k _))
    exact (h.prob_comp (fun z => ¬Safe (p.Pn ^ 4) z)).le.trans (prob_margin _)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    money

theorem Interior.dot [AddCommGroup G] {x : p.Digits} (hx : Interior x)
    {e : Dir p} (he : ∀ k, |e k| ≤ 1)
    {c : ℤ} (hc : |c| ≤ (p.Pn ^ 4 : ℕ)) (r : p.Labels G) :
    p.dotX (x + shiftVec e c) r = p.dotX x r + c • p.dotE e r := by
  unfold Param.dotX Param.dotE
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  dsimp only
  rw [Pi.add_apply, shiftVec, (hx k).val_add, add_smul, mul_smul]
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul hc (he k) (abs_nonneg _) (by positivity)

def kick (G : Type) (e : Dir p) : Equiv.Perm (Word p G) where
  toFun w := ((w.1.1 + shiftVec e w.2.val, w.1.2), w.2)
  invFun w := ((w.1.1 - shiftVec e w.2.val, w.1.2), w.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem kick_sub (G : Type) (e f : Dir p) :
    kick G (e - f) = (kick G f).symm.trans (kick G e) := by
  ext <;> simp [kick, shiftVec]
  ring

/-- Shift the fresh z-letter by digit. -/
def turn (p : Param) (d : α → ℤ) : Equiv.Perm (Fresh p × α) where
  toFun w := (w.1 + d w.2, w.2)
  invFun w := (w.1 - d w.2, w.2)
  left_inv _ := by simp
  right_inv _ := by simp

def dial (p : Param) (G : Type) (d : α → ℤ) : Equiv.Perm (Word p G × α) :=
  (Equiv.prodAssoc ..).trans
    (((Equiv.refl _).prodCongr (turn p d)).trans (Equiv.prodAssoc ..).symm)

/-- Conjugated turn. -/
def slideDial (G : Type) (e : Dir p) (d : α → ℤ) : Equiv.Perm (Word p G × α) :=
  let k := (kick G e).prodCongr (Equiv.refl α)
  k.symm.trans ((dial p G d).trans k)

def newX (e : Dir p) (x : p.Digits) (z : Fresh p) (c : ℤ) : p.Digits :=
  x - shiftVec e z.val + shiftVec e (z + c).val

theorem slideDial_fst (e : Dir p) (d : α → ℤ) (w : Word p G × α) :
    (slideDial G e d w).1.1.1 = newX e w.1.1.1 w.1.2 (d w.2) := rfl

theorem prob_edge_le [Finite α] [Nonempty α] {x : α → p.Digits} (hx : Uniform x)
    {P : α → Prop} (h : ∀ a, Interior (x a) → ¬P a) :
    prob P ≤ 1 / p.P ^ 59000 :=
  (prob_mono (fun a => mt (h a) ∘ not_not.mpr)).trans
    ((hx.prob_comp (fun z => ¬ Interior z)).le.trans (prob_edge p))

variable [AddCommGroup G]

def residue (e : Dir p) (r : p.Labels G) (x : p.Digits) (z : Fresh p) (c : ℤ) : G :=
  p.dotX (newX e x z c) r - p.dotX x r - c • p.dotE e r

theorem Interior.residue_eq {x : p.Digits} {z : Fresh p}
    (hx : Interior x) (hz : Safe p.Pn z)
    {e : Dir p} (he : IsEdge e) {c : ℤ} (hc : |(c : ℝ)| ≤ √p.P) (r : p.Labels G) :
    residue e r x z c = 0 := by
  have a : |c| ≤ p.Pn := by
    exact_mod_cast hc.trans (show √p.P ≤ (p.Pn : ℝ) by money)
  have b : |c| ≤ (p.Pn ^ 4 : ℕ) := by
    exact_mod_cast hc.trans (show √p.P ≤ (p.Pn : ℝ) ^ 4 by money)
  rw [residue, newX, hz.val_add a, shiftVec_add, ← add_assoc, sub_add_cancel,
    hx.dot he.1 b, add_sub_cancel_left, sub_self]

def dirty (e : Dir p) (r : p.Labels G) (d : α → ℤ) (w : Word p G × α) : G :=
  w.1.1.2 + residue e r w.1.1.1 w.1.2 (d w.2)

variable [Finite G]

section
variable [Finite α] [Nonempty α] (e : Dir p) (r : p.Labels G) (d : α → ℤ)

theorem uniform_dirty : Uniform (dirty e r d) := by
  apply uniform_of_left; intro a
  apply uniform_of_left; intro z
  apply uniform_of_right; intro x
  exact uniform_equiv (Equiv.addRight (residue e r x z (d a)))

theorem dirty_rare (he : IsEdge e) (hd : ∀ a, |(d a : ℝ)| ≤ √p.P) :
    prob (fun w => dirty e r d w ≠ w.1.1.2) ≤ 1 / p.P := by
  have x : Uniform (fun w : Word p G × α => w.1.1.1) :=
    (uniform_fst _ _).comp ((uniform_fst _ _).comp (uniform_fst _ _))
  have z : Uniform (fun w : Word p G × α => w.1.2) :=
    (uniform_snd _ _).comp (uniform_fst _ _)
  have px := (x.prob_comp (fun x => ¬ Interior x)).le.trans (prob_edge _)
  have pz := (z.prob_comp (fun z => ¬ Safe p.Pn z)).le.trans (prob_margin _)
  refine (prob_mono ?_).trans ((prob_or _ _).trans ((add_le_add px pz).trans ?_))
  · intro w hw
    by_contra! h
    exact hw (by rw [dirty, h.1.residue_eq h.2 he (hd _), add_zero])
  · rw [Nat.cast_pow]
    money

end

def label (r : p.Labels G) (u : p.Pkt G) : G := u.2 + p.dotX u.1 r

theorem uniform_label (r : p.Labels G) : Uniform (label r) :=
  uniform_of_right _ fun x => uniform_equiv (Equiv.addRight (p.dotX x r))

variable (r : p.Labels G)

def joint (r : p.Labels G) (w : Word p G) : G × Fresh p := (label r w.1, w.2)

def shearZ (p : Param) (c : G) : Equiv.Perm (G × Fresh p) where
  toFun a := (a.1 + (a.2.val : ℤ) • c, a.2)
  invFun a := (a.1 - (a.2.val : ℤ) • c, a.2)
  left_inv _ := by simp
  right_inv _ := by simp

omit [Finite G] in
theorem kick_label (i : Index p) {w : Word p G} (hw : Interior w.1.1) :
    label r (kick G (bits i) w).1 =
      label r w.1 + (w.2.val : ℤ) • p.dotE (bits i) r := by
  change w.1.2 + p.dotX (w.1.1 + shiftVec (bits i) _) r = _
  rw [hw.dot (bits_bound i), label, add_assoc]
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast w.2.val_lt.le

omit [Finite G] in
theorem kick_joint (i : Index p) {w : Word p G} (hw : Interior w.1.1) :
    joint r (kick G (bits i) w) = shearZ p (p.dotE (bits i) r) (joint r w) :=
  Prod.ext (kick_label r i hw) rfl

end OAI.NumberTheory.BSD.RADCOM.C14.Gadget
