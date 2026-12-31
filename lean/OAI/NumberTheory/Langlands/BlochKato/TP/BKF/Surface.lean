module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Touch
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Disks
public import OAI.ArithmeticGeometry.Langlands.DVRLog

/-!
## Surface and legs

We use two period rings: a field F with local subring O, and ring C
whose elements have F-valued evaluations at each leg. These packages
encode what we need from BdR and BCris, respectively. The main axiom
for C is realization of elements regular at lower legs on the disk
for n=p.

We index legs by f : ℤ; lower means f < 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]

abbrev xi (f : ℤ) : AQ p := incQ p (ξ p f)

def ga (g : Gp p) : AinfC p →+* AinfC p :=
  Ainf.map p (MulSemiringAction.toRingHom _ _ g)
    (fun x => by
      change ‖g • x‖ ≤ ‖x‖
      simpa using (isometry_smul (Cp p) g).dist_eq x 0 |>.le)

structure Surface where
  F : Type
  [field : Field F]
  O : Subring F
  pt : AQ p →+* O
  alg : QpBar p →+* O
  scalar (q : ℚ_[p]) :
    pt (algebraMap ℚ_[p] (AQ p) q) = alg (algebraMap ℚ_[p] (QpBar p) q)
  gal : Gp p → F ≃+* F
  gal_int (g) {a : F} : a ∈ O → gal g a ∈ O
  gal_pt (g) (a : AinfC p) :
    gal g (pt (incQ p a)) = (pt (incQ p (ga p g a)) : F)
  gal_alg (g) (a : QpBar p) : gal g (alg a) = (alg (g a) : F)
  touch : Touch pt (xi p 0)
  xi_ne : pt (xi p 0) ≠ 0
  local_xi (x : O) : IsCoprime x (pt (xi p 0)) → IsUnit x
  log : O
  log_mod (n : ℕ) : pt (xi p 0) ^ n ∣
    log - logTrunc (pt (incQ p (z p)) * Ring.inverse (p : O)) n
  C : Type
  [ring : CommRing C]
  ca : AQ p →+* C
  δ_unit (i : Cut) : IsUnit (ca (incQ p (δ p i)))
  j : ℤ → C →+* F
  j_ca (f : ℤ) (a) : j f (ca a) = (pt (phiQ p (-f) a) : F)

attribute [instance] Surface.field Surface.ring

variable {p}

namespace Surface

variable (S : Surface p)

def edge (f : ℤ) : AQ p →+* S.O := S.pt.comp (phiQ p (-f)).toRingHom
abbrev leg (f : ℤ) := (S.edge f).comp (incQ p)
abbrev ac := S.ca.comp (incQ p)
abbrev uniform := S.pt (xi p 0)

/-- Disk lattice in C. -/
def shore : Subring S.C where
  carrier := {x | ∀ f : ℤ, f < 1 → S.j f x ∈ S.O}
  zero_mem' _ _ := by simp
  one_mem' _ _ := by simp
  neg_mem' h f hf := by rw [map_neg]; exact neg_mem (h f hf)
  add_mem' h k f hf := by rw [map_add]; exact add_mem (h f hf) (k f hf)
  mul_mem' h k f hf := by rw [map_mul]; exact mul_mem (h f hf) (k f hf)

def land : AQ p →+* S.shore :=
  S.ca.codRestrict _ fun _ f _ => by rw [S.j_ca]; exact Subtype.property _

structure Sees where
  map : S.shore →+* (board p).B p
  inlet (a) : map (S.land (incQ p a)) = (board p).i p a

end Surface

variable (p)

lemma phiQ_zero (x) : phiQ p 0 x = x := by
  rw [phiQ, zpow_zero]
  rfl

lemma phiQ_add (i j : ℤ) (x) : phiQ p (i + j) x = phiQ p i (phiQ p j x) := by
  rw [phiQ, zpow_add];rfl

lemma phiQ_inc (i : ℤ) (x) :
    phiQ p i (incQ p x) = incQ p (phi p i x) := by
  have step y : phiQ p 1 (incQ p y) = incQ p (phi p 1 y) := by
    rw [phiQ, zpow_one, phi, zpow_one]; exact Witt.Laurent.frob_of y
  induction i using Int.inductionOn' (b := 0) with
  | zero => rw [phiQ_zero, phi_zero]
  | succ _ _ ih => rw [add_comm, phiQ_add, ih, step, phi_add]
  | pred _ _ ih =>
    apply (phiQ p 1).injective
    rw [← phiQ_add, step, ← phi_add, add_comm 1, sub_add_cancel, ih]

lemma phiQ_scalar (i : ℤ) (x : ℚ_[p]) :
    phiQ p i (algebraMap _ _ x) = algebraMap _ _ x := by
  have step : phiQ p 1 (algebraMap _ _ x) = algebraMap _ _ x := by
    rw [phiQ, zpow_one, Witt.Laurent.frob_algebraMap]
  induction i using Int.inductionOn' (b := 0) with
  | zero => rw [phiQ_zero]
  | succ _ _ ih => rw [add_comm, phiQ_add, ih, step]
  | pred _ _ ih =>
    apply (phiQ p 1).injective
    rw [← phiQ_add, step, add_comm, sub_add_cancel, ih]

variable {p}

namespace Surface
variable (S : Surface p)

lemma punit : IsUnit (p : S.O) := by
  have : (p : QpBar p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa using (isUnit_iff_ne_zero.mpr this).map S.alg

lemma edge_shift (f i : ℤ) (x) : S.edge (f + i) (phiQ p i x) = S.edge f x := by
  change S.pt (phiQ _ _ _) = _
  rw [← phiQ_add, neg_add, add_assoc, neg_add_cancel, add_zero]; rfl

lemma leg_shift (f i : ℤ) (x) : S.leg (f + i) (phi p i x) = S.leg f x := by
  rw [leg, RingHom.comp_apply, ← phiQ_inc, S.edge_shift];rfl

lemma edge_scalar (f : ℤ) (x : ℚ_[p]) :
    S.edge f (algebraMap _ _ x) = S.alg (algebraMap _ _ x) := by
  change S.pt (phiQ _ _ _) = _
  rw [phiQ_scalar, S.scalar]

lemma leg_ξ (f : ℤ) : S.leg f (ξ p f)=S.uniform := by
  change S.pt (phiQ _ _ _) = _
  rw [phiQ_inc, phi_ξ, add_neg_cancel]

lemma edge_xi (f) : S.edge f (xi p f)=S.uniform := S.leg_ξ f

lemma reg : IsRegular S.uniform := IsRegular.of_ne_zero S.xi_ne

lemma touch_edge (f : ℤ) : Touch (S.edge f) (xi p f) := by
  apply (Touch.equiv _ _).comp
  change Touch S.pt (phiQ _ _ _)
  rw [xi, phiQ_inc, phi_ξ, add_neg_cancel]
  exact S.touch

lemma touch_jet (f : ℤ) (k : ℕ) : Touch (S.edge f) (xi p f ^ k) :=
  (S.touch_edge f).pow (by rw [S.edge_xi]; exact S.reg) _

lemma unit_ξ {f g} (ne : g ≠ f) : IsUnit (S.leg f (ξ p g)) :=
  S.local_xi _ (by simpa only [S.leg_ξ] using ξ_ξ_coprime (S.leg f) S.punit ne)

lemma unit_δ {f : ℤ} {i : Cut} (le : i ≤ ↑f) : IsUnit (S.leg f (δ p i)) :=
  S.local_xi _ (by simpa only [S.leg_ξ] using δ_ξ_coprime (S.leg f) S.punit le)

lemma unit_jump {f : ℤ} {i k : Cut} (le : i ≤ k) (hf : k ≤ ↑f ∨ ↑f < i) :
    IsUnit (S.leg f (jump p i k)) :=
  S.local_xi _ (by simpa only [S.leg_ξ] using jump_ξ_coprime (S.leg f) S.punit le hf)

lemma δ_assoc {f : ℤ} {i : Cut} (lt : ↑f < i) :
    Associated (S.leg f (δ p i)) S.uniform := by
  have lt' : (↑f : Cut) < ↑(f + 1) := WithBot.coe_lt_coe.mpr (by omega)
  have le : (↑(f + 1) : Cut) ≤ i := by
    induction i using WithBot.recBotCoe with
    | bot => simp at lt
    | coe i =>
      rw [WithBot.coe_lt_coe] at lt
      rw [WithBot.coe_le_coe]
      omega
  rw [← δ_mul_jump p le, ← δ_mul_jump p lt'.le, map_mul, map_mul]
  have h := (jump_assoc_succ p f).map (S.leg f)
  rw [S.leg_ξ] at h
  simpa using
    (((associated_one_iff_isUnit.mpr (S.unit_δ (f := f) le_rfl)).mul_mul h).mul_mul
      (associated_one_iff_isUnit.mpr (S.unit_jump le (.inr lt'))))

def inlet {f : ℤ} (hf : f < 1) : S.shore →+* S.O :=
  ((S.j f).comp S.shore.subtype).codRestrict _ fun x => x.property f hf

lemma inlet_land {f : ℤ} (hf : f < 1) (a) : S.inlet hf (S.land a) = S.edge f a :=
  Subtype.ext (S.j_ca _ _)

lemma xi_unit (f : ℤ) : IsUnit (S.ca (xi p f)) :=
  isUnit_of_dvd_unit
    (map_dvd S.ac (ξ_dvd_δ p (WithBot.coe_lt_coe.mpr (show f<f + 1 by omega))))
    (S.δ_unit _)

lemma shore_dvd (a b : S.shore) (ha : IsUnit (a:S.C)) :
    a ∣ b ↔ ∀ f (hf : f < 1), S.inlet hf a ∣ S.inlet hf b := by
  refine ⟨fun h _ hf => map_dvd _ h, fun h => ?_⟩
  obtain ⟨x, hx⟩ : (a:S.C) ∣ b := ha.dvd
  have hi : x ∈ S.shore := by
    intro f hf
    obtain ⟨y, hy⟩ := h f hf
    have : S.j f x = y := (ha.map (S.j f)).mul_left_cancel (by
      rw [← map_mul, ← hx]
      exact congrArg Subtype.val hy)
    exact this.symm ▸ y.property
  exact ⟨⟨x, hi⟩, Subtype.ext hx⟩

lemma shore_reg (a : S.shore) (ha : IsUnit (a:S.C)) : IsRegular a :=
  reg_of_zero fun _ hx => Subtype.ext (ha.mul_right_eq_zero.mp (congrArg Subtype.val hx))

lemma touch_land_xi {f : ℤ} (hf : f < 1) : Touch S.land (xi p f) := by
  have h : Touch ((S.inlet hf).comp S.land) (xi p f) := by
    rw [show (S.inlet hf).comp S.land = S.edge f from RingHom.ext (S.inlet_land hf)]
    exact S.touch_edge _
  refine h.middle fun x hx => (S.shore_dvd _ _ (S.xi_unit _)).mpr fun g hg => ?_
  by_cases he : f = g
  · subst g; exact hx
  · rw [S.inlet_land]; exact (S.unit_ξ he).dvd

end Surface

abbrev μ (p : ℕ) [Fact p.Prime] := δ p (↑(1 : ℤ))
abbrev mu (p : ℕ) [Fact p.Prime] := incQ p (μ p)

lemma good_μ (p : ℕ) [Fact p.Prime] : (board p).Good p (μ p) 2 := by
  simpa [μ] using Bench.good_delta (x := RingHom.id (AinfC p)) (b := board p) rfl
    (m := 0) (n := p) (by simpa using (Fact.out : p.Prime).one_lt)

namespace Surface

variable (S : Surface p)

lemma reg_mu : IsRegular (S.land (mu p)) := S.shore_reg _ (S.δ_unit _)

namespace Sees
variable {S} (d : S.Sees)
include d

lemma touch_disk : Touch (d.map.comp S.land) (mu p) :=
  (good_μ p).touch' _ d.inlet

lemma touch_land : Touch S.land (mu p) := by
  refine d.touch_disk.middle fun x hx =>
    (S.shore_dvd _ _ (S.δ_unit _)).mpr fun f hf => ?_
  have hf' := WithBot.coe_lt_coe.mpr hf
  have hv : xi p f ∣ mu p := map_dvd _ (ξ_dvd_δ p hf')
  have h := (S.touch_land_xi hf).right (d.touch_disk.of_dvd hv)
  have : S.land (xi p f) ∣ x :=
    h.reflect ((map_dvd _ (map_dvd _ hv)).trans hx)
  apply dvd_trans _ (map_dvd _ this)
  rw [S.inlet_land, S.inlet_land, S.edge_xi]
  exact (S.δ_assoc hf').dvd

lemma touch_mu (k : ℕ) : Touch S.land (mu p ^ k) :=
  d.touch_land.pow S.reg_mu k

lemma dvd_mu {x : AinfC p} (k : ℕ)
    (h : ∀ f : ℤ, f < 1 → S.uniform ^ k ∣ S.leg f x) :
    μ p ^ k ∣ x := by
  apply ((good_μ p).pow k).contract
  rw [← d.inlet, ← d.inlet, (incQ p).map_pow, S.land.map_pow]
  apply map_dvd
  refine (S.shore_dvd _ _ ?_).mpr fun f hf => ?_
  · exact (S.δ_unit _).pow _
  rw [map_pow, S.inlet_land, S.inlet_land]
  exact ((S.δ_assoc (WithBot.coe_lt_coe.mpr hf)).pow_pow.dvd).trans (h f hf)

lemma dvd_δ {x : AinfC p} (i : Cut) (k : ℕ)
    (h : ∀ f : ℤ, ↑f < i → S.uniform ^ k ∣ S.leg f x) :
    δ p i ^ k ∣ x := by
  induction i using WithBot.recBotCoe with
  | bot => simp
  | coe i =>
    have q : phi p (1 - i) (δ p i ^ k) ∣ phi p (1 - i) x := by
      rw [map_pow, phi_δ, ← WithBot.coe_add, show i + (1 - i)=1 by omega]
      apply d.dvd_mu k
      intro g hg
      rw [show g = (g + i - 1) + (1 - i) by omega, S.leg_shift]
      exact h _ (WithBot.coe_lt_coe.mpr (by omega))
    simpa using map_dvd (phi p (1 - i)).symm q

lemma inc_inj : Function.Injective S.ac := by
  intro x y h
  apply (board p).i_inj p
  rw [← d.inlet, ← d.inlet]
  exact congrArg _ (Subtype.ext h)

end Sees
end Surface
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
