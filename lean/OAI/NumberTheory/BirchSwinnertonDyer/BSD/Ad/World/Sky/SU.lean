module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs

/-!
From a lower cap, exact control of controlled diagonal SU(2)
at matched temperature. Thus also cost estimates there for controlled
positive diagonal spins. Cf. Ad F.3.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky

open CAT Info

variable {S : World} {X G : Type} [Finite X] [Nonempty X] [Finite G] [Nonempty G]
variable {x : S.Sky X} {t : ℝ}

theorem beacon_pays_unitary {l : ℝ} (ht : t ≤ l) {g : ℕ → ℕ → X → MatU G}
    (hu : ∀ m i y, (g m i y).Unitary) :
    (S.beacon X l).Pays t g 0 := by
  refine ⟨⟨_,0,fun m i y => (hu m i y).bound⟩,rfl,?_⟩
  refine (fee_beacon t _ ht (c:=0) ?_).trans (by simp)
  intro m i
  change avg (fun y => (g m i y).charge) ≤ 0
  simp [fun y => (hu m i y).charge]

theorem Pays.ten_snd {g : ℕ → ℕ → X → MatU G} {c : ℝ} (h : x.Pays t g c)
    {Y : Type} [Finite Y] [Nonempty Y] (y : S.Sky Y) :
    (y ⊗ₛ x).Pays t (fun m i z => g m i z.2) c := by
  have := h.ten y
  rw [← ten_swap] at this
  exact this.perm _

/-- Gates conjugate to their inverse by a unitary are especially easy
to turn into controlled gates. Toggle an ancillary bit conditional on `a`
(guaranteed by Lower), then the bit in turn can control any unitary on
the quantum ghost. Use a ratio of gates before/after toggle; conjugate
depending on the bit to remove the sign dependence. -/
private theorem toggle (hx : x.Lower t) {u v : ℕ → ℕ → MatU G}
    (hu : ∀ m i, (u m i).Unitary)
    (hv : ∀ m i, (v m i).Unitary)
    (inv : ∀ m i, v m i * (u m i)⁻¹ * (v m i)⁻¹ = u m i)
    (a : X → Prop) [DecidablePred a] :
    x.Pays t (fun m i y => if a y then u m i else 1) 0 := by
  let s := x ⊗ₛ S.beacon (Fin 2) t
  have gate {w : ℕ → ℕ → MatU G} (h : ∀ m i, (w m i).Unitary) :
      s.Pays t (fun m i y => if y.2 = 1 then w m i else 1) 0 :=
    Pays.ten_snd (beacon_pays_unitary le_rfl (g:=fun m i j => if j = 1 then w m i else 1)
      (fun m i _ => by split; exact h m i; exact .one)) x
  let f : X → Equiv.Perm (Fin 2) := fun y =>
    if a y then Equiv.swap 0 1 else .refl _
  have hf : control f ◂ₛ s = s := hx f
  have h := gate hu
  rw [← hf] at h
  have p := (h.perm _).mul_zero (gate hu).inv
  refine Pays.of_ten (y:=S.beacon (Fin 2) t)
    ((((gate hv).mul_zero p).mul_zero (gate hv).inv).congr ?_)
  rintro m i ⟨y,j⟩
  by_cases hy : a y <;> fin_cases j <;> simp [hy,control_apply,f,inv]

theorem Lower.pays_unitary (hx : x.Lower t) {u v : ℕ → ℕ → X → MatU G}
    (hu : ∀ m i y, (u m i y).Unitary)
    (hv : ∀ m i y, (v m i y).Unitary)
    (inv : ∀ m i y, v m i y * (u m i y)⁻¹ * (v m i y)⁻¹ = u m i y) :
    x.Pays t u 0 := by
  classical
  have aux (s : Finset X) :
      x.Pays t (fun m i y => if y ∈ s then u m i y else 1) 0 := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact Pays.one
    | @insert y s hy ih =>
      refine ((toggle hx (hu:=fun m i => hu m i y) (hv:=fun m i => hv m i y)
        (inv:=fun m i => inv m i y) (· = y)).mul_zero ih).congr ?_
      intro m i z
      by_cases hz : z = y <;> simp [hz,hy]
  let := Fintype.ofFinite X
  simpa using aux Finset.univ

theorem Lower.pays_spin (hx : x.Lower t) {u : ℕ → ℕ → X → ℂˣ}
    (hu : ∀ m i y, ‖(u m i y : ℂ)‖ = 1) :
    x.Pays t (fun m i y => MatU.spin (u m i y)) 0 :=
  hx.pays_unitary
    (fun m i y => (MatU.unitary_spin _).mpr (hu m i y))
    (fun _ _ _ => MatU.Unitary.flip)
    (fun m i y => by rw [MatU.flip_inv, ← MatU.spin_inv, MatU.flip_spin, MatU.spin_inv, inv_inv])

open MatU (block spin)

theorem Lower.pays_block_spin (hx : x.Lower t) {u : ℕ → ℕ → X → G → ℂˣ}
    (hu : ∀ m i y g, ‖(u m i y g : ℂ)‖ = 1) :
    x.Pays t (fun m i y => block (fun g => spin (u m i y g))) 0 :=
  hx.pays_unitary
    (fun m i y => .block (fun g => (MatU.unitary_spin _).mpr (hu m i y g)))
    (fun _ _ _ => MatU.Unitary.block (fun _ => MatU.Unitary.flip))
    (fun m i y => by
      rw [← MatU.block_inv, ← MatU.block_inv, ← MatU.block_mul, ← MatU.block_mul]
      refine congrArg block (funext fun g => ?_)
      rw [MatU.flip_inv, ← MatU.spin_inv, MatU.flip_spin, MatU.spin_inv, inv_inv])

theorem Lower.cost_high (hx : x.Lower t) {a : ℝ} (ha : 1 ≤ a)
    {z : X → G → ℂ} (hz : ∀ y g, ‖z y g‖ ≤ Real.exp a) :
    x.cost t (fun y => block (fun g => MatU.high (z y g))) ≤ 2 * (S.μ * a) := by
  let R := Real.exp a / 2
  have hr := Real.add_one_le_exp a
  have hb : (MatU.high R).Bound a := .high (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by unfold R; positivity)]
    unfold R; linarith)
  have aux (u : X → G → ℂˣ) (hu : ∀ y g, ‖(u y g : ℂ)‖ = 1) :
      x.Pays t (fun _ _ y =>
        block (fun g => spin (u y g) * MatU.high R * (spin (u y g))⁻¹))
        (S.μ * a) := by
    simp only [MatU.block_mul, MatU.block_inv]
    have h := hx.pays_block_spin (fun _ _ => hu)
    exact (h.zero_mul (Pays.ghost x t (fun _ _ => .block (fun _ => hb)))).mul_zero h.inv
  choose u v hu hv h using fun y g => MatU.exists_high_split
    ((hz y g).trans (show Real.exp a ≤ 2 * R by unfold R; linarith))
  rw [← pays_const, two_mul]
  simp only [h]
  refine ((aux u hu).mul (aux v hv).inv).congr ?_
  intro
  simp only [MatU.block_mul, MatU.block_inv]
  simp

theorem Lower.cost_low (hx : x.Lower t) {a : ℝ} (ha : 1 ≤ a)
    {z : X → G → ℂ} (hz : ∀ y g, ‖z y g‖ ≤ Real.exp a) :
    x.cost t (fun y => block (fun g => MatU.low (z y g))) ≤ 2 * (S.μ * a) := by
  rw [← cost_conj x t _ _ (.block (fun _ => .flip))]
  simp only [← MatU.block_inv, ← MatU.block_mul, MatU.flip_inv, MatU.flip_low]
  exact hx.cost_high ha hz

theorem Lower.cost_spin (hx : x.Lower t) {a : ℝ} (ha : 1 ≤ a)
    {u : X → G → ℂˣ} (hu : ∀ y g, |Real.log ‖(u y g : ℂ)‖| ≤ a) :
    x.cost t (fun y => block (fun g => spin (u y g))) ≤ 6 * (S.μ * a) := by
  obtain ⟨p,hp,factor⟩ := MatU.exists_spin_factor
  simp only [factor, MatU.block_mul]
  have h := hx.cost_high ha (z:=fun y g => u y g) (fun y g => by
    rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (u y g).ne_zero)]
    exact (abs_le.mp (hu y g)).2)
  rw [← pays_const]
  replace h := (pays_const _).mpr h
  refine (((h.mul ((pays_const _).mpr (hx.cost_low ha ?_))).mul h).mul_zero
    (Pays.unitary x t (fun _ _ => .block (fun _ => hp)))).mono (by linarith)
  intro y g
  rw [norm_neg, norm_inv, ← Real.log_le_iff_le_exp
    (inv_pos.mpr (norm_pos_iff.mpr (u y g).ne_zero)), Real.log_inv]
  exact neg_le.mp (abs_le.mp (hu y g)).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
