module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DoubleSlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel

open P1 Common Filter Synthetic _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable (k : Kernel) {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  (j : F →ₐ[ℚ] Qbar)
  (e : Cycle Gal(F/ℚ))

private def rx (a : ℝ) (g : Gal(F/ℚ)) : Prescription :=
  ⟨k.probe j ⊥ a g, k.probe_nonneg _ _ _ _, k.probe_compact .., 0, fun _ => rfl, le_rfl⟩

def readSlot (L : LocalLen C) (R : ChDiagram (Divisor Bool) C) (c : ℝ)
    (D : Divisor Bool) (n : ℕ) : ℝ :=
  let p := k.probe j ⊥ 0 1
  let q := k.probe j ⊥ (schedule n) (e.atN n)
  let ps := [seamCut false true ⟨p,k.probe_nonneg _ _ _ _⟩, seamCut false true ⟨q,k.probe_nonneg _ _ _ _⟩]
  p.mu * q.nu + q.mu * p.nu - L.len (((KSlot R ps).obj D).homology 0) / c

variable {L : LocalLen C} {R : ChDiagram (Divisor Bool) C} {c : ℝ}
    {G : Rules (Divisor Bool)}

theorem readSlot_eq (n : ℕ) (D : Divisor Bool)
    (hd : apart (k.probe j ⊥ 0 1) (k.probe j ⊥ (schedule n) (e.atN n)))
    (hr : IsFrame 0 0 G R) (ha : (L.slotStat R).Agrees Finset.univ [] c) (hc : 0 < c) :
    k.readSlot j e L R c D n = k.centered j e n := by
  let p := k.rx j 0 1
  let q := k.rx j (schedule n) (e.atN n)
  obtain ⟨M,hp,hq⟩ := Prescription.common_level p q
  have hx : p.Disjoint q := ⟨hd, Apart.zero_left (0 : Pole)⟩
  have h := (Prescription.double_slot (Equiv.refl _) hp hq hx hr ha D).2
  rw [(Prescription.total hp hq hx).tsum_eq] at h
  simp [p,q,rx,Prescription.cut,Prescription.mu,Prescription.nu,
    show unaryCut (S := Seam) false (⟨0,le_rfl⟩ : Cut Pole) = 0 from Subtype.ext (Twist.unary_zero ..)] at h
  simp only [readSlot]
  rw [h, mul_div_cancel_left₀ _ hc.ne', centered, test, twice, pair, Seam.toProfile_add,
    Profile.energy_add, k.probe_energy j ⊥ (schedule n)]
  ring

open scoped Topology

theorem readSlot_limit (D : ℕ → Divisor Bool)
    (hr : IsFrame 0 0 G R) (ha : (L.slotStat R).Agrees Finset.univ [] c) (hc : 0 < c)
    (r : Irr Gal(F/ℚ)) (y : ℝ) :
    Tendsto (read e (fun n => k.readSlot j e L R c (D n) n) r y) atTop
      (𝓝 (mult r y * (k.theta y : ℂ)^2)) := by
  apply k.read_limit j
  apply Noise.eventually
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*k.radius))] with n hn
  refine k.readSlot_eq j e n (D n) ?_ hr ha hc
  intro z
  by_contra! h
  have ht : (n : ℝ) ≤ schedule n := by
    unfold schedule
    calc
      _ ≤ n + √2 * (n:ℝ)^2 := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])
  linarith [(abs_le.mp (k.probe_support _ _ _ _ _ h.1)).2,
    (abs_le.mp (k.probe_support _ _ _ _ _ h.2)).1]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel
