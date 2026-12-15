module

public import OAI.NumberTheory.Beal.SpectralBound.ShallowMarkers

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

open Cell

variable {z : Scene s} {m : ℕ} {H : ℝ}

section Far

variable [IsGalois ℚ K] [JetAPI K]
    (L : ScaledModel v S.κ) [L.WindowLaws]

private theorem far_plan (hu : v.abv (discr K) = 1) :
    Plan L (Echo.depth s.band v.resPrime) 0
      (fun o => Echo.amount s.band S.κ o.band v.resPrime) := by
  have hl := (Echo.depth_pos s.band v.resPrime).le
  constructor
  · intro j b
    rw [sub_zero, mul_left_comm, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    exact Afford.many fun _ => win_full L _ j b hl _ _ (s.band.len_scale _ S.κ_pos)
  · intro j b o hlen
    let τ := o.σ * frob v
    refine ⟨.inl (.inl (s.slot τ)), win_save L _ j b hl _ o hlen
      (Echo.window _ S.κ_pos _ _) (fun r _ => Echo.le_old _ S.κ_pos _ _ _ r) ?_⟩
    intro W x hx
    have h := (World.sees_finset_sup.mp hx).2 τ (Finset.mem_univ _)
    rw [win, Win.sees_read, Band.lid_zero] at h
    rw [show o.σ⁻¹ = frob v * τ⁻¹ by simp [τ], mul_smul]
    have hw := Echo.window s.band S.κ_pos o.band v.resPrime
    refine JetAPI.realizesProfile_frob S.κ_pos hu hw (fun _ => Echo.low _ S.κ_pos _ _) ?_
    exact h.2.mono (Band.window_up ..).toRadial
      (hw.dilate (Echo.p_pos _)).toRadial (fun r _ => Echo.le_new _ S.κ_pos _ _ _ r)

theorem far_lab [Nonempty A] (hv : v ∉ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime := by
  simpa only [State.rebate, mul_zero, sub_zero] using
    (far_plan L (z.covers.disc v hv)).bound (Echo.depth_pos ..).le hr

end Far

section Near

open MeasureTheory

variable [IsGalois ℚ K] (L : ScaledModel v S.κ) [L.WindowLaws]

private theorem live_near (hz : Prepared z) (hv : v ∈ z.small)
    (j : A × Fin q) (b : Bool) :
    Afford (live L z.low j b) ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * limit S z.low - 2*z.loss v)) := by
  have hk := S.κ_pos
  obtain ⟨p⟩ := hz.leaf _ hv L hk (S.P.angle.side b)
  let f (i : s.Rows) := S.P.sig (j.1, .inl (.inl i)) b j.2
  let y (_ : L.ι) (x : S.P.Assign) (i : s.Rows) := modO p.N (f i x)
  have ty : ∀ᶠ n in L.U, S.P.env.Typed (S.P.angle.side b) (y n) :=
    .of_forall fun _ _ _ h => funext fun _ => congrArg _ (S.P.typed_sig _ _ _ h)
  let R : Read L.series (fun _ => S.P.env) := p.probe.read y
  have base : Afford R ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * s.band.len * z.low - 2*z.loss v)) :=
    Afford.base ty p.probe p.floor (by rw [p.cap, Angle.mass_side])
  let D := s.band.scale (S.κ/2) (by positivity)
  have hi : ∫ r, D.up 0 z.low r ∂logHaar = s.band.len * z.low := by
    simpa only [max_eq_right z.low_pos.le, sub_zero, D, Band.len_scale] using D.integral_up 0 z.low
  have hle (r) (hr : 0 < r) :
      D.up 0 z.low r ≤ (S.P.angle.leaf S.band).up 0 z.low r := by
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, Band.up_of_mem]
      apply S.P.angle.mem_leaf_of_double
      rw [State.band, Band.mem_scale, show 2*r/S.κ = r/(S.κ/2) by field_simp]
      exact (Band.mem_scale ..).mp hd
    · rw [D.up_of_notMem _ _ hd]; exact (Band.window_up ..).le hr
  have over : Afford (live L z.low j b) R
      (Module.finrank ℚ K * (S.P.angle.ω * (limit S z.low - s.band.len * z.low))) := by
    rw [← hi, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    refine Afford.many fun τ => win_save L _ _ _ z.low_pos.le _ _ (s.band.len_scale _ hk)
      (D.window_up _ _) hle ?_
    intro W x hx
    obtain ⟨ha,hp⟩ := (World.sees_read ty).mp hx
    exact p.supply (fun i n w => f i (x n w))
      (fun _ => ha.typed (.of_forall fun _ => S.P.typed_sig ..))
      (fun i => ha.zero.map (fun _ => f i)) hp τ
  exact (over.trans base).weaken (le_of_eq (by ring))

theorem near_lab [Nonempty A] (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S z.low) ≤ capAt S z.low - 4*z.loss v := by
  have plan : Plan L z.low (2*z.loss v) (fun _ => 0) := by
    refine ⟨live_near L hz hv, ?_⟩
    intro j b o hlen
    simp only [sub_zero]
    exact ⟨.inl (.inr 0), (win_full L _ _ _ z.low_pos.le _ _ hlen).mono le_rfl bot_le⟩
  rw [show 4*z.loss v = 2*(2*z.loss v) by ring]
  simpa using plan.bound z.low_pos.le hr

end Near

end OAI.NumberTheory.Beal.SpectralBound
