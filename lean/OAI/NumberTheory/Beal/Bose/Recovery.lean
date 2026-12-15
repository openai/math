module

public import OAI.NumberTheory.Beal.Bose.RadialBounds

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {I : Sector} {h s t : ℝ}
variable {X Y : ι B → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {f g : ∀ i, X i → L.R i} {r : ∀ i, Y i → L.R i}

theorem request_congr (he : ∀ᶠ i in U B, ∀ z, f i z = g i z) :
    request L I f h s = request L I g h s :=
  Probe.read_congr etype (he.mono fun _ hi => funext hi) _

theorem comap_request (L : LocalModel B p) (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ)
    (k : ∀ i, Y i → X i) :
    (request L I f h s).comap k = request L I (fun i z => f i (k i z)) h s :=
  Read.comap_read (.of_forall fun _ => Env.local_atom.mpr Env.typed_atom) etype _

theorem testPrice_equiv (e : ∀ i, Y i ≃ X i) (he : ∀ᶠ i in U B, ∀ z, f i (e i z) = r i z) :
    testPrice L I f h s = testPrice L I r h s := by
  rw [testPrice, testPrice, ← Read.cost_comap (iso_atom I e), comap_request, request_congr he]

theorem request_const (x : ∀ i, L.R i) :
    request L I (fun i (_ : X i) => x i) h s = ⊥ := by
  refine Read.ext fun W y hy => ?_
  rw [request, World.sees_read etype, World.sees_bot]
  exact and_iff_left (W.has_const ..)

theorem request_add (f g : ∀ i, X i → L.R i) :
    request L I (fun i z => f i z + g i z) h s ≤ request L I f h s ⊔ request L I g h s := by
  refine Read.le_iff.mpr fun W x => ?_
  unfold request
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, hx.1.2.add hx.2.2⟩

variable [Costs]

theorem request_mul (f g : ∀ i, X i → L.R i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    request L I (fun i z => f i z * g i z) h (s+t) ≤ request L I f h s ⊔ request L I g h t := by
  refine Read.le_iff.mpr fun W x => ?_
  unfold request
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, has_query_bilin Shape.mul hs ht hx.1.2 hx.2.2⟩

theorem request_pow (f : ∀ i, X i → L.R i) (hs : 0 ≤ s) (n : ℕ) :
    request L I (fun i z => f i z ^ n) h (n*s) ≤ request L I f h s := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [request_const]
    exact bot_le
  | succ n ih =>
    simp_rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (request_mul (fun i z => f i z ^ n) f (by positivity) hs).trans
      (sup_le ih le_rfl)

/-- If auxiliary values depend just on a tap at the destination, we can
query them. -/
theorem request_le_tap {Z : ι B → Type} (x : ∀ i, X i → Z i) (y : ∀ i, Z i → L.R i)
    (hs : 0 ≤ s) :
    request L I (fun i z => y i (x i z)) h s ≤ Read.tap (up h) x := by
  refine Read.le_iff.mpr fun W z => ?_
  rw [World.sees_tap, request, World.sees_read etype]
  rintro ⟨hz, ha⟩
  have ht := hz.typed (etype (f := fun i w => y i (x i w)))
  have hle : radial L I h s ≤ Probe.tap 0 ⊔ Probe.tap (up h) :=
    query_le_taps (S := Shape.id) hs
  refine ⟨hz, World.Has.mono ?_ hle⟩
  rw [World.has_sup, World.has_tap, World.has_tap]
  exact ⟨⟨ht, hz.zero.map (fun i w => y i (x i w))⟩, ht, ha.map y⟩

/-- Multiplication by a lab scalar shifts the score. -/
theorem request_scale (f : ∀ i, X i → L.R i) {u : B} (hu : u ∈ L.O)
    (hk : L.av u = Real.exp (-t)) (hs : 0 ≤ s) :
    request L I (fun i z => L.red i u * f i z) h s = request L I f h (s+t) := by
  have hp : (radial L I h s).pull 0 (fun i => AddMonoidHom.mulLeft (L.red i u)) =
      radial L I h (s+t) :=
    pull_query_scale (S := Shape.id) hs hu hk
  unfold request
  rw [← hp, read_pull _ _ etype]
  rfl

section

omit [Costs]

omit [Field B] [CharZero B] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] in
private theorem atom_prod :
    (fun i => Env.atom I (X i × Y i)) =
      fun i => (Env.atom I (X i)).prod (Env.atom I (Y i)) := by
  funext i
  ext J x y
  simp [Prod.ext_iff, imp_and]

theorem cost_request_fst (f : ∀ i, X i → L.R i) :
    (request L I (fun i (z : X i × Y i) => f i z.1) h s).cost = (request L I f h s).cost := by
  rw [← comap_request _ _ _ _ _ (fun _ => Prod.fst), atom_prod]
  exact Read.cost_left ..

private theorem decouple {S : Test L.series I X} {T : Test L.series I Y}
    {R : Test L.series I (fun i => X i × Y i)}
    (ht : T.comap (fun _ => Prod.snd) ≤ R) (D : Test L.series I Y)
    (hs : S.comap (fun _ => Prod.fst) ≤ R ⊔ D.comap (fun _ => Prod.snd)) :
    S.cost + T.cost ≤ R.cost := by
  revert R
  unfold Test
  rw [atom_prod]
  exact fun h₁ h₂ => Read.cost_decouple h₁ D h₂

end

variable {q : ∀ i, X i × Y i → L.R i}

/-- Joint lower bound. Product letter queries recover a second-letter query;
and after adjoining the query on a factor depending on that second letter,
they recover a first-letter query via multiplication. -/
theorem testPrice_joint (hs : 0 < s) (ht : 0 < t)
    (hr : request L I (fun i z => r i z.2) h t ≤ request L I q h s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s + testPrice L I r h t ≤ testPrice L I q h s := by
  rw [← Asymptotic.const_le (u := U B), map_add, ← cost_request _ _ _ _ hs,
    ← cost_request _ _ _ _ ht, ← cost_request _ _ _ _ hs]
  refine decouple ?_ (request L I d h 0) ?_
  · rwa [comap_request]
  · rw [comap_request, comap_request, ← request_congr hd]
    simpa using request_mul (I := I) (h := h) q (fun i z => d i z.2) hs.le (le_refl 0)

theorem testPrice_recover (hs : 0 < s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s ≤ testPrice L I q h s := by
  refine (le_add_of_nonneg_right (testPrice_nonneg L I (fun i (_ : Y i) => 0) h hs)).trans
    (testPrice_joint hs hs ?_ d hd)
  rw [request_const]
  exact bot_le

/-- Adding precision noise. -/
theorem testPrice_noise (hs : 0 < s) (ht : 0 < t)
    (g : ∀ i, X i × Y i → L.R i) {u : B}
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-t))
    (hq : ∀ᶠ i in U B, ∀ z, q i z = f i z.1 + L.red i u * g i z) :
    testPrice L I q h s ≤ testPrice L I f h s + boseCost h t := by
  have ha : request L I q h s ≤
      request L I (fun i z => f i z.1) h s ⊔ request L I g h (s+t) := by
    rw [request_congr hq, ← request_scale g hu hk hs.le]
    exact request_add _ _
  have hb := ((request_ub L I g h (add_pos hs ht)).sup_left _).mono ha le_rfl
  have hc := hb.cost
  rw [sup_bot_eq, cost_request_fst, cost_request _ _ _ _ hs,
    cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le] at hc
  exact hc.trans (add_le_add le_rfl ((pot_anti L I h ht (le_add_of_nonneg_left hs.le)).trans
    (pot_le _ _ _ ht)))

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
