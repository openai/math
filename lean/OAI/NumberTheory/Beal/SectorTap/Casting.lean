module

public import OAI.NumberTheory.Beal.SectorTap.Basic
public import OAI.NumberTheory.Beal.SectorTap.Extension
public import OAI.NumberTheory.Beal.SectorTap.Box
public import OAI.NumberTheory.Beal.SectorTap.Site

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter NumberField Real

/-- Single-cut fee. `n` counts integer coordinates, `H` is depth,
`D` bounds sector length, `R` bounds initial log-radius, `ℓ` is slack. -/
@[expose] def fee (n H D R ℓ : ℝ) : ℝ :=
  H * n * (R + 14 + 4*D) * exp (-ℓ/4)

theorem fee_tendsto (n H D R : ℝ) :
    Tendsto (fee n H D R) atTop (nhds 0) := by
  have ht : Tendsto (fun ℓ : ℝ => -ℓ/4) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
  unfold fee
  simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (H*n*(R+14+4*D))

private theorem absorb {D R ℓ : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    (4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹ ≤
      (R + 14 + 4*D) * exp (-ℓ/4) := by
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add,
    show -ℓ/4 + ℓ/2 = ℓ/4 by ring]
  have hv := Real.add_one_le_exp (ℓ/4)
  have hw : 1 ≤ exp (ℓ/4) := one_le_exp_iff.mpr (by positivity)
  nlinarith

private theorem fee_bound {n H D R ℓ w v x y : ℝ}
    (hn : 0 ≤ n) (hH : 0 ≤ H) (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hu : w ≤ H * (1 + exp (ℓ/2) * D))
    (hv : w ≤ v + H * (exp (ℓ/2))⁻¹)
    (hb : y ≤ n * (R+2*ℓ+2))
    (hx : x ≤ y + n * (4 * exp (-ℓ))) :
    w*x - v*y ≤ fee n H D R ℓ := by
  have hs : 1 ≤ exp (ℓ/2) := one_le_exp_iff.mpr (by positivity)
  have hu' : w ≤ H * (exp (ℓ/2) * (1+D)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith) hH)
  calc
    _ = w * (x-y) + (w-v)*y := by ring
    _ ≤ (H * (exp (ℓ/2) * (1+D))) * (n * (4 * exp (-ℓ)))
        + (H * (exp (ℓ/2))⁻¹) * (n * (R+2*ℓ+2)) := by
      refine add_le_add ?_ (mul_le_mul ((sub_le_iff_le_add').mpr hv) hb hy (by positivity))
      rw [mul_comm w, mul_comm (H * _)]
      exact mul_le_mul ((sub_le_iff_le_add').mpr hx) hu' hw (by positivity)
    _ = H*n * ((4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹) := by
      have he : exp (ℓ/2) * exp (-ℓ) = (exp (ℓ/2))⁻¹ := by
        rw [← exp_add, ← exp_neg]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ H*n * ((R + 14 + 4*D) * exp (-ℓ/4)) :=
      mul_le_mul_of_nonneg_left (absorb hD hR hℓ) (by positivity)
    _ = _ := by rw [fee, mul_assoc (H*n)]

variable {ι : Type} {u : Ultrafilter ι}
variable {K X J S : Type} [Field K] [Finite X] [Nonempty X] [Finite J] [Finite S]
variable {A : Env X} {c : Cut} {H D R ℓ : ℝ} {r : J → ℝ}
variable {f : X → J → 𝓞 K}

private theorem exists_one (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    {I T : Sector} (houter : I ≤ c.I) (hle : T ≤ I) (hinner : c.J ≤ T)
    (hside : T.lo = I.lo ∨ T.hi = I.hi) (hD : I.hi - I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j + ℓ ≤ R + 2*ℓ)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ e : Read L (fun _ => A.prod (Env.atom T (Box S (fun j => r j + ℓ)))),
      Extension A Prod.fst e (fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (z i w).1 j - (z i w).2.val b j) := by
  obtain ⟨p, hp, hu, hv⟩ := exists_site hle hside hD hH (exp_pos (ℓ/2))
  let g (z : X × Box S (fun j => r j + ℓ)) := f z.1 - z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed I g := by
    intro z z' h
    unfold g
    rw [hf h.1, h.2 hle]
  have hD0 := (sub_nonneg.mpr I.lt.le).trans hD
  refine ⟨Read.tap p (fun _ => g), Extension.fresh_tap L T p g hg ?_ ?_, ?_⟩
  · intro x y y' h
    exact Box.val_injective b (sub_right_injective h)
  · exact fee_bound (by positivity) hH hD0 hR hℓ
      (I.width_nonneg (fun _ _ => le_max_right ..))
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos))
      hu hv (log_card_Box_le (by positivity) hub) (log_range_sub b f hr hx hℓ)
  · intro W z hz j
    obtain ⟨ha, hat⟩ := World.sees_tap.mp hz
    have ht := ha.typed (.of_forall fun _ => hg.mono houter)
    exact World.hasTapMod_of_at (ht.map (fun _ y => y j))
      (ha.zero.map (fun _ z => g z j)) (hat.map fun _ y => y j)
      (fun r hr => hp r (hinner hr))

/-- Shadow lemma. There is an extension with fresh box variables of type
`c.J`, whose difference from the original vector is supplied exactly on that
sector to depth `H`. The ambient environment for the extension is a product
of an unspecified environment and fresh box variables (so means of box-only
functions use just box-uniform means). -/
theorem exists_cast (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hD : c.I.hi - c.I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Env Y)
      (e : Read L (fun _ => B.prod (Env.atom c.J (Box S (fun j => r j + ℓ + ℓ)))))
      (proj : Y × Box S (fun j => r j + ℓ + ℓ) → X),
      Extension A proj e (2 * fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (proj (z i w)) j - (z i w).2.val b j) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo, c.I.hi, c.J.lt.trans_le hh⟩
  have ho : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hi : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  obtain ⟨e₁, k₁, s₁⟩ := exists_one (c := c) L b le_rfl ho hi (.inr rfl)
    hD hH hR hℓ hf hr (fun j => by linarith [hub j]) hx
  let g (z : X × Box S (fun j => r j + ℓ)) := z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed T g := by
    intro z z' h
    unfold g
    rw [h.2 le_rfl]
  have hD' : T.hi - T.lo ≤ D := (sub_le_sub_left hl _).trans hD
  obtain ⟨e₂, k₂, s₂⟩ := exists_one (r := fun j => r j + ℓ)
    L b ho hi le_rfl (.inl rfl) hD' hH hR hℓ hg
    (fun j => add_nonneg (hr j) hℓ) (fun j => by linarith [hub j])
    (fun z j i => z.2.val_bound b j i)
  rw [two_mul]
  refine ⟨_, inferInstance, inferInstance, _, _, _, k₁.comp k₂, fun W z hz j => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := k₂.sees_sup.mp hz
  refine ((s₁ W _ hz₁ j).add (s₂ W z hz₂ j)).congr <| .of_forall fun _ => funext fun _ => ?_
  exact sub_add_sub_cancel _ _ _

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
