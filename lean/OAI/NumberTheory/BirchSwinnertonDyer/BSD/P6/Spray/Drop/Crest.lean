module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Weave.Weave

/-!
# Changing Kummer tags and the ℓ trick
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

section

variable {J : Subgroup (Zephyr p)} {I I' : Type} {n : ℕ} [MulAction J I]
variable {Φ : Sea p ≃+* ℂ} {u v : I → Sea p}
variable {a b : J → I → ZMod (p.val ^ n)}

namespace Weave

def notes (J : Subgroup (Zephyr p)) (Φ : Sea p ≃+* ℂ) (n : ℕ) (u : I → Sea p)
    (g : J) (i : I) : ZMod (p.val ^ n) :=
  tag Φ n (u i) g

def cords (a : J → I → ZMod (p.val ^ n)) : Cord J I n :=
  fun g i => Zinc.cast (a g i)

def tune (J : Subgroup (Zephyr p)) (Φ : Sea p ≃+* ℂ) (n : ℕ) (u : I → Sea p) :
    Cord J I n := cords (notes J Φ n u)

omit [MulAction J I] in
lemma tune_apply (g : J) (i : I) :
    tune J Φ n u g i = kappa Φ n (u i) g := rfl

end Weave

open Weave

lemma Strings.notes (hu : Strings J u) : Tunes Φ u (notes J Φ n u) := by
  refine ⟨fun i => bud n (u i), fun _ => bud_pow .., fun g i => ?_⟩
  beta_reduce
  rw [Weave.notes, tooth_tag_div _ _ (hu.ne i), div_mul_cancel₀ _ (bud_ne _ (hu.ne i)),
    ← hu.smul]
  rfl

private lemma root_ne {x y : Sea p} {N : ℕ} [NeZero N] (h : x ^ N = y) (hy : y ≠ 0) :
    x ≠ 0 := by rintro rfl; rw [zero_pow (NeZero.ne _)] at h; exact hy h.symm

lemma Tunes.mul (ha : Tunes Φ u a) (hb : Tunes Φ v b) : Tunes Φ (u*v) (a+b) := by
  obtain ⟨x,hx,h⟩ := ha; obtain ⟨y,hy,h'⟩ := hb
  refine ⟨x*y, fun i => by rw [Pi.mul_apply, Pi.mul_apply, mul_pow, hx, hy], fun g i => ?_⟩
  rw [Pi.mul_apply, smul_mul', h, h', Pi.add_apply, Pi.add_apply, tooth_add, Pi.mul_apply]
  ring

lemma Tunes.div (ha : Tunes Φ u a) (hb : Tunes Φ v b) : Tunes Φ (u/v) (a-b) := by
  obtain ⟨x,hx,h⟩ := ha; obtain ⟨y,hy,h'⟩ := hb
  refine ⟨x/y, fun i => by rw [Pi.div_apply, Pi.div_apply, div_pow, hx, hy], fun g i => ?_⟩
  have hd (x y : Sea p) : g • (x/y) = (g • x)/(g • y) :=
    map_div₀ (MulSemiringAction.toRingHom _ _ g) x y
  rw [Pi.div_apply, hd, h, h', Pi.sub_apply, Pi.sub_apply, tooth_sub, Pi.div_apply,
    mul_div_mul_comm]

lemma Tunes.pow (ha : Tunes Φ u a)
    {s : I → ℕ} (hs : ∀ (g : J) i, s (g • i) = s i) :
    Tunes Φ (fun i => u i ^ s i) (fun g i => (s i : ZMod (p.val ^ n)) * a g i) := by
  obtain ⟨x,hx,h⟩ := ha
  refine ⟨fun i => x i ^ s i, fun i => ?_, fun g i => ?_⟩
  · beta_reduce; rw [pow_right_comm, hx]
  · beta_reduce; rw [hs, smul_pow', h, mul_pow, tooth_natCast_mul]

lemma Tunes.reindex (ha : Tunes Φ u a)
    [MulAction J I'] {f : I' → I} (hf : ∀ (g : J) i, f (g • i) = g • f i) :
    Tunes Φ (u ∘ f) (fun g i => a g (f i)) := by
  obtain ⟨x,hx,h⟩ := ha
  refine ⟨x ∘ f, fun i => hx _, fun g i => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hf, h]

lemma Tunes.lift {k : ℕ} (ha : Tunes Φ u a) (hu : Strings J u) (h : n ≤ k) :
    ∃ b : J → I → ZMod (p.val ^ k), Tunes Φ u b ∧
    ∀ g i, ZMod.castHom (pow_dvd_pow _ h) (ZMod (p.val ^ n)) (b g i) = a g i := by
  obtain ⟨x,hx,he⟩ := ha
  have hq : 0 < p.val ^ k / p.val ^ n := Nat.div_pos
    (Nat.le_of_dvd (pow_pos p.2.pos k) (pow_dvd_pow _ h)) (pow_pos p.2.pos n)
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (x i) hq
  have hyu (i) : y i ^ (p.val ^ k) = u i := by
    rw [← hx, ← hy, ← pow_mul, Nat.div_mul_cancel (pow_dvd_pow _ h)]
  have step (g : J) (i) : ∃ z : ZMod (p.val ^ k),
      g • y (g⁻¹ • i) = tooth Φ z * y i := by
    have hz : (g • y (g⁻¹ • i) / y i) ^ (p.val ^ k) = 1 := by
      rw [div_pow, ← smul_pow', hyu, hyu, hu.smul, smul_inv_smul, div_self (hu.ne i)]
    obtain ⟨z,hz'⟩ := exists_tooth Φ hz
    exact ⟨z, (eq_div_iff (root_ne (hyu i) (hu.ne i))).mp hz' |>.symm⟩
  choose b hb using step
  refine ⟨b, ⟨y, hyu, hb⟩, fun g i => tooth_injective Φ ?_⟩
  rw [tooth_cast]
  apply mul_right_cancel₀ (root_ne (hx i) (hu.ne i))
  rw [← he, ← hy, ← mul_pow, ← hb, ← smul_pow', hy]

variable [Finite I]

lemma Tunes.lace (ha : Tunes Φ u a) (hu : Strings J u)
    (hi : ∀ i : I, ∀ᶠ g in mist J, g • i = i) : Lace true (cords a) := by
  obtain ⟨x,hx,h⟩ := ha
  have hn i := root_ne (hx i) (hu.ne i)
  constructor
  · intro g k; funext i
    have e : a (g*k) i = a g i + chi n g.val * a k (g⁻¹ • i) := by
      apply tooth_injective Φ
      apply mul_right_cancel₀ (hn i)
      rw [← h, mul_smul, mul_inv_rev, mul_smul, h, smul_mul', h, tooth_add,
        ← smul_tooth, ← mul_assoc, mul_comm (g • _) (tooth _ _)]
      rfl
    rw [Pi.add_apply, wind, turn_true, cords, e, map_add, map_mul]
    have hh : g • Zinc.cast (a k (g⁻¹ • i)) = Zinc.cast (a k (g⁻¹ • i)) :=
      Zinc.smul_cast g.val _
    rw [← hh]; rfl
  · suffices ∀ᶠ g in mist J, ∀ i, a g i = 0 by
      exact this.mono fun g hg => funext fun i => by rw [cords, hg, map_zero]; rfl
    refine eventually_all.2 fun i => mist_zero_tag Φ (hn i) _ ?_
    exact (hi i).mono fun g hg => by rw [← h, inv_smul_eq_iff.mpr hg.symm]

lemma Tunes.dye (ha : Tunes Φ u a) (hb : Tunes Φ u b) (hu : Strings J u)
    (hi : ∀ i : I, ∀ᶠ g in mist J, g • i = i) :
    Dye true (cords a) (cords b) := by
  refine ⟨ha.lace hu hi, hb.lace hu hi, ?_⟩
  obtain ⟨x,hx,h⟩ := ha.div hb
  choose z hz using fun i => exists_tooth Φ (show x i ^ (p.val ^ n) = 1 by
    rw [hx, Pi.div_apply, div_self (hu.ne i)])
  refine ⟨fun i => Zinc.cast (z i), fun g => funext fun i => ?_⟩
  have e : chi n g.val * z (g⁻¹ • i) = a g i - b g i + z i := by
    apply tooth_injective Φ
    rw [← smul_tooth, hz, tooth_add, hz]
    exact h g i
  rw [Pi.sub_apply, Pi.sub_apply, wind, turn_true]
  have hh : g • Zinc.cast (z (g⁻¹ • i)) = Zinc.cast (z (g⁻¹ • i)) :=
    Zinc.smul_cast g.val _
  rw [hh]
  change Zinc.cast (a g i) - Zinc.cast (b g i) =
    Zinc.cast (chi n g.val) * Zinc.cast _ - Zinc.cast _
  rw [← map_mul, e, map_add, map_sub, add_sub_cancel_right]

lemma Strings.lace (hu : Strings J u)
    (hi : ∀ i : I, ∀ᶠ g in mist J, g • i = i) :
    Lace true (tune J Φ n u) :=
  hu.notes.lace hu hi

namespace Weave

private lemma ratio_change
    (hi : ∀ i : I, ∀ᶠ g in mist J, g • i = i)
    (hu : Strings J u) (hv : Strings J v)
    (π : I ≃ I) (hπ : ∀ (g : J) i, π (g • i) = g • π i)
    (e : ∀ i, v i = u (π i) / u i) :
    Dye true (tune J Φ n v) (reach π (tune J Φ n u) - tune J Φ n u) := by
  have h := (hu.notes (Φ := Φ) (n := n)).reindex hπ |>.div hu.notes
  rw [← show v = (u ∘ π) / u from funext e] at h
  unfold tune; convert hv.notes.dye h hv hi using 1
  funext g i
  simp [reach, cords]

end Weave

section Shift

variable {c : ℕ} {w : I → ZMod (p.val ^ n)} {r : I → Sea p}
variable (hi : ∀ i : I, ∀ᶠ g in mist J, g • i = i)
variable (hu : Strings J u) (hv : Strings J v) (hr : Strings J r)
variable {m : I → Zinc p n} (hm : Tint J true false m)
variable {d : Zinc p n} (hw : ∀ i, m i = d * Zinc.cast (w i))

include hi hu hv hr hm hw

lemma Shift.pair_left (h : Shift J c w u v r) :
    c • pair (tune J Φ n u) (paint m (tune J Φ n r)) =
      pair (tune J Φ n v) (paint m (tune J Φ n r)) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨π,hπ,e,s,t⟩
  · rw [one_smul]
  rw [(ratio_change hi hu hv π hπ e).pair_left ((hr.lace hi).paint hm), pair_sub_left]
  have eq : paint m (tune J Φ n r) =
      (c+1) • reach π (paint m (tune J Φ n r)) := by
    funext g i
    rw [paint_apply, Pi.smul_apply, Pi.smul_apply, reach, paint_apply, tune_apply, tune_apply,
      s, nsmul_eq_mul, hw, hw, t, map_mul, map_add, map_natCast, map_one]
    push_cast; ring
  conv_rhs => lhs; rw [eq, pair_nsmul_right, pair_permute _ _ π hπ]
  rw [add_smul, one_smul, add_sub_cancel_right]

lemma Shift.pair_right (h : Shift J c w u v r) :
    c • pair (tune J Φ n r) (paint m (tune J Φ n u)) =
      pair (tune J Φ n r) (paint m (tune J Φ n v)) := by
  rw [pair_swap hm (hr.lace hi) (hu.lace hi), pair_swap hm (hr.lace hi) (hv.lace hi),
    smul_neg, h.pair_left hi hu hv hr hm hw]

end Shift

namespace Weave
section

variable (hi : ∀ i : I, ∀ᶠ g in mist J, g • i = i)
variable {x y : I → Sea p} (hx : Strings J x) (hy : Strings J y)
variable {s t s' t' : I → ℕ}
variable (hs : ∀ (g : J) i, s (g • i) = s i)
variable (ht : ∀ (g : J) i, t (g • i) = t i)

include hi hx hy hs ht

private lemma decompose (hu : Strings J u)
    (h : ∀ i, u i = x i ^ s i * y i ^ t i) :
    Dye true (tune J Φ n u) (paint (fun i => s i) (tune J Φ n x) +
                               paint (fun i => t i) (tune J Φ n y)) := by
  have hh := ((hx.notes (Φ := Φ) (n := n)).pow hs).mul (hy.notes.pow ht)
  rw [← show u = (fun i => x i ^ s i) * (fun i => y i ^ t i) from funext h] at hh
  unfold tune; convert hu.notes.dye hh hu hi using 1
  funext g i; simp [cords, paint_apply]

lemma tune_det (hs' : ∀ (g : J) i, s' (g • i) = s' i)
    (ht' : ∀ (g : J) i, t' (g • i) = t' i)
    (hu : Strings J u) (hv : Strings J v)
    (h : ∀ i, u i = x i ^ s i * y i ^ t i)
    (h' : ∀ i, v i = x i ^ s' i * y i ^ t' i)
    (det : ∀ i, (s i : ZMod (p.val ^ n)) * t' i - t i * (s' i : ZMod (p.val ^ n)) = 1)

    {m : I → Zinc p n} (hm : Tint J true false m) :
    (2 : ℕ) • pair (tune J Φ n u) (paint m (tune J Φ n v)) =
      (2 : ℕ) • pair (tune J Φ n x) (paint m (tune J Φ n y)) := by
  have a := decompose (Φ := Φ) (n := n) hi hx hy hs ht hu h
  have b := decompose (Φ := Φ) (n := n) hi hx hy hs' ht' hv h'
  rw [pair_congr a (b.paint hm)]
  have flat {s : I → ℕ} (hs : ∀ (g : J) i, s (g • i) = s i) :
      Flat J (fun i => (s i : Zinc p n)) := by
    intro g i; beta_reduce; rw [hs]
    exact map_natCast (MulSemiringAction.toRingHom _ _ g) _
  apply pair_det hm a.right b.right (hx.lace hi) (hy.lace hi)
    (flat hs) (flat ht) (flat hs') (flat ht') (fun _ => rfl) (fun _ => rfl)
  funext i
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
  simpa only [map_sub, map_mul, map_natCast, map_one] using congrArg Zinc.cast (det i)

end

lemma tune_power (hi : ∀ i : I, ∀ᶠ g in mist J, g • i = i)
    [MulAction J I'] {f : I → I'} (hf : ∀ (g : J) i, f (g • i) = g • f i)
    (k : ℕ) (hu : Strings J u) {z : I' → Sea p} (hz : Strings J z)
    (h : ∀ i, u i ^ k = z (f i)) :
    Dye true (k • tune J Φ n u) (reach f (tune J Φ n z)) := by
  have ha := (hu.notes (Φ := Φ) (n := n)).pow (s := fun _ => k) (fun _ _ => rfl)
  rw [show (fun i => u i ^ k) = z ∘ f from funext h] at ha
  have hn : Strings J (z ∘ f) :=
    ⟨fun _ => hz.ne _, fun g i => by simp only [Function.comp_apply, hf, hz.smul]⟩
  have r : Dye true _ (reach f (tune J Φ n z)) := ha.dye (hz.notes.reindex hf) hn hi
  convert r using 1
  funext g i
  simp [tune, cords, nsmul_eq_mul]

end Weave
end
/-!
## Top of the tower: the alternating calculation
-/

variable {Φ : Sea p ≃+* ℂ} {J : Subgroup (Zephyr p)} {D : ℕ} {m : Sea p}
variable {A : Loom J D m} {n j c c' : ℕ}

open Weave

namespace Loom

/-- Equivariant choice of roots; constructed during descent. -/
structure Key (A : Loom J D m) {j : ℕ} (t : A.I j → Sea p) : Prop where
  pow (i) : t i ^ (p.val ^ j) = Sea.S p
  smul (g : J) (i) : g • t i = t (g • i)

lemma Key.strings {t : A.I j → Sea p} (h : A.Key t) : Strings J t :=
  ⟨fun i e => Sea.S_ne_zero (by rw [← h.pow i, e, zero_pow (NeZero.ne _)]), h.smul⟩

def burr (A : Loom J D m) (Φ : Sea p ≃+* ℂ) (n : ℕ) (_ : A.I j) :=
  snip n (thorn Φ)

lemma burr_flat : Flat J (A.burr (j := j) Φ n) := by
  intro g i; unfold burr
  change g.val • snip n (thorn Φ) = _
  rw [smul_snip]
  exact congrArg _ (A.fixed_thorn Φ g)

/-- Weight times the squared period. -/
def braid (A : Loom J D m) (Φ : Sea p ≃+* ℂ) (n : ℕ) (i : A.I j) :=
  snip n (thorn Φ) ^ 2 * snip n (A.weight i)

end Loom

lemma smul_snip' (g : J) (x : Sea p) : g • snip n x = snip n (g • x) :=
  smul_snip g.val x

lemma Loom.braid_flat : Flat J (A.braid (j := j) Φ n) := by
  intro g i
  rw [braid, smul_mul', smul_pow', smul_snip', smul_snip', A.smul_weight,
    A.fixed_thorn Φ, smul_inv_smul]
  rfl

namespace ShuttleRow

variable (P : ShuttleRow Φ A j)

def paintPod (i : A.I j) : Zinc p (plies p D j) :=
  snip _ (thorn Φ) * snip _ (P.d i)

lemma flat : Flat J P.paintPod := by
  intro g i
  rw [paintPod, smul_mul', smul_snip', smul_snip', P.smul_d,
    A.fixed_thorn Φ, smul_inv_smul]
  rfl

lemma corrected :
    Dye true (paint (A.burr Φ (plies p D j)) (tune J Φ _ P.v))
      (paint P.paintPod (tune J Φ _ P.x)) := by
  refine dye_of_stab ((P.adjusted.lace A.near).paint A.burr_flat.tint)
    ((P.clocks.lace A.near).paint P.flat.tint) fun i => ?_
  obtain ⟨b,hb⟩ := P.vertical i
  refine ⟨b, fun g hg => ?_⟩
  have x : g • P.x i = P.x i := by rw [P.clocks.smul, hg]
  have v : g • P.v i = P.v i := by rw [P.adjusted.smul, hg]
  have d : g • P.d i = P.d i := by rw [P.smul_d, hg]
  rw [paint_apply, paint_apply, tune_apply, tune_apply, paintPod, Loom.burr, mul_assoc,
    ← mul_sub]
  exact hb g (A.fixed_thorn Φ g) (A.toric hg) x v d

end ShuttleRow

namespace Shuttle

variable (W : Shuttle Φ A j c c')

lemma strings : Strings J W.z :=
  ⟨fun i => (W.primitive i).ne_zero (Nat.mul_pos (Nat.pos_of_ne_zero A.ne)
    (pow_pos p.2.pos _)).ne', W.smul_z⟩

lemma phase_inj (i : A.I j) {a b : ℕ}
    (h : (W.z i ^ ((D * p.val ^ j) / p.val ^ plies p D j)) ^ a =
      (W.z i ^ ((D * p.val ^ j) / p.val ^ plies p D j)) ^ b) :
    (a : ZMod (p.val ^ plies p D j)) = b := by
  have hp := (W.primitive i).pow (Nat.mul_pos (Nat.pos_of_ne_zero A.ne)
    (pow_pos p.2.pos _)) (Nat.div_mul_cancel (plies_dvd ..)).symm
  apply ZMod.val_injective
  refine hp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rwa [ZMod.val_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ hp.pow_eq_one,
    ← pow_eq_pow_mod _ hp.pow_eq_one]

lemma ink_smul (g : J) (i : A.I j) :
    W.ink (g⁻¹ • i) = W.ink i * chi (plies p D j) g.val := by
  have h := congrArg (fun z => g • z) (W.ink_spec (g⁻¹ • i))
  beta_reduce at h
  have hh (x : Sea p) : g • x = g.val • x := rfl
  rw [smul_pow', smul_pow', W.smul_z, smul_inv_smul, hh, smul_tooth, tooth_mul,
    ← W.ink_spec i, ← pow_mul _ (W.ink i).val] at h
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using W.phase_inj i h

def mask (i : A.I j) : Zinc p (plies p D j) := Zinc.cast (W.ink i)

lemma tint : Tint J true false W.mask := by
  intro g i z
  have fix (a : ZMod (p.val ^ plies p D j)) : g • Zinc.cast a = Zinc.cast a :=
    Zinc.smul_cast g.val _
  rw [mask, turn_false, turn_true, smul_mul', fix, W.ink_smul, map_mul, mul_assoc]; rfl

variable {t : A.I j → Sea p}

lemma split (P : ShuttleRow Φ A j) (ht : A.Key t) :
    ∃ f : A.I j → ℕ,
      (∀ (g : J) i, f (g • i) = f i) ∧
      ∀ i, P.x i = t i ^ P.s i * W.z i ^ f i := by
  have : NeZero D := ⟨A.ne⟩
  have step (i) : (P.x i / t i ^ P.s i) ^ (D * p.val ^ j) = 1 := by
    rw [div_pow, P.slope, pow_right_comm (t i), pow_mul' _ D, ht.pow,
      div_self (pow_ne_zero _ (pow_ne_zero _ Sea.S_ne_zero))]
  choose f hf he using fun i => (W.primitive i).eq_pow_of_pow_eq_one (step i)
  have hx i := (eq_div_iff (pow_ne_zero _ (ht.strings.ne i))).mp (he i)
  refine ⟨f, fun g i => ?_, fun i => by rw [mul_comm, hx]⟩
  apply (W.primitive _).pow_inj (hf _) (hf _)
  apply mul_right_cancel₀ (pow_ne_zero (P.s (g • i)) (ht.strings.ne (g • i)))
  rw [hx, ← P.clocks.smul, ← hx, smul_mul', smul_pow', smul_pow', ht.smul,
    P.slope_smul, W.smul_z]

lemma split_det {f f' : A.I j → ℕ} (ht : A.Key t)
    (h : ∀ i, W.P.x i = t i ^ W.P.s i * W.z i ^ f i)
    (h' : ∀ i, W.Q.x i = t i ^ W.Q.s i * W.z i ^ f' i) (i) :
    (W.P.s i : ZMod (p.val ^ plies p D j)) * f' i -
      f i * (W.Q.s i : ZMod (p.val ^ plies p D j)) = 1 := by
  let M := D * p.val ^ j / p.val ^ plies p D j
  have e : (W.z i ^ M) ^ (W.P.s i * f' i) = (W.z i ^ M) ^ (1 + f i * W.Q.s i) := by
    have h₀ := W.det i
    change (_ / _) ^ M = _ at h₀
    rw [h', h, mul_pow, mul_pow, pow_right_comm (t i), mul_div_mul_left _ _
      (pow_ne_zero _ (pow_ne_zero _ (ht.strings.ne i))), div_pow,
      div_eq_iff (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ (W.strings.ne i))))] at h₀
    rw [pow_add, pow_one, pow_right_comm (W.z i) M (_ * f' i),
      pow_right_comm (W.z i) M (f i * _), pow_mul' _ _ (f' i), pow_mul _ (f i)]
    exact h₀
  rw [sub_eq_iff_eq_add]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using W.phase_inj i e

def glaze : A.I j → Zinc p (plies p D j) :=
  A.burr Φ _ * (W.mask * A.burr Φ _)

lemma glaze_apply (i) :
    W.glaze i = snip _ (thorn Φ) ^ 2 * Zinc.cast (W.ink i) := by
  simp [glaze, Loom.burr, mask]
  ring

lemma glaze_tint : Tint J true false W.glaze :=
  A.burr_flat.tint.mul (W.tint.mul A.burr_flat.tint)

/-- Start with the squared period and ink, before multiplying by 2. -/
def raw : Foam J (plies p D j) :=
  pair (tune J Φ _ W.P.u) (paint W.glaze (tune J Φ _ W.Q.u))

lemma raw_shift :
    (c*c') • W.raw = pair (tune J Φ _ W.P.v) (paint W.glaze (tune J Φ _ W.Q.v)) := by
  rw [raw, mul_comm, mul_smul,
    W.shift₁.pair_left A.near W.P.units W.P.adjusted W.Q.units W.glaze_tint W.glaze_apply,
    W.shift₂.pair_right A.near W.Q.units W.Q.adjusted W.P.adjusted W.glaze_tint W.glaze_apply]

lemma raw_vertical :
    (c*c') • W.raw =
      pair (tune J Φ _ W.P.x) (paint (A.braid Φ _ * W.mask) (tune J Φ _ W.Q.x)) := by
  have id : A.braid Φ _ * W.mask = W.P.paintPod * (W.mask * W.Q.paintPod) := by
    funext i
    simp only [Pi.mul_apply, Loom.braid, W.weight, snip_mul (W.P.bound i) (W.Q.bound i),
      ShuttleRow.paintPod]
    ring
  rw [raw_shift, id, glaze, ← paint_paint, ← paint_paint,
    ← pair_slide _ _ A.burr_flat,
    pair_congr W.P.corrected (W.Q.corrected.paint W.tint),
    pair_slide _ _ W.P.flat, paint_paint, paint_paint, mul_assoc]

/-- Top identity after the alternating determinant calculation. The
factor 2 here (even at two), multiplying the squared period in
`glaze`, will be kept throughout. -/
lemma raw_double (ht : A.Key t) :
    (2 : ℕ) • (c*c') • W.raw =
      (2 : ℕ) • pair (paint (A.braid Φ _) (tune J Φ _ t))
        (paint W.mask (tune J Φ _ W.z)) := by
  rw [W.raw_vertical, pair_slide _ _ A.braid_flat, paint_paint]
  obtain ⟨f,hf,h⟩ := W.split W.P ht
  obtain ⟨f',hf',h'⟩ := W.split W.Q ht
  exact tune_det A.near ht.strings W.strings W.P.slope_smul hf W.Q.slope_smul hf'
    W.P.clocks W.Q.clocks h h' (W.split_det ht h h') (A.braid_flat.tint.mul W.tint)

variable {a b : J → A.I j → ZMod (p.val ^ plies p D j)}

lemma raw_repr (ha : Tunes Φ W.P.u a) (hb : Tunes Φ W.Q.u b) :
    W.raw = castOff (fun g h => snip (plies p D j) (thorn Φ)^2 *
      Zinc.cast (spun W.ink a b g h)) := by
  have ea : Dye true (tune J Φ _ W.P.u) (cords a) :=
    W.P.units.notes.dye ha W.P.units A.near
  have eb : Dye true (tune J Φ _ W.Q.u) (cords b) :=
    W.Q.units.notes.dye hb W.Q.units A.near
  rw [raw, pair_congr ea (eb.paint W.glaze_tint), pair]
  congr 1
  funext g h
  rw [cup, paint, W.glaze_tint.wind_mul]
  change ∑ᶠ i, Zinc.cast (a g i) * (W.glaze i * turn true g (Zinc.cast (b h (g⁻¹ • i)))) = _
  cases nonempty_fintype (A.I j)
  rw [spun, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : g • Zinc.cast (b h (g⁻¹ • i)) = Zinc.cast (b h (g⁻¹ • i)) :=
    Zinc.smul_cast _ _
  rw [turn_true, e, W.glaze_apply, map_mul, map_mul, map_mul,
    show Zinc.cast (chi (plies p D j) g.val) = Zinc.chi _ g.val from rfl]
  ring

end Shuttle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
