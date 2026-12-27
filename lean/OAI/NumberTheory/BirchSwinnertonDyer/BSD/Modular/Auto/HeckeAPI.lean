module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.LocalOp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Neighbors

/-!
# Vector identities and Hecke stability

* Iwahori↔spherical operations preserve expected levels.
* Old subspace and new subspace operations.
* Hecke commutes with integral-at-q translates on spherical vectors.
  Localized and smooth implies stable under all translates.
* See `LocalOp` for far commutations of operators with operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

variable {V : Type*} [AddCommGroup V] [DistribMulAction G V]
  {p q r : Nat.Primes} {K : Level} {x : V}

/-! ## Local identities -/

lemma Central.weyl_weyl (hx : Central x) (q : Nat.Primes) :
    weyl q • weyl q • x = x := by
  rw [← mul_smul, hx _ (weyl_mul_mem_center _)]

lemma Central.weyl_inv (hx : Central x) (q : Nat.Primes) :
    (weyl q)⁻¹ • x = weyl q • x := by
  rw [inv_smul_eq_iff, hx.weyl_weyl]

lemma FixedAt.weyl_eq_diagR (hx : FixedAt q ⊤ x) :
    weyl q • x = diagR q • x := by
  rw [weyl_eq, mul_smul, hx.spherical]

lemma FixedAt.trK_eq (hx : FixedAt q ⊤ x) :
    trK q x = ((q : ℕ)+1) • x := by
  simp [trK_eq_sum, hx.spherical]

lemma FixedAt.trK_weyl_eq (hx : FixedAt q ⊤ x) :
    trK q (weyl q • x) = hecke q x := by
  rw [trK_weyl, hecke_apply, hx.weyl_eq_diagR, add_comm]

lemma up_eq_sub (q : Nat.Primes) (x : V) :
    up q x = trK q (weyl q • x) - weyl q • x := by
  rw [trK_weyl, add_sub_cancel_left]

lemma FixedAt.up_eq (hx : FixedAt q ⊤ x) :
    up q x = hecke q x - weyl q • x := by
  rw [up_eq_sub, hx.trK_weyl_eq]

lemma FixedAt.up_weyl_eq (hx : FixedAt q ⊤ x) (hc : Central x) :
    up q (weyl q • x) = (q : ℕ) • x := by
  rw [up_eq_sub, hc.weyl_weyl, hx.trK_eq, succ_nsmul, add_sub_cancel_right]

lemma FixedAt.iwahori (hx : FixedAt q ⊤ x) : FixedAt q (iw q) x :=
  hx.mono le_top

lemma FixedAt.weyl (hx : FixedAt q (iw q) x) :
    FixedAt q (iw q) (weyl q • x) :=
  hx.translate (by rw [weyl_self]; exact weylLocal_normalizer q)

lemma FixedAt.trK (hx : FixedAt q (iw q) x) :
    FixedAt q ⊤ (trK q x) := by
  intro g _
  rw [trK_eq_sum]
  refine ((iw_reps q).map hereK_injective).fixed_sum ?_
    (show hereK q g ∈ _ from ⟨_, Subgroup.mem_top g, rfl⟩)
  rintro _ ⟨k, hk, rfl⟩
  exact hx k hk

lemma FixedAt.up (hx : FixedAt q (iw q) x) :
    FixedAt q (iw q) (up q x) := by
  rw [up_eq_sub]
  exact hx.weyl.trK.iwahori.sub hx.weyl

lemma FixedAt.hecke (hx : FixedAt q ⊤ x) :
    FixedAt q ⊤ (hecke q x) := by
  rw [← hx.trK_weyl_eq]
  exact hx.iwahori.weyl.trK

/-! ## With levels -/

lemma Fixed.weyl_update (hx : Fixed K x) (h : iw q ≤ K q) :
    Fixed (K.update q (iw q)) (weyl q • x) :=
  (localOp_weyl q).fixed_update hx ((hx.here q).mono h).weyl

lemma Fixed.weyl (hx : Fixed K x) (h : K q = iw q) :
    Fixed K (weyl q • x) :=
  hx.translate (Level.weyl_normalizer h)

lemma Fixed.trK_update (hx : Fixed K x) (h : iw q ≤ K q) :
    Fixed (K.update q ⊤) (trK q x) :=
  (localOp_trK q).fixed_update hx ((hx.here q).mono h).trK

lemma Fixed.trK (hx : Fixed (K.update q (iw q)) x) :
    Fixed K (trK q x) :=
  (hx.trK_update (by simp)).mono (by rw [Level.update_update]; simp [Level.le_update])

lemma Fixed.up (hx : Fixed K x) (h : K q = iw q) : Fixed K (up q x) :=
  (localOp_up q).fixed hx (by rw [h]; exact (hx.fixedAt h).up)

lemma Fixed.hecke (hx : Fixed K x) (h : K q = ⊤) : Fixed K (hecke q x) :=
  (localOp_hecke q).fixed hx (by rw [h]; exact (hx.fixedAt h).hecke)

/-! ## New subspace -/

lemma NewAt.up_eq (hx : NewAt q x) : up q x = -(weyl q • x) := by
  rw [up_eq_sub, hx.trW, zero_sub]

lemma weyl_mul_hereMap :
    HereMap q (act (V := V) (weyl q * weyl q)) := by
  intro g x
  rw [act_apply, act_apply, ← mul_smul, ← mul_smul,
    Subgroup.mem_center_iff.mp (weyl_mul_mem_center q)]

lemma NewAt.weyl (hx : NewAt q x) : NewAt q (weyl q • x) := by
  -- W² central so commutes with trace, no centrality needed
  refine ⟨hx.fixed.weyl, hx.trW, ?_⟩
  rw [← mul_smul, ← act_apply, ← weyl_mul_hereMap.map_trK, hx.tr, map_zero]

lemma NewAt.up (hx : NewAt q x) : NewAt q (up q x) := by
  rw [hx.up_eq]
  exact hx.weyl.neg

/-! ## Old subspace -/

def OldAt (q : Nat.Primes) (x : V) : Prop :=
  ∃ y z, FixedAt q ⊤ y ∧ FixedAt q ⊤ z ∧ y + weyl q • z = x

lemma FixedAt.old (hx : FixedAt q ⊤ x) : OldAt q x :=
  ⟨x, 0, hx,.zero, by simp⟩

namespace OldAt

@[simp] lemma zero : OldAt q (0 : V) :=
  FixedAt.zero.old

lemma fixed (hx : OldAt q x) : FixedAt q (iw q) x := by
  obtain ⟨y, z, hy, hz, rfl⟩ := hx
  exact hy.iwahori.add hz.iwahori.weyl

lemma add (hx : OldAt q x) {x'} (hx' : OldAt q x') : OldAt q (x+x') := by
  obtain ⟨y, z, hy, hz, rfl⟩ := hx
  obtain ⟨y', z', hy', hz', rfl⟩ := hx'
  exact ⟨_, _, hy.add hy', hz.add hz', by rw [smul_add, add_add_add_comm]⟩

lemma neg (hx : OldAt q x) : OldAt q (-x) := by
  obtain ⟨y, z, hy, hz, rfl⟩ := hx
  exact ⟨_, _, hy.neg, hz.neg, by rw [smul_neg, neg_add]⟩

lemma sub (hx : OldAt q x) {x'} (hx' : OldAt q x') : OldAt q (x-x') := by
  rw [sub_eq_add_neg]
  exact hx.add hx'.neg

lemma smul {R : Type*} [DistribSMul R V] [SMulCommClass G R V]
    (hx : OldAt q x) (a : R) : OldAt q (a • x) := by
  obtain ⟨y, z, hy, hz, rfl⟩ := hx
  exact ⟨_, _, hy.smul a, hz.smul a, by rw [smul_add, smul_comm _ a]⟩

end OldAt

lemma HereMap.oldAt {W F : Type*} [AddCommGroup W] [DistribMulAction G W]
    [FunLike F V W] [AddMonoidHomClass F V W] {f : F}
    (hf : HereMap q f) (hx : OldAt q x) : OldAt q (f x) := by
  obtain ⟨y, z, hy, hz, rfl⟩ := hx
  exact ⟨_, _, hf.fixedAt hy, hf.fixedAt hz, by rw [map_add, hf.weyl_smul]⟩

lemma OldAt.away (hx : OldAt q x) {g : G} (h : g q = 1) :
    OldAt q (g • x) :=
  (act_hereMap h).oldAt hx

lemma LocalOp.oldAt_ne {u : AddMonoid.End V} (hu : LocalOp q u)
    (h : r ≠ q) (hx : OldAt r x) : OldAt r (u x) :=
  (hu.hereMap h).oldAt hx

lemma OldAt.weyl (hx : OldAt q x) : OldAt q (weyl q • x) := by
  obtain ⟨y, z, hy, hz, rfl⟩ := hx
  exact ⟨_, _, weyl_mul_hereMap.fixedAt hz, hy, by rw [smul_add, act_apply, mul_smul, add_comm]⟩

lemma OldAt.up (hx : OldAt q x) : OldAt q (up q x) := by
  rw [up_eq_sub]
  exact hx.fixed.weyl.trK.old.sub hx.weyl

section
variable (R : Type*) [Semiring R] [Module R V] [SMulCommClass G R V]

variable (V) in
def oldSpace (q : Nat.Primes) : Submodule R V where
  carrier := {x | OldAt q x}
  zero_mem' := .zero
  add_mem' hx hy := OldAt.add hx hy
  smul_mem' _ _ hx := OldAt.smul hx _

@[simp] lemma mem_oldSpace : x ∈ oldSpace V R q ↔ OldAt q x := Iff.rfl

end

lemma OldAt.sum {ι : Type*} {s : Finset ι} {f : ι → V}
    (h : ∀ i ∈ s, OldAt q (f i)) : OldAt q (∑ i ∈ s, f i) :=
  (oldSpace V ℤ q).sum_mem h

/-! ## Stability and equivariance at good places -/

lemma FixedAt.hecke_translate (hx : FixedAt q ⊤ x) {g : G}
    (hg : g q ∈ (includeK q).range) :
    Auto.hecke q (g • x) = g • Auto.hecke q x :=
  (localOp_hecke q).translate_eq hx hx.hecke (by simpa using hg)

lemma FixedAt.diff (hx : FixedAt q ⊤ x) (t : Packet p) :
    FixedAt q ⊤ (t.diff q x) :=
  hx.hecke.sub (hx.smul (t q))

lemma FixedAt.diff_pow (hx : FixedAt q ⊤ x) (t : Packet p) (n : ℕ) :
    FixedAt q ⊤ ((t.diff q ^ n) x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', end_mul_apply]
    exact ih.diff t

lemma Fixed.diff (hx : Fixed K x) (t : Packet p) (h : K q = ⊤) :
    Fixed K (t.diff q x) :=
  (hx.hecke h).sub (hx.smul (t q))

lemma Fixed.diff_pow (hx : Fixed K x) (t : Packet p) (h : K q = ⊤) (n : ℕ) :
    Fixed K ((t.diff q ^ n) x) :=
  ((t.localOp_diff q).pow n).fixed hx (by rw [h]; exact (hx.fixedAt h).diff_pow t n)

lemma FixedAt.diff_pow_translate (hx : FixedAt q ⊤ x) (t : Packet p)
    (n : ℕ) {g : G} (hg : g q ∈ (includeK q).range) :
    (t.diff q ^ n) (g • x) = g • (t.diff q ^ n) x :=
  ((t.localOp_diff q).pow n).translate_eq hx (hx.diff_pow t n) (by simpa using hg)

lemma Localized.translate' {t : Packet p}
    (hx : Localized t x) (hs : Smooth x) (g : G) :
    Localized t (g • x) := by
  filter_upwards [hx, hs.eventually, g.integral] with q hxq hq hg
  obtain ⟨n, hn⟩ := hxq
  exact ⟨n, by rw [hq.diff_pow_translate t n hg, hn, smul_zero]⟩

/-! ## Positive-depth level lowering by U -/

/-- Iwahori preserves finite neighbors (those indexed by finite cusps). -/
lemma neighborLocal_finite_perm {k : GL2 ℤ_[q]} (hk : k ∈ (iw q).sub) :
    ∃ e : Equiv.Perm (ZMod q), ∀ i,
      (neighborLocal q (some (e i)))⁻¹ *
        (includeK q k * neighborLocal q (some i)) ∈ (includeK q).range := by
  obtain ⟨e, he⟩ := neighborLocal_perm (show includeK q k ∈ _ from ⟨_, rfl⟩)
  have hn : e none = none := by
    refine neighborLocal_inj <| coset_trans (he none) (coset_symm ?_)
    rw [neighborLocal_act]; simpa using hk
  refine perm_coset_of_cover (f := fun i => includeK q k * neighborLocal q (some i))
    (g := fun j => neighborLocal q (some j)) ?_ (fun i => ?_)
  · intro i j h
    have ee : some i = some j := neighborLocal_inj (by simpa using h)
    exact Option.some.inj ee
  · cases h : e (some i) with
    | none => have := e.injective (h.trans hn.symm); cases this
    | some j => exact ⟨j, by rw [← h]; exact he _⟩

/-- Relevant entries of the cocycle for finite neighbors. -/
lemma neighborLocal_finite_entries {k k' : GL2 ℤ_[q]} {i j : ZMod q}
    (h : (neighborLocal q (some j))⁻¹ *
      (includeK q k * neighborLocal q (some i)) = includeK q k') :
    k' 1 0 = k 1 0 * (q : ℕ) ∧
    k' 0 0 = k 0 0 - (j.val : ℤ_[q]) * k 1 0 ∧
    k' 1 1 = k 1 1 + k 1 0 * (i.val : ℤ_[q]) := by
  have e (a b : Fin 2) : (k' a b : ℚ_[q]) = _ :=
    congrArg (fun g : GL2 ℚ_[q] => g a b) h.symm
  simp only [neighborLocal_some, mul_inv_rev, GL2.inv_upper, GL2.inv_diag] at e
  refine ⟨PadicInt.ext ?_, PadicInt.ext ?_, PadicInt.ext ?_⟩ <;>
    rw [e] <;> simp [GL2.mul_apply, -ZMod.natCast_val]
  · have hq : ((q : ℕ) : ℚ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
    have aux (x : ℚ_[q]) : ((q : ℕ) : ℚ_[q])⁻¹ * (x * (q : ℕ)) = x := by
      rw [mul_comm x, inv_mul_cancel_left₀ hq]
    rw [aux, mul_assoc, ← mul_assoc (j.val : ℚ_[q]), aux, sub_eq_add_neg]
  · rw [add_comm]

lemma neighborLocal_borel_perm {n : ℕ} (hn : 1 ≤ n)
    {g : GL2 ℚ_[q]} (hg : g ∈ (LocalLevel.borel q n).image) :
    ∃ e : Equiv.Perm (ZMod q), ∀ i,
      (neighborLocal q (some (e i)))⁻¹ * (g * neighborLocal q (some i)) ∈
        (LocalLevel.borel q (n+1)).image := by
  obtain ⟨k, hk, rfl⟩ := hg
  have hki : k ∈ (iw q).sub :=
    (LocalLevel.le_def.mp (LocalLevel.borel_anti hn)) hk
  obtain ⟨e, he⟩ := neighborLocal_finite_perm hki
  refine ⟨e, fun i => ?_⟩
  obtain ⟨k', hk'⟩ := he i
  refine ⟨k', ?_, hk'⟩
  simp only [SetLike.mem_coe] at hk ⊢
  rw [LocalLevel.mem_borel, mod_pow_eq_zero] at hk ⊢
  rw [(neighborLocal_finite_entries hk'.symm).1, pow_succ]
  exact mul_dvd_mul_right hk _

lemma Level.neighbor_borel_perm (K : Level) {n : ℕ} (hn : 1 ≤ n)
    {g : G} (hg : g ∈ (K.update q (LocalLevel.borel q n)).sub) :
    ∃ e : Equiv.Perm (ZMod q), ∀ i,
      (neighbor q (some (e i)))⁻¹ * (g * neighbor q (some i)) ∈
        (K.update q (LocalLevel.borel q (n+1))).sub := by
  rw [mem_update] at hg
  obtain ⟨e, he⟩ := neighborLocal_borel_perm hn hg.1
  exact ⟨e, fun i => mem_update.mpr ⟨by simpa using he i,
    fun r hr => by simpa [hr] using hg.2 r hr⟩⟩

lemma up_eq_sum (q : Nat.Primes) (x : V) :
    up q x = ∑ i, neighbor q (some i) • x := by
  simp only [up_apply, neighbor_some]

lemma FixedAt.up_borel {n : ℕ} (hx : FixedAt q (LocalLevel.borel q (n+1)) x)
    (hn : 1 ≤ n) :
    FixedAt q (LocalLevel.borel q n) (Auto.up q x) := by
  intro k hk
  obtain ⟨e, he⟩ := neighborLocal_borel_perm hn
    ((LocalLevel.include_mem_image _ _).mpr hk)
  rw [up_eq_sum, Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [neighbor, neighbor, hereK, MonoidHom.comp_apply, ← mul_smul, ← map_mul]
  exact (hx.smul_eq (he i)).symm

lemma Fixed.up_borel {n : ℕ}
    (hx : Fixed (K.update q (LocalLevel.borel q (n+1))) x)
    (hn : 1 ≤ n) :
    Fixed (K.update q (LocalLevel.borel q n)) (Auto.up q x) := by
  intro g hg
  rw [up_eq_sum]
  exact smul_sum_of_perm hx (K.neighbor_borel_perm hn hg)

/-- Changing the upper translation representative costs a right
upper-integral unipotent. -/
lemma neighborLocal_upper (a : ℤ_[q]) :
    ∃ b : ℤ_[q], neighborLocal q (some (PadicInt.toZMod a)) *
      GL2.upper (b : ℚ_[q]) =
        GL2.upper (a : ℚ_[q]) * GL2.diag (uniformizer q) 1 := by
  let i := PadicInt.toZMod a
  obtain ⟨b, hb⟩ := (mod_eq_zero (a - (i.val : ℤ_[q]))).mp (by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val]; exact sub_self _)
  rw [sub_eq_iff_eq_add, add_comm] at hb
  refine ⟨b, ?_⟩
  change neighborLocal q (some i) * _ = _
  rw [neighborLocal_some, mul_assoc, GL2.diag_upper, ← mul_assoc, ← GL2.upper_add]
  congr 2
  simpa [-ZMod.natCast_val] using congrArg (fun x : ℤ_[q] => (x : ℚ_[q])) hb.symm

lemma neighbor_upper (a : ℤ_[q]) :
    ∃ b : ℤ_[q], neighbor q (some (PadicInt.toZMod a)) * hereK q (GL2.upper b) =
      hereK q (GL2.upper a) * diagL q := by
  obtain ⟨b, hb⟩ := neighborLocal_upper a
  exact ⟨b, by simp only [neighbor, hereK, diagL, MonoidHom.comp_apply, includeK_upper,
    ← map_mul, hb]⟩

lemma neighbor_upper_smul (hx : ∀ a, hereK q (GL2.upper a) • x = x) (a : ℤ_[q]) :
    neighbor q (some (PadicInt.toZMod a)) • x =
      hereK q (GL2.upper a) • diagL q • x := by
  obtain ⟨b, hb⟩ := neighbor_upper a
  rw [← mul_smul, ← hb, mul_smul, hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
