module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors

/-!
# Local operators

Two useful tools for managing Hecke formulas.

* `HereMap q f`: f (usually additive) commutes with q-local translates.
  Thus commutes with `up`, `hecke`, `trK`, etc. if additive.
* `LocalOp q u`: u is generated over ℤ by q-local translates. E.g.
  `up`, `hecke`, `trK`. Easy commutation and stability API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

section
variable {A : Type*} [AddCommGroup A]

lemma end_add_apply (u v : AddMonoid.End A) (x : A) : (u+v) x = u x + v x := rfl
lemma end_neg_apply (u : AddMonoid.End A) (x : A) : (-u) x = -u x := rfl
lemma end_sub_apply (u v : AddMonoid.End A) (x : A) : (u-v) x = u x - v x := rfl
lemma end_zsmul_apply (a : ℤ) (u : AddMonoid.End A) (x : A) : (a • u) x = a • u x := rfl

lemma end_sum_apply {ι : Type*} (s : Finset ι) (f : ι → AddMonoid.End A) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (show AddMonoid.End A →+ A from ⟨⟨fun u => u x, rfl⟩, fun _ _ => rfl⟩) f s

end

attribute [local simp] end_add_apply end_neg_apply end_sub_apply end_zsmul_apply end_sum_apply

variable {V W : Type*} [AddCommGroup V] [DistribMulAction G V]
  [AddCommGroup W] [DistribMulAction G W]
variable {q r p : Nat.Primes}

/-- Translation operator. -/
def act : G →* AddMonoid.End V :=
  DistribMulAction.toAddMonoidEnd G V

@[simp] lemma act_apply (g : G) (x : V) : act g x = g • x := rfl

def HereMap (q : Nat.Primes) (f : V → W) : Prop :=
  ∀ g x, f (here q g • x) = here q g • f x

namespace HereMap

lemma fixedAt {f : V → W} (hf : HereMap q f) {D} {x} (hx : FixedAt q D x) :
    FixedAt q D (f x) := by
  intro g hg
  exact (hf _ x).symm.trans (congrArg f (hx g hg))

lemma of_translate {f : V → W} (hf : ∀ g : G, ∀ x, f (g • x) = g • f x) (q) :
    HereMap q f :=
  fun _ => hf _

lemma hereK_smul {f : V → W} (hf : HereMap q f) (k x) :
    f (hereK q k • x) = hereK q k • f x := hf _ _

lemma weyl_smul {f : V → W} (hf : HereMap q f) (x) :
    f (weyl q • x) = weyl q • f x := by
  rw [weyl, mul_smul, hf.hereK_smul, diagL, hf, mul_smul]

variable {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W] {f : F}

lemma map_up (hf : HereMap q f) (x) :
    f (up q x) = up q (f x) := by
  simp [up_apply, mul_smul, unip, diagL, hf.hereK_smul, hf _ _]

lemma map_hecke (hf : HereMap q f) (x) :
    f (hecke q x) = hecke q (f x) := by
  rw [hecke_apply, hecke_apply, map_add, hf.map_up, diagR, hf]

lemma map_trK (hf : HereMap q f) (x) :
    f (trK q x) = trK q (f x) := by
  simp [trK_apply, mul_smul, unip, hf.hereK_smul]

lemma newAt (hf : HereMap q f) {x} (hx : NewAt q x) : NewAt q (f x) where
  fixed := hf.fixedAt hx.fixed
  tr := by rw [← hf.map_trK, hx.tr, map_zero]
  trW := by rw [← hf.weyl_smul, ← hf.map_trK, hx.trW, map_zero]

lemma map_diff (hf : HereMap q f) (t : Packet p) (x) :
    f (t.diff q x) = t.diff q (f x) := by
  rw [Packet.diff_apply, map_sub, map_zsmul, hf.map_hecke, Packet.diff_apply]

lemma map_diff_pow (hf : HereMap q f) (t : Packet p) (n : ℕ) (x) :
    f ((t.diff q ^ n) x) = (t.diff q ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', end_mul_apply, hf.map_diff, ih, pow_succ', end_mul_apply]

end HereMap

open Filter

lemma Localized.map {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    {f : F} {t : Packet p} {x : V}
    (hx : Localized t x) (hf : ∀ᶠ q in cofinite, HereMap q f) :
    Localized t (f x) := by
  filter_upwards [hx, hf] with q hxq hfq
  obtain ⟨n, hn⟩ := hxq
  exact ⟨n, by rw [← hfq.map_diff_pow, hn, map_zero]⟩

lemma act_hereMap {g : G} (h : g q = 1) : HereMap q (act (V := V) g) := by
  intro k x
  rw [act_apply, act_apply, ← mul_smul, ← mul_smul,
    (here_commute (g := k) (h := g) (by simp [h])).eq]

/-- Operator generated additively by local translates. -/
inductive LocalOp (q : Nat.Primes) : AddMonoid.End V → Prop
| translate (g : GL2 ℚ_[q]) : LocalOp q (act (here q g))
| zero : LocalOp q 0
| add {u v} (hu : LocalOp q u) (hv : LocalOp q v) : LocalOp q (u+v)
| neg {u} (hu : LocalOp q u) : LocalOp q (-u)

namespace LocalOp

variable {u v : AddMonoid.End V} {x : V}

lemma sub (hu : LocalOp q u) (hv : LocalOp q v) : LocalOp q (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

lemma one : LocalOp q (1 : AddMonoid.End V) := by
  simpa using translate (V := V) (q := q) 1

lemma translateK (k : GL2 ℤ_[q]) : LocalOp q (act (V := V) (hereK q k)) :=
  translate _

lemma mul (hu : LocalOp q u) (hv : LocalOp q v) : LocalOp q (u*v) := by
  induction hu with
  | zero => rw [zero_mul]; exact zero
  | add _ _ ih₁ ih₂ => rw [add_mul]; exact ih₁.add ih₂
  | neg _ ih => rw [neg_mul]; exact ih.neg
  | translate g =>
    induction hv with
    | translate k =>
      rw [← map_mul, ← map_mul]
      exact translate _
    | zero => rw [mul_zero]; exact zero
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact ih₁.add ih₂
    | neg _ ih => rw [mul_neg]; exact ih.neg

variable (V) in
def ring (q : Nat.Primes) : Subring (AddMonoid.End V) where
  carrier := {u | LocalOp q u}
  zero_mem' := .zero
  add_mem' := add
  neg_mem' := neg
  one_mem' := one
  mul_mem' := mul

lemma pow (hu : LocalOp q u) (n : ℕ) : LocalOp q (u^n) :=
  (ring V q).pow_mem hu _

lemma zsmul (hu : LocalOp q u) (a : ℤ) : LocalOp q (a • u) :=
  (ring V q).zsmul_mem hu _

lemma sum {ι : Type*} {s : Finset ι} {f : ι → AddMonoid.End V}
    (h : ∀ i ∈ s, LocalOp q (f i)) :
    LocalOp q (∑ i ∈ s, f i) :=
  (ring V q).sum_mem h

lemma induction_apply (hu : LocalOp q u) {P : V → Prop}
    (zero : P 0) (add : ∀ {x y}, P x → P y → P (x+y)) (neg : ∀ {x}, P x → P (-x))
    (hx : ∀ g, P (here q g • x)) : P (u x) := by
  induction hu with
  | zero => exact zero
  | add _ _ ih₁ ih₂ => exact add ih₁ ih₂
  | neg _ ih => exact neg ih
  | translate g => exact hx g

lemma mem (hu : LocalOp q u) {S : AddSubgroup V}
    (hx : ∀ g, here q g • x ∈ S) : u x ∈ S :=
  hu.induction_apply S.zero_mem S.add_mem S.neg_mem hx

lemma commute_apply (hu : LocalOp q u) {F : Type*} [FunLike F V V]
    [AddMonoidHomClass F V V] {f : F} (hf : HereMap q f) (x : V) :
    u (f x) = f (u x) := by
  induction hu with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | translate g => exact (hf g x).symm

lemma commute (hu : LocalOp q u) (hv : HereMap q v) :
    Commute u v :=
  AddMonoidHom.ext (hu.commute_apply hv)

lemma away (hu : LocalOp q u) {g : G} (h : g q = 1) (x : V) :
    u (g • x) = g • u x :=
  hu.commute_apply (act_hereMap h) x

lemma smul {R : Type*} [DistribSMul R V] [SMulCommClass G R V]
    (hu : LocalOp q u) (a : R) (x : V) :
    u (a • x) = a • u x := by
  let f : V →+ V := ⟨⟨(a • ·), smul_zero _⟩, smul_add _⟩
  exact hu.commute_apply (f := f) (fun _ _ => (smul_comm _ a _).symm) x

lemma hereMap (hu : LocalOp q u) (h : r ≠ q) : HereMap r u :=
  fun _ => hu.away (here_ne _ h.symm)

lemma commute_ne (hu : LocalOp q u) (hv : LocalOp r v) (h : q ≠ r) :
    Commute u v :=
  hu.commute (hv.hereMap h)

lemma smooth (hu : LocalOp q u) (hx : Smooth x) :
    Smooth (u x) :=
  hu.induction_apply .zero (fun h h' => h.add h') (fun h => h.neg)
    (fun _ => hx.translate' _)

lemma central (hu : LocalOp q u) (hx : Central x) :
    Central (u x) :=
  hu.induction_apply .zero (fun h h' => h.add h') (fun h => h.neg)
    (fun _ => hx.translate _)

lemma localized (hu : LocalOp q u) {t : Packet p} (hx : Localized t x) :
    Localized t (u x) :=
  hx.map <| (eventually_cofinite_ne q).mono fun _ h => hu.hereMap h

lemma fixedAt_ne (hu : LocalOp q u) (h : r ≠ q) {D} (hx : FixedAt r D x) :
    FixedAt r D (u x) :=
  (hu.hereMap h).fixedAt hx

lemma newAt_ne (hu : LocalOp q u) (h : r ≠ q) (hx : NewAt r x) :
    NewAt r (u x) :=
  (hu.hereMap h).newAt hx

lemma fixed_update (hu : LocalOp q u) {K : Level} (hx : Fixed K x)
    {D} (hq : FixedAt q D (u x)) : Fixed (K.update q D) (u x) := by
  rw [(hu.smooth hx.smooth).fixed_iff]
  intro r
  by_cases h : r = q
  · subst r; simpa using hq
  · simpa [h] using hu.fixedAt_ne h (hx.here r)

lemma fixed (hu : LocalOp q u) {K : Level} (hx : Fixed K x)
    (hq : FixedAt q (K q) (u x)) : Fixed K (u x) := by
  simpa using hu.fixed_update hx hq

lemma translate_eq (hu : LocalOp q u) {D} (hx : FixedAt q D x)
    (hy : FixedAt q D (u x)) {g : G} (hg : g q ∈ D.image) :
    u (g • x) = g • u x := by
  rw [hx.smul_away hg, hy.smul_away hg, hu.away (G.away_self g q)]

end LocalOp

/-! ## Examples -/

variable (q)

lemma localOp_weyl : LocalOp q (act (V := V) (weyl q)) := by
  rw [weyl, map_mul, diagL]
  exact (LocalOp.translateK _).mul (.translate _)

lemma localOp_up : LocalOp q (up (V := V) q) := by
  have e : up (V := V) q = ∑ i, act (unip q i * diagL q) := by
    ext; simp [mul_smul, up_apply]
  rw [e]
  refine LocalOp.sum fun i _ => ?_
  rw [map_mul, unip, diagL]
  exact (LocalOp.translateK _).mul (.translate _)

lemma localOp_hecke : LocalOp q (hecke (V := V) q) :=
  (localOp_up q).add (LocalOp.translate _)

lemma localOp_trK : LocalOp q (trK (V := V) q) := by
  have e : trK (V := V) q = 1 + ∑ i, act (unip q i * hereK q GL2.swap) := by
    ext; simp [mul_smul, trK_apply]
  rw [e]
  refine LocalOp.one.add <| LocalOp.sum fun i _ => ?_
  rw [map_mul, unip]
  exact (LocalOp.translateK _).mul (.translateK _)

lemma Packet.localOp_diff (t : Packet p) : LocalOp q (t.diff (V := V) q) :=
  (localOp_hecke q).sub (LocalOp.one.zsmul _)

lemma hecke_commute (r : Nat.Primes) :
    Commute (hecke (V := V) q) (hecke r) := by
  by_cases h : q = r
  · subst r; exact Commute.refl _
  exact (localOp_hecke q).commute_ne (localOp_hecke r) h

lemma Packet.diff_commute (t : Packet p) (r : Nat.Primes) :
    Commute (t.diff (V := V) q) (t.diff r) := by
  by_cases h : q = r
  · subst r; exact Commute.refl _
  exact (t.localOp_diff q).commute_ne (t.localOp_diff r) h

variable {q}

lemma NewAt.away {x : V} (hx : NewAt q x) {g : G} (h : g q = 1) :
    NewAt q (g • x) :=
  (act_hereMap h).newAt hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
