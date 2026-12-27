module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Freely

/-!
# Crystal descent
-/

@[expose] public noncomputable section

/-!
## A slice functional
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes}

lemma Tube.jac (X : Tube p) : (p : X.R) ∈ (⊥ : Ideal X.R).jacobson :=
  IsAdicComplete.le_jacobson_bot X.I (left_mem _ _)

private lemma local_slice (X : Tube p) [Nontrivial X.R] (N : Submodule ℤ X.R)
    [Module.Finite ℤ N] (one : (1 : X.R) ∈ N) :
    ∃ α : N →+ ℤ_[p], α ⟨1, one⟩ = 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ N
  let v : N := ⟨1, one⟩
  suffices ∃ i, IsUnit ((b.repr v i : ℤ) : ℤ_[p]) by
    obtain ⟨i, hi⟩ := this
    obtain ⟨a, ha⟩ := hi.dvd (a := (1 : ℤ_[p]))
    refine ⟨⟨⟨fun x => (b.repr x i : ℤ_[p]) * a, by simp⟩, fun x y => by
      simp [add_mul]⟩, ha.symm⟩
  by_contra! h
  have step (i) : (p : X.R) ∣ (b.repr v i : X.R) := by
    simpa using map_dvd (padicHom p X.R)
      ((PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp (h i)))
  have div : (p : X.R) ∣ v.val := by
    rw [← b.sum_repr v, Submodule.coe_sum]
    apply Finset.dvd_sum
    intro i _
    rw [Submodule.coe_smul_of_tower, zsmul_eq_mul]
    exact dvd_mul_of_dvd_left (step i) _
  have jm := Ideal.mem_jacobson_bot.mp (Ideal.mem_of_dvd _ div X.jac) (-1)
  change IsUnit ((1 : X.R) * -1 + 1) at jm
  simp at jm

lemma retraction (X : Tube p) [Nontrivial X.R] : ∃ α : X.R →+ ℤ_[p], α 1 = 1 := by
  let S := {f : X.R → ℤ_[p] | f 1 = 1 ∧ f 0 = 0}
  let T (i : X.R × X.R) := {f : X.R → ℤ_[p] | f (i.1+i.2) = f i.1 + f i.2}
  suffices (S ∩ ⋂ i, T i).Nonempty by
    obtain ⟨f, ⟨o, z⟩, a⟩ := this
    exact ⟨⟨⟨f, z⟩, fun x y => Set.mem_iInter.mp a (x, y)⟩, o⟩
  have sc : IsCompact S := ((isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_eq (continuous_apply _) continuous_const)).isCompact
  apply sc.inter_iInter_nonempty T (fun _ => isClosed_eq (continuous_apply _)
    (by fun_prop))
  intro F
  let I : Set (X.R × X.R) := F
  let N := Submodule.span ℤ (insert (1 : X.R) (Prod.fst '' I ∪ Prod.snd '' I))
  have hi : I.Finite := F.finite_toSet
  have : Module.Finite ℤ N := Module.Finite.span_of_finite _
    (((hi.image _).union (hi.image _)).insert _)
  obtain ⟨α, ha⟩ := local_slice X N (Submodule.subset_span (Set.mem_insert ..))
  let f := Function.extend Subtype.val α (fun _ => 0)
  have h (a : N) : f a.val = α a := Subtype.val_injective.extend_apply ..
  refine ⟨f, ⟨?_, (h 0).trans (map_zero _)⟩, ?_⟩
  · exact (h _).trans ha
  refine Set.mem_iInter₂.mpr (fun i hi => ?_)
  let x : N := ⟨i.1, Submodule.subset_span (.inr (.inl ⟨i, hi, rfl⟩))⟩
  let y : N := ⟨i.2, Submodule.subset_span (.inr (.inr ⟨i, hi, rfl⟩))⟩
  change f (x+y).val = f x.val + f y.val
  rw [h, h, h, map_add]

end BSD.P4.Disk.Zigzag

end

/-!
## Tensor slicing over cold tubes
-/

section

open BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {X Y V : Tube p}

structure Pairing (X Y : Tube p) (α : Y.R →+ ℤ_[p]) where
  Z : Tube p
  u : Hom X Z
  v : Hom Y Z
  s : Z.R →+ X.R
  pure : ∀ x y, s (u.r x * v.r y) = x * padicHom p X.R (α y)
  generate (n : ℕ) (P : Z.R → Prop) (add : ∀ a b, P a → P b → P (a+b))
    (pow : ∀ x, P ((p : Z.R)^n * x)) (basic : ∀ x y, P (u.r x * v.r y)) : ∀ z, P z
  lift {V : Tube p} (f : Hom X V) (g : Hom Y V) :
    ∃ r : Hom Z V, r.comp u = f ∧ r.comp v = g

variable {R S : Type} [CommRing R] [CommRing S]

lemma add_p_pow (f : R →+ S) (p : Nat.Primes) (n : ℕ) (x) : f ((p : R)^n * x) = p^n * f x := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]

lemma respects_p (f : R →+ S) (p : Nat.Primes) : Respects (P p R) (P p S) f := by
  intro n x y eq
  obtain ⟨b, hb⟩ := smod_one_pow.mp eq
  rw [P, smod_one_pow, ← map_sub, hb, add_p_pow]
  exact dvd_mul_right ..

lemma pmap (p : Nat.Primes) (k : R →+* S) : (P p R).map k = P p S := by
  simp [P, Ideal.map_span]

lemma pairing (hx : X.Cold) (hy : Y.Cold) (α : Y.R →+ ℤ_[p]) :
    Nonempty (Pairing X Y α) := by
  obtain ⟨R, _, f, hf⟩ := finish (P p (join X.R Y.R)) (Submodule.fg_span_singleton _)
  rw [pmap] at hf
  have := hf.complete
  have reg : IsRegular (p : R) := by
    rw [← map_natCast f]
    exact Finish.regular (by rw [map_natCast]; exact hf) (join_reg X Y)
  let Z := coldTube reg
  have hz : Z.Cold := Associated.refl _
  let L := TensorProduct.lift ((LinearMap.mul ℤ X.R).compl₂
    (((padicHom p X.R).toAddMonoidHom.comp α).toIntLinearMap))
  obtain ⟨s, _, e⟩ := hf.add_extend (respects_p L.toAddMonoidHom p)
  refine ⟨⟨Z, coldHom hx hz (f.comp inl), coldHom hy hz (f.comp inr), s, ?_, ?_, ?_⟩⟩
  · intro x y
    change s (f _ * f _) = _
    rw [← map_mul, e, mul_lr]
    change L (TensorProduct.tmul ℤ x y) = _
    rw [TensorProduct.lift.tmul]
    rfl
  · intro n P add pow basic z
    obtain ⟨t, ht⟩ := hf.dense n z
    obtain ⟨b, hb⟩ := smod_one_pow.mp ht.symm
    rw [sub_eq_iff_eq_add.mp hb]
    refine add _ _ (pow _) ?_
    clear hb ht
    induction t using _root_.TensorProduct.inductionOn with
    | add _ _ a b =>
      rw [map_add]
      exact add _ _ a b
    | tmul x y =>
      rw [← mul_lr, map_mul]
      exact basic _ _
  · intro V i j
    obtain ⟨k, ki, kj⟩ := join_lift i.r j.r
    obtain ⟨g, eg⟩ := hf.ring_extend (pmap p k).le
    rw [← eg] at ki kj
    exact ⟨coldHom hz (i.cold hx) g, Hom.ext ki, Hom.ext kj⟩

namespace Pairing

variable {α : Y.R →+ ℤ_[p]} (H : Pairing X Y α)

lemma add_ext (f g : H.Z.R →+ V.R)
    (he : ∀ x y, f (H.u.r x * H.v.r y) = g (H.u.r x * H.v.r y)) (z) :
    f z = g z := by
  refine adic_eq (p : V.R) fun n => H.generate n (fun x => (p : V.R)^n ∣ f x - g x)
    (fun x y hx hy => by rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hx hy)
    (fun x => by rw [add_p_pow, add_p_pow, ← mul_sub]; exact dvd_mul_right ..)
    (fun x y => by rw [he, sub_self]; exact dvd_zero _) z

lemma mul (a : X.R) (z) : H.s (H.u.r a * z) = a * H.s z :=
  H.add_ext (V := X) (H.s.comp (AddMonoidHom.mulLeft (H.u.r a)))
    ((AddMonoidHom.mulLeft a).comp H.s)
    (fun x y => by
      change H.s (H.u.r a * _) = a * H.s _
      rw [← mul_assoc, ← map_mul, H.pure, H.pure, mul_assoc]) z

lemma retract (hα : α 1 = 1) (a : X.R) : H.s (H.u.r a) = a := by
  simpa [hα] using H.pure a 1

lemma unit (hα : α 1 = 1) {a} (h : IsUnit (H.u.r a)) : IsUnit a := by
  obtain ⟨b, e⟩ := isUnit_iff_exists_inv.mp h
  exact isUnit_iff_exists_inv.mpr ⟨H.s b, by rw [← H.mul, e, ← map_one H.u.r, H.retract hα]⟩

lemma map_lift (K : Pairing V Y α) (f : Hom X V) :
    ∃ g : Hom H.Z K.Z, g.comp H.u = K.u.comp f ∧ g.comp H.v = K.v ∧
      ∀ z, f.r (H.s z) = K.s (g.r z) := by
  obtain ⟨g, e, e'⟩ := H.lift (K.u.comp f) K.v
  refine ⟨g, e, e', H.add_ext (f.r.toAddMonoidHom.comp H.s)
    (K.s.comp g.r.toAddMonoidHom) ?_⟩
  intro x y
  change f.r (H.s _) = K.s (g.r _)
  rw [H.pure, map_mul, map_mul]
  have l : g.r (H.u.r x) = K.u.r (f.r x) := DFunLike.congr_fun (congrArg Hom.r e) x
  have r : g.r (H.v.r y) = K.v.r y := DFunLike.congr_fun (congrArg Hom.r e') y
  rw [l, r, K.pure]
  exact congrArg _ (DFunLike.congr_fun (padicHom_ext (f.r.comp (padicHom p X.R))
    (padicHom p V.R)) _)

end Pairing

end BSD.P4.Disk.Zigzag

end

/-!
## Slicing columns
-/

section

open Matrix

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {X Y : Tube p} {ι : Type}

abbrev Selector (ι : Type) (Y : Tube p) := ι → ι × Y.R

namespace Pairing

variable {α : Y.R →+ ℤ_[p]} (H : Pairing X Y α)

def col (T : Matrix ι ι H.Z.R) (k : ι) : H.Z.R →+ (ι → X.R) where
  toFun z i := H.s (T i k * z)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

def pick (T : Matrix ι ι H.Z.R) (f : Selector ι Y) : Matrix ι ι X.R :=
  .of fun i j => H.col T (f j).1 (H.v.r (f j).2) i

lemma col_mul (T : Matrix ι ι H.Z.R) (k : ι) (a : X.R) (z) :
    H.col T k (H.u.r a * z) = a • H.col T k z := by
  ext i
  change H.s _ = a * H.s _
  rw [mul_left_comm, H.mul]

variable [Fintype ι] [DecidableEq ι]

theorem select (m : Ideal X.R) (ne : (1 : X.R) ∉ m) (hp : (p : X.R) ∈ m)
    (hα : α 1 = 1) (T : Matrix ι ι H.Z.R) (ut : IsUnit T) :
    ∃ f : Selector ι Y, (H.pick T f).det ∉ m := by
  have replace (A : Matrix ι ι X.R) (ok : A.det ∉ m) (j : ι) :
      ∃ k b, (A.updateCol j (H.col T k (H.v.r b))).det ∉ m := by
    by_contra! all
    let L : (ι → X.R) →ₗ[X.R] X.R := (LinearMap.proj j).comp A.cramer
    have basic (k) (b) : L (H.col T k (H.v.r b)) ∈ m := by
      change A.cramer _ j ∈ m
      rw [cramer_apply]
      exact all k b
    have every (k) (z) : L (H.col T k z) ∈ m := by
      refine H.generate 1 (fun z => L (H.col T k z) ∈ m) (fun x y hx hy => by
        rw [map_add, map_add]; exact m.add_mem hx hy) ?_ ?_ z
      · intro x
        rw [pow_one, ← map_natCast H.u.r, col_mul, map_smul, smul_eq_mul]
        exact m.mul_mem_right _ hp
      · intro x y
        rw [col_mul, map_smul, smul_eq_mul]
        exact m.mul_mem_left _ (basic _ _)
    obtain ⟨U, e⟩ := ut.dvd (a := A.map H.u.r)
    have c : (fun i => A i j) = ∑ k, H.col T k (U k j) := by
      ext i
      rw [Finset.sum_apply]
      change A i j = ∑ k, H.s _
      rw [← map_sum, ← mul_apply, ← e, map_apply, H.retract hα]
    have mem : L (fun i => A i j) ∈ m := by
      rw [c, map_sum]
      exact Submodule.sum_mem _ fun k _ => every _ _
    change A.cramer _ j ∈ m at mem
    have ec : A.updateCol j (fun i => A i j) = A := by
      ext i j'
      by_cases h : j' = j <;> simp [h]
    rw [cramer_apply, ec] at mem
    exact ok mem
  have go (s : Finset ι) : ∃ A : Matrix ι ι X.R, A.det ∉ m ∧
      ∀ j ∈ s, ∃ a : ι × Y.R, ∀ i, A i j = H.col T a.1 (H.v.r a.2) i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp [ne]⟩
    | @insert j s hs ih =>
      obtain ⟨A, ok, h⟩ := ih
      obtain ⟨k, b, ok'⟩ := replace A ok j
      refine ⟨_, ok', fun l hl => ?_⟩
      by_cases e : l = j
      · subst l; exact ⟨(k, b), fun _ => updateCol_self⟩
      · simpa [e] using h l (by simpa [e] using hl)
  obtain ⟨A, ok, h⟩ := go Finset.univ
  choose f hf using fun j => h j (Finset.mem_univ _)
  refine ⟨f, ?_⟩
  rw [← show A = H.pick T f from Matrix.ext fun i j => hf j i]
  exact ok

omit [DecidableEq ι] in
lemma pick_mul (S : Matrix ι ι X.R) (T : Matrix ι ι H.Z.R) (f : Selector ι Y) :
    H.pick (S.map H.u.r * T) f = S * H.pick T f := by
  ext i j
  change H.s (_ * _) = _
  rw [mul_apply, Finset.sum_mul, map_sum, mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_apply, mul_assoc, H.mul]
  rfl

omit [DecidableEq ι] [Fintype ι] in
lemma pick_map {V : Tube p} (K : Pairing V Y α) (g : Hom X V)
    (r : Hom H.Z K.Z) (e : r.comp H.v = K.v)
    (hs : ∀ z, g.r (H.s z) = K.s (r.r z))
    (T : Matrix ι ι H.Z.R) (f : Selector ι Y) :
    (H.pick T f).map g.r = K.pick (T.map r.r) f := by
  ext i j
  change g.r (H.s (_ * _)) = K.s (_ * _)
  rw [hs, map_mul, ← e]
  rfl

end Pairing

end BSD.P4.Disk.Zigzag

end

/-!
## A crystal on tubes

Coordinates on the marked part, trivialized on the cold part.
-/

section

open Matrix

namespace BSD.P4.Disk.Zigzag

structure Transport (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  t {X : Tube p} (x y : Mark X) : Matrix ι ι X.R
  refl {X} (x : Mark X) : t x x = 1
  trans {X} (x y z : Mark X) : t x y * t y z = t x z
  map {X Y} (g : Hom X Y) (x y : Mark X) :
    (t x y).map g.r = t (g.comp x) (g.comp y)

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Tube p}

lemma Transport.unit (T : Transport p ι) (x y : Mark X) : IsUnit (T.t x y) :=
  isUnit_iff_exists_inv.mpr ⟨_, (T.trans x y x).trans (T.refl _)⟩

def ColdFrame (p : Nat.Primes) (ι : Type) : Type 1 :=
  ∀ {X : Tube p}, X.Cold → Mark X → Matrix ι ι X.R

structure ColdNatural (T : Transport p ι) (m : ColdFrame p ι) : Prop where
  trans {X : Tube p} (h : X.Cold) (x y : Mark X) : T.t x y * m h y = m h x
  map {X Y : Tube p} (h : X.Cold) (g : Hom X Y) (x : Mark X) :
    (m h x).map g.r = m (g.cold h) (g.comp x)

structure Crystal (T : Transport p ι) where
  m : ColdFrame p ι
  natural : ColdNatural T m
  unit {X : Tube p} (h : X.Cold) (x : Mark X) : IsUnit (m h x)

theorem descend (T : Transport p ι) (hy : Y.Cold) (y : Mark Y) [IsLocalRing Y.R] :
    Nonempty (Crystal T) := by
  obtain ⟨α, hα⟩ := retraction Y
  let H {X : Tube p} (h : X.Cold) := (pairing h hy α).some
  let t {X : Tube p} (h : X.Cold) (x : Mark X) :=
    T.t ((H h).u.comp x) ((H h).v.comp y)
  let J := IsLocalRing.maximalIdeal Y.R
  have pj : (p : Y.R) ∈ J := by
    have : (⊥ : Ideal Y.R).jacobson ≤ J :=
      sInf_le ⟨bot_le, inferInstance⟩
    exact this Y.jac
  obtain ⟨f, hf⟩ := (H hy).select J (fun h => h isUnit_one) pj hα (t hy y) (T.unit _ _)
  let m : ColdFrame p ι := fun h x => (H h).pick (t h x) f
  have hn : ColdNatural T m := by
    constructor
    · intro X h x z
      unfold m t
      rw [← Pairing.pick_mul, T.map, T.trans]
    · intro X V h g x
      obtain ⟨r, eu, ev, es⟩ := (H h).map_lift (H (g.cold h)) g
      unfold m t
      rw [(H h).pick_map _ g r ev es, T.map, ← Hom.comp_assoc, ← Hom.comp_assoc r, eu, ev]
      rw [Hom.comp_assoc]
  refine ⟨⟨m, hn, ?_⟩⟩
  intro X h x
  let U := H h
  rw [isUnit_iff_isUnit_det]
  apply U.unit hα
  rw [RingHom.map_det, ← isUnit_iff_isUnit_det]
  change IsUnit ((m h x).map U.u.r)
  rw [hn.map h, ← hn.trans (U.u.cold h) _ (U.v.comp y), ← hn.map hy]
  refine (T.unit ..).mul ?_
  have um : IsUnit (m hy y) := (isUnit_iff_isUnit_det _).mpr (not_not.mp hf)
  exact um.map U.v.r.mapMatrix

/-- Recognize transport matrices on flat tubes; this suffices. -/
theorem transport
    (law : ∀ {X : Tube p}, Mark X → Mark X → Matrix ι ι X.R → Prop)
    (refl : ∀ {X} (x : Mark X), law x x 1)
    (trans : ∀ {X} (x y z : Mark X) (A B), law x y A → law y z B → law x z (A * B))
    (map : ∀ {X Y} (g : Hom X Y) (x y : Mark X) (A),
      law x y A → law (g.comp x) (g.comp y) (A.map g.r))
    (ex : ∀ {X : Tube p}, X.Flat → ∀ x y : Mark X, ∃! A, law x y A) :
    ∃ T : Transport p ι, ∀ {X} (x y : Mark X), law x y (T.t x y) := by
  obtain ⟨U, a, b, h, lift⟩ := free (X := Start p) eqn_pair (Hom.id _)
  obtain ⟨A, hA, _⟩ := ex h a b
  choose f hf un using lift
  let t {X} (x y : Mark X) := A.map (f X x y).r
  have ht {X} (x y : Mark X) : law x y (t x y) := by
    have e := map (f X x y) a b A hA
    rwa [(hf X x y).1, (hf X x y).2] at e
  have mt {X Y} (g : Hom X Y) (x y : Mark X) :
      (t x y).map g.r = t (g.comp x) (g.comp y) := by
    have eq : g.comp (f X x y) = _ := un Y (g.comp x) (g.comp y) _
      ⟨by rw [Hom.comp_assoc, (hf X x y).1], by rw [Hom.comp_assoc, (hf X x y).2]⟩
    unfold t
    rw [← eq]; rfl
  refine ⟨⟨t, ?_, ?_, mt⟩, ht⟩
  · intro X x
    let i := Hom.id (Start p)
    have e : t i i = 1 := (ex eqn_pair i i).unique (ht i i) (refl i)
    change t (x.comp i) (x.comp i) = 1
    rw [← mt, e, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  · obtain ⟨V, j, c, h', lift'⟩ := free h a
    have e := (ex h' _ _).unique
      (trans _ _ _ _ _ (ht (j.comp a) (j.comp b)) (ht _ c)) (ht _ _)
    intro X x y z
    obtain ⟨k, ⟨ek, ec⟩, _⟩ := lift' X (f X x y) z
    have := congrArg (fun A : Matrix ι ι V.R => A.map k.r) e
    rwa [Matrix.map_mul, mt, mt, mt, ← Hom.comp_assoc, ← Hom.comp_assoc k j b, ek, ec,
      (hf X x y).1, (hf X x y).2] at this

end BSD.P4.Disk.Zigzag

end

end OAI.NumberTheory.BirchSwinnertonDyer
