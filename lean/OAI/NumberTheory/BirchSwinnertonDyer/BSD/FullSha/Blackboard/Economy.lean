module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sequence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Tape.Solve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet

/-!
# A ring of bounded series
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open P2 Geo Tape Common.Ultra Real Filter

structure Watch (K : ℕ → Level) where
  r : ℕ → ℝ
  sees : ∀ k, Place (K k) → Prop
  ok : (∀ k, Tariff (K k)) → Prop
  zero : ok 0
  add {a b} : ok a → ok b → ok (a+b)
  pos {a} : ok a → 0 ≤ a
  safety : ∃ a, ok a ∧ ∀ k v, sees k v → cap v ≤ a k v

abbrev Hut (K : ℕ → Level) (g : ℕ) := Horizon (fun k => Tape g (K k))

namespace Watch

variable {K : ℕ → Level} {g : ℕ}

def tipMap : Hut K g →+* Horizon (fun k => K k) :=
  Common.Ultra.map horizon fun _ => tip

lemma tipMap_skyline (a : ∀ k, Tape g (K k)) :
    tipMap (skyline a) = skyline (fun k => tip (a k)) := map_mk _ _ _

instance : IsLocalHom (tipMap (K := K) (g := g)) where
  map_nonunit x hx := by
    obtain ⟨a,rfl⟩ := mk_surj x
    rw [show Common.Ultra.mk _ _ = skyline from rfl,tipMap_skyline,skyline,mk_unit] at hx
    exact (mk_unit _).mpr (hx.mono fun _ h => (isUnit_map_iff tip _).mp h)


variable (W : Watch K) {a b : ∀ k, Tape g (K k)}

def Paid (a : ∀ k, Tape g (K k)) : Prop :=
  ∃ d, W.ok d ∧ ∀ᶠ k in horizon, ∀ v, W.sees k v →
    Gauge v (W.r k + d k v) (a k) (d k v)


lemma nsmul (n : ℕ) {d} (h : W.ok d) : W.ok (n • d) := by
  induction n with
  | zero => rw [zero_smul]; exact W.zero
  | succ n ih => rw [succ_nsmul]; exact W.add ih h

lemma sum {ι : Type*} (s : Finset ι) (d : ι → ∀ k, Tariff (K k))
    (h : ∀ i, W.ok (d i)) : W.ok (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact W.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact W.add (h i) ih

lemma NN {d} (h : W.ok d) (k) (v) : 0 ≤ d k v := W.pos h k v


lemma paid_zero : W.Paid (g := g) 0 :=
  ⟨0,W.zero,.of_forall fun _ _ _ => Gauge.zero⟩

lemma paid_one : W.Paid (g := g) 1 :=
  ⟨0,W.zero,.of_forall fun _ _ _ => Gauge.one⟩


variable {W}


def Budget (W : Watch K) (d : ∀ k, Tariff (K k)) : Prop :=
  W.ok d ∧ ∀ k v, W.sees k v → cap v ≤ d k v

lemma Budget.nn {d} (h : W.Budget d) (k v) : 0 ≤ d k v := W.NN h.1 k v


lemma together {ι : Type*} [Finite ι] {f : ι → ∀ k, Tape g (K k)}
    (hf : ∀ i, W.Paid (f i)) :
    ∃ d, W.Budget d ∧ ∀ᶠ k in horizon, ∀ v, W.sees k v →
      ∀ i, Gauge v (W.r k + d k v) (f i k) (d k v) := by
  let := Fintype.ofFinite ι
  choose p hp h using hf
  obtain ⟨s,hs,cap⟩ := W.safety
  have H := W.sum Finset.univ p hp
  refine ⟨s + ∑ i, p i, ⟨W.add hs H,?_⟩,?_⟩
  · intro k v hv
    exact (cap k v hv).trans ((le_add_of_nonneg_right (W.pos H)) k v)
  · filter_upwards [eventually_all.mpr h] with k hk v hv i
    have le : p i ≤ s + ∑ j, p j := by
      refine le_trans ?_ (le_add_of_nonneg_left (W.pos hs))
      exact Finset.single_le_sum (fun j _ => W.pos (hp j)) (Finset.mem_univ i)
    exact ((hk i v hv).shrink (by gcongr; exact le k v)).mono (le k v)


lemma together_two (ha : W.Paid a) (hb : W.Paid b) :
    ∃ d, W.Budget d ∧ ∀ᶠ k in horizon, ∀ v, W.sees k v →
      Gauge v (W.r k + d k v) (a k) (d k v) ∧ Gauge v (W.r k + d k v) (b k) (d k v) := by
  let f : Bool → ∀ k, Tape g (K k) := fun t => if t then b else a
  obtain ⟨d,hd,h⟩ := together (W := W) (f := f) (by rintro (_ | _); exact ha; exact hb)
  exact ⟨d,hd,h.mono fun k hk v hv => ⟨hk v hv false,hk v hv true⟩⟩


lemma Paid.add (ha : W.Paid a) (hb : W.Paid b) : W.Paid (a+b) := by
  obtain ⟨d,hd,h⟩ := together_two ha hb
  refine ⟨d+d,W.add hd.1 hd.1,?_⟩
  filter_upwards [h] with k hk v hv
  simp only [Pi.add_apply,Finsupp.add_apply]
  obtain ⟨h₁,h₂⟩ := hk v hv
  exact ((h₁.add h₂).mono (by linarith [hd.2 k v hv])).shrink (by linarith [hd.nn k v])


lemma Paid.mul (ha : W.Paid a) (hb : W.Paid b) : W.Paid (a*b) := by
  obtain ⟨d,hd,h⟩ := together_two ha hb
  refine ⟨d+d,W.add hd.1 hd.1,?_⟩
  filter_upwards [h] with k hk v hv
  simp only [Pi.add_apply,Finsupp.add_apply]
  obtain ⟨h₁,h₂⟩ := hk v hv
  exact (h₁.mul h₂).shrink (by linarith [hd.nn k v])


lemma Paid.neg (ha : W.Paid a) : W.Paid (-a) := by
  obtain ⟨d,hd,h⟩ := ha
  exact ⟨d,hd,h.mono fun k hk v hv => (hk v hv).neg⟩

lemma Paid.congr (ha : W.Paid a) (e : skyline a = skyline b) : W.Paid b := by
  obtain ⟨d,hd,h⟩ := ha
  refine ⟨d,hd,?_⟩
  filter_upwards [h,(mk_eq _).mp e] with k hk ek
  rwa [← ek]


def vault (W : Watch K) (g : ℕ) : Subring (Hut K g) where
  carrier := skyline '' {a | W.Paid a}
  zero_mem' := ⟨_,W.paid_zero,map_zero _⟩
  one_mem' := ⟨_,W.paid_one,map_one _⟩
  neg_mem' := by rintro _ ⟨_,ha,rfl⟩; exact ⟨_,Paid.neg ha,map_neg ..⟩
  add_mem' := by rintro _ _ ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩; exact ⟨_,Paid.add ha hb,map_add ..⟩
  mul_mem' := by rintro _ _ ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩; exact ⟨_,Paid.mul ha hb,map_mul ..⟩


lemma skyline_mem : skyline a ∈ W.vault g ↔ W.Paid a :=
  ⟨fun ⟨_,hb,e⟩ => Paid.congr hb e,fun h => ⟨a,h,rfl⟩⟩

lemma repr_paid (x : W.vault g) : ∃ a, W.Paid a ∧ skyline a = x.val := x.property

def Paid.file (ha : W.Paid a) : W.vault g := ⟨skyline a,skyline_mem.mpr ha⟩


lemma isUnit_vault (x : W.vault g) (e : skyline a = x.val)
    {c} (hc : W.ok c)
    (hi : ∀ᶠ k in horizon, tip (a k) ≠ 0 ∧
      ∀ v, W.sees k v → v.abs ((tip (a k))⁻¹) ≤ exp (c k v)) : IsUnit x := by
  have ha := skyline_mem.mp (e.symm ▸ x.property)
  obtain ⟨d,hd,h⟩ := together_two ha ha
  have inv : W.Paid (fun k => Ring.inverse (a k)) := by
    refine ⟨d+d+d+c, W.add (W.add (W.add hd.1 hd.1) hd.1) hc,?_⟩
    filter_upwards [h,hi] with k hk ik v hv
    simp only [Pi.add_apply,Finsupp.add_apply]
    have := hd.nn k v
    have := hd.2 k v hv
    have := W.NN hc k v
    exact ((hk v hv).1.inverse ik.1 (ik.2 v hv) (by linarith) (by linarith)).mono (by linarith)
  apply IsUnit.of_mul_eq_one inv.file
  apply Subtype.ext
  change x.val * skyline _ = 1
  rw [← e, ← map_mul, ← map_one skyline]
  refine (mk_eq _).mpr ?_
  filter_upwards [hi] with k hk
  exact Ring.mul_inverse_cancel _ ((isUnit_map_iff tip _).mp (isUnit_iff_ne_zero.mpr hk.1))


lemma paid_root {N : ℕ} {p : Fin N → ∀ k, Tape g (K k)}
    (ha : W.Paid a) (hb : W.Paid b) (hp : ∀ j, W.Paid (p j))
    (h₀ : ∀ᶠ k in horizon, tip (a k) = 0 ∧ tip (b k) = 0) :
    W.Paid (fun k => Tape.root (a k) (b k) (fun j => p j k)) := by
  let f : Option (Option (Fin N)) → ∀ k, Tape g (K k)
    | none => a
    | some none => b
    | some (some j) => p j
  have hf : ∀ i, W.Paid (f i)
    | none => ha
    | some none => hb
    | some (some j) => hp j
  obtain ⟨d,hd,h⟩ := together hf
  refine ⟨(N+8) • d,W.nsmul _ hd.1,?_⟩
  filter_upwards [h,h₀] with k hk hz v hv
  have g := gauge_root hz.1 hz.2 (hd.nn k v) (hk v hv none) (hk v hv (some none))
    (p := fun j => p j k) (fun j => hk v hv (some (some j)))
  refine (g.shrink ?_).mono (W.NN (W.nsmul _ hd.1) k v)
  simp only [Pi.smul_apply,Finsupp.smul_apply,nsmul_eq_mul]
  push_cast
  linarith [hd.2 k v hv, mul_le_mul_of_nonneg_left (hd.2 k v hv) (Nat.cast_nonneg (α:=ℝ) N)]


variable (W) (g)

def residue : W.vault g →+* Horizon (fun k => K k) :=
  tipMap.comp (W.vault g).subtype

variable {W} {g}

lemma res_zero (x : W.vault g) (e : skyline a = x.val) :
    W.residue g x = 0 ↔ ∀ᶠ k in horizon, tip (a k) = 0 := by
  change tipMap x.val = _ ↔ _
  rw [← e,tipMap_skyline]
  exact mk_eq_zero


lemma exists_fp (A B : W.vault g) (hA : W.residue g A = 0) (hB : W.residue g B = 0)
    {N : ℕ} (P : Fin N → W.vault g) :
    ∃ X : W.vault g, W.residue g X = 0 ∧ X = A + B*X + ∑ j, P j * X^(j.val+2) := by
  obtain ⟨a,ha,ea⟩ := repr_paid A
  obtain ⟨b,hb,eb⟩ := repr_paid B
  choose p hp ep using fun j => repr_paid (P j)
  rw [res_zero A ea] at hA
  rw [res_zero B eb] at hB
  have paid := paid_root ha hb hp (hA.and hB)
  let X := paid.file
  let x := fun k => Tape.root (a k) (b k) (fun j => p j k)
  have e : skyline x = X.val := rfl
  refine ⟨X,(res_zero X e).mpr (hA.mono fun _ h => tip_root _ _ _ h),?_⟩
  apply (W.vault g).subtype_injective
  simp only [map_add,map_mul,map_sum,map_pow,Subring.coe_subtype,
    ←e, ←ea, ←eb, ←ep]
  simp only [← map_pow, ← map_mul, ← map_sum, ← map_add]
  apply (mk_eq _).mpr
  filter_upwards [hA,hB] with k h k'
  simp only [Pi.add_apply,Pi.mul_apply,Finset.sum_apply,Pi.pow_apply]
  exact root_step _ h k'


open Polynomial

lemma hensel_quad {R S : Type} [CommRing R] [CommRing S]
    (p : R →+* S) [IsLocalHom p] (hp : Function.Surjective p)
    (fp : ∀ (A : R), p A = 0 → ∀ {N : ℕ} (P : Fin N → R),
      ∃ x, p x = 0 ∧ x = A + ∑ j, P j * x^(j.val+2)) : HenselMap p := by
  intro f _ z hz hd
  obtain ⟨y,rfl⟩ := hp z
  rw [eval₂_at_apply] at hz
  rw [eval₂_at_apply,isUnit_map_iff] at hd
  let q := taylor y f
  let d := f.derivative.eval y
  let u : R := - Ring.inverse d
  have hu : d * u = -1 := by
    rw [show u = _ from rfl,mul_neg,Ring.mul_inverse_cancel d hd]
  obtain ⟨x,hx,e⟩ := fp (u * f.eval y) (by rw [map_mul,hz,mul_zero])
    (fun j : Fin q.natDegree => u * q.coeff (j.val+2))
  simp only [mul_assoc, ← Finset.mul_sum, ← mul_add] at e
  have de := congrArg (d * ·) e
  beta_reduce at de
  rw [← mul_assoc,hu] at de
  refine ⟨x+y, by rw [map_add,hx,zero_add], ?_⟩
  rw [← taylor_eval, eval_eq_sum_range' (n := q.natDegree+2) (by unfold q; omega),
    Finset.sum_range_succ',Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range,
    zero_add,taylor_coeff_one,taylor_coeff_zero,pow_one,pow_zero,mul_one]
  linear_combination de


variable (W) (g) [IsLocalRing (W.vault g)]

instance : IsLocalRing (W.residue g).range :=
  .of_surjective' _ (W.residue g).rangeRestrict_surjective

instance : IsLocalHom (W.residue g).rangeRestrict :=
  .of_surjective _ (W.residue g).rangeRestrict_surjective

lemma hensel : HenselMap (W.residue g).rangeRestrict := by
  apply hensel_quad _ (W.residue g).rangeRestrict_surjective
  intro A hA N P
  obtain ⟨x,hx,e⟩ := exists_fp A 0 (congrArg Subtype.val hA) (map_zero _) P
  rw [zero_mul,add_zero] at e
  exact ⟨x,Subtype.ext hx,e⟩

end Watch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
