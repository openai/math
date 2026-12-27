module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Product


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

def shoot (p : Nat.Primes) (k : ℕ) : TiltInt p ≃+* TiltInt p :=
  (TiltInt.phi^k).symm

section
open Polynomial

/-- M=p^k roots of a, indexed as buds: for b in the list
the actual root is sharp(b^(1/M)). -/
structure Roots (a : CpInt p) (k : ℕ) (l : List (TiltInt p)) : Prop where
  length : l.length = p ^ k
  fact : (l.map fun b => X - C (TiltInt.sharp (shoot p k b))).prod =
    X ^ ((p : ℕ) ^ k) - C a


lemma Roots.singleton (b : TiltInt p) : Roots (TiltInt.sharp b) 0 [b] :=
  ⟨by simp, by simp; rfl⟩

lemma exists_roots (a : CpInt p) (k : ℕ) : ∃ l, Roots a k l := by
  let f := X ^ ((p : ℕ)^k) - C a.val
  have hpk := pow_pos p.prop.pos k
  have hm : Monic f := monic_X_pow_sub_C _ hpk.ne'
  have hs := IsAlgClosed.splits f
  have h : ∀ x ∈ f.roots, ∃ b, (TiltInt.sharp (shoot p k b)).val = x := by
    intro x hx
    have e : x ^ ((p : ℕ)^k) = a.val := by
      simpa [f,IsRoot.def,sub_eq_zero] using (mem_roots hm.ne_zero).mp hx
    have hn : ‖x‖ ≤ 1 := by
      by_contra! hb
      have := one_lt_pow₀ hb hpk.ne'
      rw [← norm_pow,e] at this
      exact this.not_ge a.prop
    obtain ⟨y,hy⟩ := TiltInt.sharp_surjective ⟨x,hn⟩
    obtain ⟨b,rfl⟩ := (shoot p k).surjective y
    exact ⟨b,by rw [hy]⟩
  choose! b hb using h
  refine ⟨f.roots.toList.map b,⟨?_,?_⟩⟩
  · rw [List.length_map,Multiset.length_toList, ← hs.natDegree_eq_card_roots]
    exact natDegree_X_pow_sub_C
  let i := (localSubring (Cp p)).subtype
  apply Polynomial.map_injective i Subtype.val_injective

  simp only [Polynomial.map_list_prod,List.map_map,Function.comp_def,
    Polynomial.map_sub,map_X,map_C,Polynomial.map_pow]
  refine Eq.trans ?_ (hs.eq_prod_roots_of_monic hm).symm
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]
  refine congrArg Multiset.prod (Multiset.map_congr rfl (fun x hx => ?_))
  exact congrArg (fun x => X - C x) (hb x hx)


lemma Roots.apply {a : CpInt p} {k l} (h : Roots a k l) (y) :
    (l.map fun b => y - TiltInt.sharp (shoot p k b)).prod = y ^ ((p : ℕ)^k) - a := by
  simpa [_root_.map_list_prod,Function.comp_def] using congrArg (evalRingHom y) h.fact

end

lemma perturb_one (x c : CpInt p) :
    ∀ᶠ t : k0 p in cofinite, ∀ u : CpInt p, CpInt.res u = t →
      x + p*u - c ∣ (p : CpInt p) := by
  by_cases h : (p : CpInt p) ∣ c - x
  · obtain ⟨v,hv⟩ := h
    filter_upwards [eventually_cofinite_ne (CpInt.res v)] with t ht
    intro u hu
    rw [show c = p*v + x from sub_eq_iff_eq_add.mp hv,
      show x + p*u - (p*v + x) = p*(u-v) by ring]
    have he : ¬ ‖(u-v).val‖ < 1 :=
      fun hlt => ht (hu.symm.trans (CpInt.res_eq.mpr hlt))
    have d : u-v ∣ 1 := by
      rw [← valp_le_iff_dvd p, valp_le_valp_iff]
      simpa using not_lt.mp he
    simpa using mul_dvd_mul_left (p : CpInt p) d
  refine Eventually.of_forall fun _ u _ => ?_
  have : x+p*u-c ∣ (p : CpInt p) ∨ (p : CpInt p) ∣ x+p*u-c := by
    rw [← valp_le_iff_dvd p,← valp_le_iff_dvd p]
    exact le_total ..
  rcases this with ha | ha
  · exact ha
  · exact (h (by convert dvd_sub (dvd_mul_right (p : CpInt p) u) ha using 1; ring)).elim


lemma perturb (x : CpInt p) (l : List (CpInt p)) :
    ∃ y, (p : CpInt p) ∣ y - x ∧ ∀ c ∈ l, y - c ∣ (p : CpInt p) := by
  have h := (eventually_all_finite (List.finite_toSet l)).mpr
    (fun c _ => perturb_one x c)
  obtain ⟨t,ht⟩ := h.exists
  obtain ⟨u,hu⟩ := CpInt.res_surjective t
  exact ⟨x+p*u, by simp, fun c hc => ht c hc u hu⟩

private lemma dvd_list_prod {α} {R : Type*} [CommMonoid R]
    {l m : List α} (h : l.Sublist m) (f g : α → R) (r)
    (hf : ∀ x ∈ m, f x ∣ g x ∧ f x ∣ r) :
    (m.map f).prod ∣ r ^ (m.length - l.length) * (l.map g).prod := by
  induction h with
  | slnil => simp
  | @cons l m a h ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.succ_sub h.length_le,
      pow_succ', mul_assoc]
    exact mul_dvd_mul (hf a (by simp)).2 (ih (fun x hx => hf x (by simp [hx])))
  | cons_cons a h ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
    rw [mul_left_comm]

    exact mul_dvd_mul (hf a (by simp)).1 (ih (fun x hx => hf x (by simp [hx])))

namespace Roots
variable {a : CpInt p} {k : ℕ} {l : List (TiltInt p)} (h : Roots a k l)

include h in
lemma deletion {x} (hx : (p : CpInt p)^(k+1) ∣ x ^ ((p : ℕ)^k) - a)
    (f : TiltInt p → CpInt p)
    (hf : ∀ b, floor p (f b) = floor p (x - TiltInt.sharp (shoot p k b)))
    {m : List (TiltInt p)} (hm : m.Sublist l) :
    (p : CpInt p)^(k+1) ∣ p ^ (l.length - m.length) * (m.map f).prod := by
  let c b := TiltInt.sharp (shoot p k b)
  obtain ⟨y,hxy,hy⟩ := perturb x (l.map c)
  have hd : (p : CpInt p)^(k+1) ∣ y ^ ((p : ℕ)^k) - a := by
    simpa using dvd_add (dvd_sub_pow_of_dvd_sub hxy k) hx
  rw [← h.apply] at hd
  refine hd.trans (dvd_list_prod hm _ _ _ (fun b hb => ?_))
  have hd' := hy _ (List.mem_map_of_mem hb)
  have he : (p : CpInt p) ∣ f b - (x - c b) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hf b))
  have := hd'.trans (dvd_sub he hxy)
  rw [show _ - (y-x) = f b - (y-c b) by ring, dvd_sub_self_right] at this
  exact ⟨this,hd'⟩


lemma ancestor (b : TiltInt p) {n j} (hj : k+j = 2*n) :
    sprouts p n b ^ ((p : ℕ)^j) = shoot p k b := by
  apply (TiltInt.phi ^ k).injective
  rw [shoot,RingEquiv.apply_symm_apply,phi_pow, ← pow_mul,mul_comm, ← pow_add,hj]
  exact sprouts_pow ..

lemma bound_dvd (i : ℕ) (x : CpInt p) : Bound i x.val ↔ (p : CpInt p)^i ∣ x := by
  rw [← valp_le_iff_dvd p]
  simp [Bound,AddValuation.map_pow]

lemma bound_cancel {i j : ℕ} {x : CpInt p} (h : (p : CpInt p)^i ∣ p^j * x) :
    Bound ((i:ℝ) - j) x.val := by
  rw [← bound_dvd] at h
  simp [Bound,AddValuation.map_pow,AddValuation.map_mul] at h

  rw [Bound]
  by_contra! hb
  exact h.not_gt (by simpa only [← WithTop.coe_add,add_sub_cancel,← WithTop.coe_natCast] using
    WithTop.add_lt_add_left (WithTop.coe_ne_top (a := (j : ℝ))) hb)

include h in
lemma bound {m : List (TiltInt p)} (hm : m.Sublist l) (hne : m ≠ [])
    {n j} (hj : k+j = 2*n) (z : CpInt p)
    (hz : Bound (k+1) (z.val ^ N p n - a.val)) :
    Bound ((k+1 - ((l.length-m.length : ℕ) : ℝ)) / (p^j))
      ((bouquet m).apply n z.val) := by
  let q := (p : ℕ)^j
  have hd : (p : CpInt p)^(k+1) ∣ (z ^ q) ^ ((p : ℕ)^k) - a := by
    rw [← bound_dvd,Nat.cast_add,Nat.cast_one, ← pow_mul,mul_comm q]
    unfold q
    rw [← pow_add,hj]
    simpa using! hz
  let f (b : TiltInt p) := z - (bud b).int n
  have hf (b) : floor p (f b ^ q) =
      floor p (z^q - TiltInt.sharp (shoot p k b)) := by
    let := floor_char p
    have e : TiltInt.sharp (shoot p k b) = ((bud b).int n) ^ q := by
      rw [← ancestor b hj,map_pow]
      rfl
    rw [e]
    simp [f,q,sub_pow_expChar_pow]
  have hbound := bound_cancel (h.deletion hd (fun b => f b ^ q) hf hm)

  have ef : ((m.map fun b => f b ^ q).prod).val = ((bouquet m).apply n z.val)^q := by
    rw [bouquet_apply hne]
    change (localSubring (Cp p)).subtype _ = powMonoidHom q _
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    rfl
  have qp : 0 < q := pow_pos p.prop.pos _
  have eq : (q : ℝ) = p^j := Nat.cast_pow ..
  rw [ef,Nat.cast_add,Nat.cast_one] at hbound
  rwa [← eq, ← Bound.pow_iff qp,div_mul_cancel₀ _ (by positivity)]

end Roots


def fixedCenter (a : CpInt p) : Center p :=
  ⟨fun _ => a.val,fun _ => Bound.norm.mpr a.prop⟩

def magnify (p : Nat.Primes) : Expo := fun n => ⟨N p n,N_pos ..⟩

def powerRod (a : CpInt p) := Rod.power (magnify p) (fixedCenter a)

lemma powerRod_d (a : CpInt p) (n) : (powerRod a).d n = N p n := rfl

lemma powerRod_apply (a : CpInt p) (n z) :
    (powerRod a).apply n z = z ^ N p n - a.val := rfl

namespace Window

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] (W : Window p C)

abbrev powerOrder (z : Ori) (a) := W.order (aux z) (powerRod a)

/-- Deletion estimate with at most e factors deleted.
Written without denominators; r input depth (s/M), w output frequency. -/
lemma roots (z) {a k l} (h : Roots a k l)
    {e} (he : e ≤ k) {m : List (TiltInt p)} (hm : m.Sublist l)
    (drop : l.length - m.length ≤ e)
    {r w} (hr : 0 ≤ r)
    (hb : (k+1:ℝ)*w ≤ (k+1-e)*((p:ℝ)^k*r) - W.D) :
    W.factors (aux z) m r ≤ W.powerOrder z a w := by
  have hl : k < l.length := by
    rw [h.length]; exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left p.prop.two_le k)
  have hm0 : 0 < m.length := by omega
  have ne := List.length_pos_iff.mp hm0
  let loss := (k+1:ℝ) - ((l.length-m.length : ℕ):ℝ)
  let u := loss * p^k / m.length

  have hp : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
  have hloss : k+1 - e ≤ loss :=
    sub_le_sub_left (by exact_mod_cast drop) _
  have hn : 0 ≤ loss := le_trans (by
    have : (e:ℝ) ≤ k := by exact_mod_cast he
    linarith) hloss
  have hu : 0 ≤ u := by unfold u; positivity
  have eu : u * m.length = loss * p^k := div_mul_cancel₀ _ (by positivity)
  refine W.order_compare _ _ _ hu (v := k+1) (by positivity) (hb.trans ?_) ?_
  · rw [← mul_assoc u,eu,mul_assoc loss]
    gcongr
  filter_upwards [eventually_ge_atTop k] with n hn
  intro x hx
  rw [powerRod_d,Track.unit,aux_scale,
    div_mul_cancel₀ _ (by exact_mod_cast (N_pos p n).ne')] at hx
  let y : CpInt p := ⟨x,Bound.norm.mp ((Rod.unit ..).mp (hx.mono (by positivity)))⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show k ≤ 2*n by omega)
  rw [Track.unit,aux_scale,bouquet_d ne,div_mul_eq_mul_div,eu,N,hj,
    Nat.cast_pow,pow_add,mul_comm loss,mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')]
  exact h.bound hm ne hj.symm y hx

lemma roots_one (z) (b : TiltInt p) {r} (hr : 0 ≤ r) :
    (W.pad (aux z)).van (bud b).val r ≤ W.powerOrder z (TiltInt.sharp b) (r-W.D) := by
  rw [← W.factors_singleton]
  exact W.roots z (Roots.singleton b) le_rfl (.refl _) (by simp) hr (by simp)

end Window
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
