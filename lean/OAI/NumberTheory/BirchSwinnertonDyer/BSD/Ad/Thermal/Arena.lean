module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Convex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert

/-!
# Sweep bounds

`Arena` is a nonarch tensor functional on a plane
over trivially valued rationals, with starting Fock system. We may test
sweeps after any number of doublings and at any dilation of the plane.

Here's the linear upper bound predicate; it's convex in configurations.
`Pair.lean` gives the two-point formula and proves finiteness of the least
bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open BSD.H BSD.Flat

structure Arena where
  H : TF ℂ ℚ
  trivial : H.Triv
  realizes : H.Realizes
  F : Fock
  positive : 0 < F.n
  full : F.Full

namespace Arena
variable (T : Arena)

@[instance_reducible] def sys : ℕ → Fock
  | 0 => T.F
  | h+1 => (sys h).pair (sys h)

theorem sys_succ (h) : T.sys (h+1) = (T.sys h).pair (T.sys h) := rfl

theorem sys_full (h) : (T.sys h).Full := by
  induction h with
  | zero => exact T.full
  | succ h ih => exact ih.pair ih

theorem sys_size (h) : h < (T.sys h).n := by
  induction h with
  | zero => exact T.positive
  | succ => rw [sys_succ,Fock.pair_n]; omega

theorem sys_pos (h) : (0:ℝ) < (T.sys h).n :=
  Nat.cast_pos.mpr (lt_of_le_of_lt h.zero_le (T.sys_size h))

def dil (r : ℝ) (p : Point) := r • p.1

def price {r : ℝ} (hr : 0 < r) : TF Point ℚ :=
  (T.H.pull (dil r)).scale r⁻¹ (inv_pos.mpr hr)

variable {r s : ℝ}

theorem price_triv (hr : 0 < r) : (T.price hr).Triv := by
  apply TF.Triv.scale
  exact T.trivial

@[simp] theorem price_dist (hr : 0 < r) (p q) :
    (T.price hr).dist p q = dist p.1 q.1 := by
  rw [price,TF.scale_dist,TF.pull_dist,T.realizes]
  rw [dil,dil,dist_smul₀,Real.norm_eq_abs,abs_of_pos hr,inv_mul_cancel_left₀ hr.ne']

theorem price_mono (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) (t) :
    (T.price hr).real t ≤ (T.price hs).real t := by
  have hw : r/s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one hs).mpr hrs⟩
  let c : Point → ℂ := fun _ => 0
  have hon : (t.push c).On {0} := by
    intro p hp i j q hq
    exact (hp (Finset.mem_singleton.mpr hq.symm)).elim
  have z : T.H.real (t.push c) = 0 := le_antisymm
    (by simpa using T.trivial.real_bound _ hon)
    (T.trivial.real_nonneg _)
  have := T.realizes.convex t (x:=c) (y:=dil s) (z:=dil r) hw (fun p => by
    rw [show dil r p = CAT.mix (r/s) (c p) (dil s p) by
          simp only [CAT.mix_eq_smul hw,c,dil,smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hs.ne']]
    exact CAT.isMix_mix hw ..)
  rw [z,mul_zero,zero_add] at this
  simp only [price,TF.scale_real,TF.pull_real]
  refine (mul_le_mul_of_nonneg_left this (inv_pos.mpr hr).le).trans ?_
  rw [← mul_assoc,div_eq_mul_inv,inv_mul_cancel_left₀ hr.ne']

private theorem price_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (t : Ten Point ℚ) (f g : Point → Point)
    (h : ∀ p, p.1 = a • (f p).1 + b • (g p).1) :
    (T.price hr).real t ≤
      a * (T.price (by positivity : 0 < 2*a*r)).real (t.push f) +
      b * (T.price (by positivity : 0 < 2*b*r)).real (t.push g) := by
  let u := fun p => dil (2*a*r) (f p)
  let v := fun p => dil (2*b*r) (g p)
  have m (p) : CAT.mid (u p) (v p) = dil r p := by
    rw [CAT.mid,CAT.mix_eq_smul CAT.in_half]
    unfold u v dil
    rw [h p]
    module
  have l := T.realizes.mid_le t u v
  simp only [m] at l
  simp only [price,TF.scale_real,TF.pull_real,Ten.push_push]
  change _ ≤ a * (_ * T.H.real (t.push u)) + b * (_ * T.H.real (t.push v))
  refine (mul_le_mul_of_nonneg_left l (inv_pos.mpr hr).le).trans (le_of_eq ?_)
  field_simp

/-- Test at one level (only full degree, nonzero trace tensor). -/
structure Test (A : Finset Point) (h : ℕ) where
  b : Box Point
  u : b.I → (T.sys h).M
  w : ℝ
  swept : Sweep (T.sys h) b A u (T.sys h).n w
  nz : (b.tensor (fun i => (T.sys h).τ (u i))).NZ

variable {T} {A B C : Finset Point} {h : ℕ}

@[instance_reducible] def Test.tensor (x : T.Test A h) :=
  x.b.tensor fun i => (T.sys h).τ (x.u i)

def Test.value (x : T.Test A h) (hr : 0 < r) :=
  ((T.price hr).real x.tensor + x.w) / (T.sys h).n

variable (T)

def Bound (A : Finset Point) (s : ℝ) : Prop :=
  ∀ ⦃h⦄ (x : T.Test A h) {r : ℝ} (hr : 0 < r), x.value hr ≤ s

variable {T}

theorem Bound.raw (hs : T.Bound A s) (x : T.Test A h) (hr : 0 < r) :
    (T.price hr).real x.tensor + x.w ≤ (T.sys h).n * s :=
  (div_le_iff₀' (T.sys_pos h)).mp (hs x hr)

theorem Bound.mono (hs : T.Bound A s) (sub : C ⊆ A) : T.Bound C s :=
  fun {_} x {_} hr => hs {x with swept := x.swept.mono sub} hr

theorem Bound.combine {a b t : ℝ} (hs : T.Bound A s) (ht : T.Bound B t)
    (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ p ∈ C, ∃ u ∈ A, ∃ v ∈ B, p.1 = a • u.1 + b • v.1 ∧
      p.2 ≤ a * u.2 + b * v.2) :
    T.Bound C (a*s+b*t) := by
  have aux (p : Point) : ∃ u v : Point, (p ∈ C → u ∈ A) ∧ (p ∈ C → v ∈ B) ∧
      p.1 = a • u.1 + b • v.1 ∧ (p ∈ C → p.2 ≤ a * u.2 + b * v.2) := by
    by_cases hp : p ∈ C
    · obtain ⟨u,hu,v,hv,e,g⟩ := hc p hp
      exact ⟨u,v,fun _ => hu,fun _ => hv,e,fun _ => g⟩
    refine ⟨a⁻¹ • p,0,fun h => (hp h).elim,fun h => (hp h).elim,?_,fun h => (hp h).elim⟩
    rw [Prod.smul_fst,Prod.fst_zero,smul_zero,add_zero,smul_inv_smul₀ ha.ne']
  choose f g hf hg he hi using aux
  intro h x r hr
  obtain ⟨y,z,u,v,w⟩ := x.swept.splitPlacement a b f g hf hg hi
  refine (div_le_iff₀' (T.sys_pos h)).mpr ((add_le_add (T.price_split ha hb hr x.tensor f g he)
    w).trans ?_)
  rw [add_add_add_comm,← mul_add,← mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (hs.raw ⟨_,_,_,u,x.nz⟩ _) ha.le)
    (mul_le_mul_of_nonneg_left (ht.raw ⟨_,_,_,v,x.nz⟩ _) hb.le)).trans ?_
  exact le_of_eq (by ring)

/-- Removing the degree/nonzero conditions. -/
theorem Bound.le (hs : T.Bound A s)
    {b : Box Point} {u d w} (g : Sweep (T.sys h) b A u d w)
    (hr : 0 < r) :
    T.price hr (b.tensor fun i => (T.sys h).τ (u i)) ≤
      ↑((T.sys h).n * s - w : ℝ) := by
  by_cases z : (b.tensor fun i => (T.sys h).τ (u i)).NZ
  · obtain ⟨i,hi⟩ := (Ten.nz_iff _).mp z
    obtain rfl := (g.grade i).deg_eq hi
    rw [← (T.price hr).coe_real z,WithBot.coe_le_coe]
    exact le_sub_iff_add_le.mpr (hs.raw ⟨_,_,_,g,z⟩ hr)
  rw [(TF.eq_bot_iff _ _).mpr z]
  exact bot_le

theorem Bound.point (hs : T.Bound A s) {p} (hp : p ∈ A) : p.2 ≤ s := by
  let F := T.sys 0
  obtain ⟨u,g,e⟩ := (T.sys_full 0).col F.high
  rw [F.deg_high] at g
  have k := hs.le (h:=0) (b:=Box.unit _) (.port (u:=fun _ => u) hp
    (fun _ _ _ => rfl) (fun _ => g)) zero_lt_one
  change (T.price _) (Ten.scalar (u F.high F.vac)) ≤ _ at k
  rw [TF.scalar,e,_root_.ite_eq_left rfl,LogVal.map_one,← WithBot.coe_zero,WithBot.coe_le_coe,
    sub_nonneg] at k
  exact le_of_mul_le_mul_left k (T.sys_pos 0)

theorem Test.mono (x : T.Test A h) (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) :
    x.value hr ≤ x.value hs :=
  div_le_div_of_nonneg_right (by gcongr; exact T.price_mono hr hs hrs _) (T.sys_pos h).le

theorem Test.double (x : T.Test A h) (S : Finset Point) (on : x.b.On S)
    (hr : 0 < r) :
    ∃ y : T.Test A (h+1), y.b.On S ∧ y.value hr = x.value hr := by
  let F := T.sys h
  let c := x.b.prod x.b
  let v := fun i : c.I => F.L F (x.u i.1) * F.R F F.n (x.u i.2)
  have t : (c.tensor fun i => (T.sys (h+1)).τ (v i)) = x.tensor * x.tensor :=
    congrArg c.tensor (funext (fun i => F.τ_lr F ..))
  have nz : x.tensor.NZ := x.nz
  refine ⟨⟨c,v,x.w+x.w,((x.swept.left F).fst _).mul ((x.swept.right F).snd _),
    by rw [t]; exact nz.mul nz⟩, Box.On.prod on on, ?_⟩
  change ((T.price hr).real (c.tensor fun i => (T.sys (h+1)).τ (v i)) +
    (x.w+x.w)) / _ = _
  rw [t,TF.real_mul _ nz nz,sys_succ,Fock.pair_n,Nat.cast_add,add_add_add_comm,
    ← two_mul,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem Test.raise (x : T.Test A h) (S : Finset Point) (on : x.b.On S)
    (hr : 0 < r) {k} (hk : h ≤ k) :
    ∃ y : T.Test A k, y.b.On S ∧ y.value hr = x.value hr := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨x,on,rfl⟩
  | succ _ _ ih =>
    obtain ⟨y,a,g⟩ := ih
    rw [← g]
    exact y.double S a hr

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
