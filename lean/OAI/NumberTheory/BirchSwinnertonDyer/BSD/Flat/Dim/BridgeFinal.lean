module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftAPI

/-! # No rail saving: finishing the reduction

From ‘cheapness with errors’ we want to deduce a contradiction to a
given modular k-flat. Make an integral supply: one big direct sum of
wire alternatives on terminal pairs, with the wire bit count chosen
as a common budget over the pair distance, rounded up. Make a target:
a rail identity of large but fixed size, just over budget. In the given
metric the target costs more, since the sum overhead and rounding are
small. We now show that the target is liftable: take good approximations
at the powers needed by diagonal lifting. For any terminal spectrum point,
the supply cost over the budget gives a Lipschitz bound; hence those
approximations are cheap enough because they're strictly under budget.
We use the lift API (`Ten.supplies_of_liftable`) to pass back from this
comparison to a genuine comparison, contradicting modularity.

Thus producing rail savings in context `Step` suffices.
The theorem `dim_induction` applies this contradiction at each dimension. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

namespace Save

variable {k : ℕ}

abbrev P (k : ℕ) := Fin k × Bool

def pos (p : P k) : Plane k := ray 1 p.1 p.2

def dist0 (p q : P k) := euclid (pos p) (pos q)

theorem dist_pos (p q : P k) (hne : p ≠ q) : 0 < dist0 p q := by
  apply Plane.pos
  rintro h
  apply hne
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  replace h := congrFun h i
  by_cases e : j = i <;> cases b <;> cases c <;> norm_num [pos,e] at h <;> simp [e]

theorem dist_le (p q : P k) : dist0 p q ≤ 2 := by
  apply (Plane.triangle _ 0 _).trans
  rw [Plane.comm 0]
  norm_num [pos]

variable (k) in
@[instance_reducible] def demand (B : ℕ) : Ten (P k) ℚ :=
  Ten.wires ℚ (fun i => (i,false)) (fun i => (i,true)) (fun _ => BitVec B)

theorem int_demand (B) : (demand k B).Integral :=
  Ten.Integral.pi (fun _ => Ten.integral_wire _ _ _)

theorem price_demand (B) (F : TF (P k) ℚ) (hf : F.dist = dist0) :
    F (demand k B) = ↑(2 * k * B * Real.log 2) := by
  rw [demand,Ten.wires,F.pi,finsum_eq_sum_of_fintype]
  simp_rw [F.wire,Nat.card_eq_fintype_card,card_bitVec,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow,hf,dist0,pos,Plane.ray_dist]
  rw [← WithBot.coe_sum]
  congr 1
  simp; ring

def count (M : ℝ) (a : P k × P k) : ℕ := ⌈M / dist0 a.1 a.2⌉₊

def alt (M : ℝ) (a : P k × P k) : Ten (P k) ℚ :=
  Ten.wire ℚ a.1 a.2 (BitVec (count M a))

variable (k) in
def supply (M : ℝ) : Ten (P k) ℚ :=
  Ten.dsum (full _) (alt M)

theorem int_supply (M) : (supply k M).Integral := by
  intro i
  simp only [supply,Ten.dsum, Box.tensor, Function.extend]
  split
  · exact Ten.integral_wire _ _ _ _
  · exact isIntegral_zero

section

variable [NeZero k]

theorem nz_supply (M) : (supply k M).NZ :=
  (Ten.isStack_dsum (full_nonempty _) (alt M) (fun _ => Box.on_full _)).nz_iff.mpr
    ⟨Classical.ofNonempty, Ten.wire_nz _ _ _⟩

variable (F : TF (P k) ℚ)

theorem supply_formula (M) :
    F (supply k M) = lse (F.width (full _)) (fun a : P k × P k =>
      ↑(F.dist a.1 a.2 * (count M a * Real.log 2))) := by
  rw [supply,F.dsum (full_nonempty _) _ (fun _ => Box.on_full _)]
  simp [alt,F.wire,Nat.card_eq_fintype_card,Real.log_pow]

/-- In a spectrum point realizing the metric, supply has price (up to
constant overhead independent of M) at most M, in bit units. -/
theorem upper (hf : F.dist = dist0) :
    ∃ C : ℝ, ∀ M, 0 < M → F (supply k M) ≤ ↑(M * Real.log 2 + C) := by
  set L := Real.log 2
  let w := F.width (full _)
  let N := Nat.card (P k × P k)
  refine ⟨2*L + w * Real.log N, fun M hM => ?_⟩
  rw [supply_formula,← add_assoc, ← add_mul, WithBot.coe_add]
  refine lse_le (F.width_nonneg _) ?_
  rintro ⟨p,q⟩
  dsimp only
  rw [WithBot.coe_le_coe,hf,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ log_two_pos.le
  by_cases h : p = q
  · subst q
    rw [dist0,euclid_self,zero_mul]
    positivity
  have hp := dist_pos p q h
  calc
    _ ≤ dist0 p q * (M/dist0 p q + 1) :=
      mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le hp.le
    _ ≤ M + 2 := by
      rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
      exact add_le_add le_rfl (dist_le ..)

/-- Supply price gives a Lipschitz bound. -/
theorem lower (hf : F.Triv) {M} (hM : 0 < M) :
    ∃ t : ℝ, 0 ≤ t ∧
      (∀ p q, F.dist p q ≤ t * dist0 p q) ∧
      M * (t * Real.log 2) = F.real (supply k M) := by
  have hl := log_two_pos
  have hm : 0 < M * Real.log 2 := by positivity
  refine ⟨F.real (supply k M) / (M*Real.log 2),
    div_nonneg (hf.real_nonneg _) hm.le, ?_, by field_simp⟩
  intro p q
  by_cases h : p = q
  · subst q; simp [dist0]
  have hp := dist_pos p q h
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have he : F.dist p q * (count M (p,q) * Real.log 2) ≤ F.real (supply k M) := by
    rw [← WithBot.coe_le_coe,F.coe_real (nz_supply _),supply_formula]
    exact le_lse _ (fun a => ↑(F.dist a.1 a.2 * (count M a * Real.log 2))) (p,q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hp.le)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (F.dist_nonneg ..)
  rw [mul_right_comm (count M (p,q) : ℝ)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp (Nat.le_ceil _)) hl.le

end

section

open BSD.H

/-- Restrict rail boundary to powers with B bits per copy. -/
theorem pack (S : Type) [Fintype S] {n B : ℕ} (hc : B*n ≤ Fintype.card S) :
    let t := demand k B ^ n
    ∃ u : t.I → Rail k S,
      ((t.push pos).fmt.Morph (railFmt k S) u) ∧
      ∀ x, railId (u x) = t.val x := by
  classical
  intro t
  obtain ⟨e⟩ : Nonempty ((Fin n → BitVec B) ↪ (S → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [← pow_mul] using Nat.pow_le_pow_right (show 0 < 2 from by decide) hc
  let left (x : t.I) i j := (x j i).1
  let right (x : t.I) i j := (x j i).2
  refine ⟨fun x i b => if b then e (right x i) else e (left x i), ?_, ?_⟩
  · intro p a b h
    apply (railFmt_agrees ..).mpr
    rintro i (_|_) hi <;> simp <;> funext j
    · exact (h (i,false) hi j i).1 rfl
    · exact (h (i,true) hi j i).2 rfl
  intro (x : Fin n → Fin k → BitVec B × BitVec B)
  simp only [railId_eq,t,Ten.pow_val,demand,Ten.wires,Ten.pi_val,
    finprod_eq_prod_of_fintype,Ten.wire_val]
  simp [left,right]
  split
  · rename_i h
    have hh i j : (x j i).1 = (x j i).2 := congrFun (h i) j
    simp [hh]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
    exact (Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_univ i) (_root_.ite_eq_right hj))).symm

theorem dominated [NeZero k] {M : ℝ} (hM : 0 < M) {n : ℕ}
    (t : Ten (P k) ℚ) (hc : Cheap (t.push pos).fmt (n*M) t.val)
    (F : TF (P k) ℚ) (hF : F.Modular) :
    F t ≤ F (supply k M ^ n) := by
  obtain ⟨r,hr,hd,e⟩ := lower F hF.triv hM
  have h : F t ≤ ↑(n*M * (r * Real.log 2)) := by
    obtain ⟨G,hG,rfl,bd⟩ := GeomImpl.extend_plane hF pos hr hd
    exact hc.sound hG.triv hr bd
  rw [← F.coe_real ((nz_supply M).pow n), F.real_pow]
  rwa [mul_assoc,e] at h

/-- Saving at a certain scale. -/
def Saved (k : ℕ) (q : ℝ) (N : ℕ) : Prop :=
  ∃ (S : Type) (_ : Fintype S), N ≤ Fintype.card S ∧
    ∃ l : ℕ, N * l ≤ (Fintype.card S)^2 ∧
      Approx (k:=k) (q*Fintype.card S) l ((N*Fintype.card S : ℕ) : ℤ)
        (railId (Slot:=S)) (fun _ => 0)

def Plenty (k : ℕ) (q : ℝ) := ∀ N : ℕ, 0 < N → Saved k q N

/-- Passing to batches of size B, pinning any residue. -/
theorem rates {q M : ℝ} (hM : 0 < M) {B : ℕ} (hB : 0 < B) (h : q*B < M)
    (c j : ℕ) (hj : 0 < j) :
    ∃ N : ℕ, 0 < N ∧ ∀ s l : ℕ, N ≤ s → N*l ≤ s^2 →
      ∃ n : ℕ, j ≤ n ∧ B*n ≤ s ∧ c*n ≤ N*s ∧ l*j ≤ n*n ∧ q*s ≤ n*M := by
  have gap : 0 < M - q*B := sub_pos.mpr h
  obtain ⟨a,ha⟩ := exists_nat_gt (q*B / (M - q*B))
  let N := j * (2*B)^2 + j*B + a*B + c
  refine ⟨N, by unfold N; positivity, ?_⟩
  intro s l hs hl
  let n := s / B
  have nj : j ≤ n := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have na : a ≤ n := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have sn : s ≤ (n+1)*B := le_of_lt ((Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self n))
  refine ⟨n,nj,Nat.mul_div_le _ _,Nat.mul_le_mul (by omega) (Nat.div_le_self ..), ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < (2*B)^2 by positivity)
    calc
      _ = (j*(2*B)^2)*l := by ring
      _ ≤ N*l := Nat.mul_le_mul_right _ (by omega)
      _ ≤ s^2 := hl
      _ ≤ (2*n*B)^2 := Nat.pow_le_pow_left (sn.trans (Nat.mul_le_mul_right _ (by omega))) _
      _ = _ := by ring
  · by_cases hq : q < 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hq.le (by positivity)).trans (by positivity)
    have t := (div_lt_iff₀ gap).mp (ha.trans_le (show (a:ℝ) ≤ n by exact_mod_cast na))
    have u : (s:ℝ) ≤ (n+1)*B := by exact_mod_cast sn
    linarith only [t, mul_le_mul_of_nonneg_left u (not_lt.mp hq)]

theorem liftable [NeZero k] {q M : ℝ} (hM : 0 < M) {B : ℕ} (hB : 0 < B) (h : q*B < M)
    (hp : Plenty k q) :
    Lift.Liftable (supply k M) (demand k B) := by
  intro c _ j hj
  obtain ⟨N,hN,hr⟩ := rates hM hB h c j hj
  obtain ⟨S,_,hs,l,hl,z,hz,den,err⟩ := hp N hN
  obtain ⟨n,hj',hc,he,hd,hb⟩ := hr _ _ hs hl
  obtain ⟨u,hu,eq⟩ := pack (k:=k) S hc
  refine ⟨n,hj',fun x => z (u x), ?_, ⟨2^l, by positivity, ?_, ?_⟩, ?_⟩
  · apply Lift.error_rat
    intro x
    obtain ⟨_,⟨i,rfl⟩,b⟩ := (err (u x)).mono (Int.ofNat_le.mpr he)
    refine ⟨i,?_⟩
    simpa only [Pi.sub_apply,eq,sub_zero,PowBd,zpow_neg,zpow_natCast] using b
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hd
  · apply (Lift.whole_rat _).mpr
    intro x
    obtain ⟨i,e⟩ := den (u x)
    exact ⟨i, by
      rw [Pi.smul_apply, smul_eq_mul, ← e, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
      field_simp⟩
  · intro F hF _
    exact dominated hM _ ((hz.pre u hu).mono hb) F hF

end

theorem impossible [NeZero k] (F : TF (P k) ℚ) (hF : F.Modular) (e : F.dist = dist0)
    {q : ℝ} (hq : q < 2*k) (hp : Plenty k q) : False := by
  obtain ⟨C,hC⟩ := upper F e
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨r,hl,hr⟩ := exists_between (max_lt (show 0 < (2:ℝ)*k from by positivity) hq)
  obtain ⟨rpos,rq⟩ := max_lt_iff.mp hl
  have gap := mul_pos (sub_pos.mpr hr) log_two_pos
  obtain ⟨B,hB⟩ := exists_nat_gt (max 0 (C / (((2:ℝ)*k - r) * Real.log 2)))
  obtain ⟨bp,bc⟩ := max_lt_iff.mp hB
  replace bc := (div_lt_iff₀ gap).mp bc
  have mp : 0 < r*B := mul_pos rpos bp
  have comp := Ten.supplies_of_liftable (int_supply _) (nz_supply _) (int_demand B)
    (liftable mp (by exact_mod_cast bp) (mul_lt_mul_of_pos_right rq bp) hp)
  have hi := (hF.mono comp).trans (hC _ mp)
  rw [price_demand _ _ e, WithBot.coe_le_coe] at hi
  linarith only [hi, bc]

end Save

public theorem no_rail_saving {k : ℕ} (hk : 0 < k) (h : Allowed (@euclid k)) :
    ¬ RailSaving k := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨F,hF,e⟩ := (allowed_iff _).mp (GeomImpl.pull h Save.pos)
  rintro ⟨d,hd,hp⟩
  exact Save.impossible F hF e
    (mul_lt_mul_of_pos_right (sub_lt_self 2 hd) (by positivity)) hp

/-- The dimension induction reduces to producing rail savings
under the step-by-contradiction hypotheses. -/
public theorem dim_induction (h : ∀ k, Step k → RailSaving k) (n : ℕ) :
    HasFlat (EuclideanSpace ℝ (Fin n)) ℚ :=
  GeomImpl.all_flats exists_modular_bool
    (fun k s => no_rail_saving s.pos s.yes (h k s)) n

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
