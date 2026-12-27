module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Arena

/-!
# Sweep formula for two points, and finiteness

For scores `s` and `t` at points a distance `d > 0` apart, `phi_pair` gives
`d log(exp(s/d) + exp(t/d))`. At distance zero the value is `max s t`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open BSD.H BSD.Flat _root_.Filter Filter Topology
open Real (exp log)

namespace Fock
variable (F : Fock)

abbrev Slice (j : ℕ) := {x : F.X // F.deg x = j}

variable {F}

/-- A wire produces arbitrary pair sweep trace. -/
theorem restrict_wire {b : Box Point} {u v : b.I → F.M} {p q : Point} {j}
    (lu : b.fmt.Local p u) (lv : b.fmt.Local q v) (gv : ∀ i, F.Gr j (v i)) :
    (b.tensor fun i => F.τ (u i * v i)) ≤ Ten.wire ℚ p q (F.Slice j) := by
  refine ⟨⟨fun x i => u i F.high x.1.1 * v i x.2.1 F.vac,?_⟩,?_⟩
  · apply Format.Sep.mul <;> apply Format.Local.sep
    · intro a c e
      dsimp
      rw [lu e.2,e.1.1 rfl]
    · intro a c e
      dsimp
      rw [lv e.2,e.1.2 rfl]
  funext i
  change ∑ᶠ x : F.Slice j × F.Slice j, (Ten.wire ℚ p q _).val x *
    (u i F.high x.1.1 * v i x.2.1 F.vac) = F.τ _
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,τ_apply,Matrix.mul_apply]
  simp only [Ten.wire_val,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,_root_.ite_true]
  conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype (fun y => F.deg y = j)]
  symm
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro x _
  apply mul_eq_zero_of_right
  by_contra e
  exact x.property (by simpa [F.deg_vac] using (gv i).raises e)

/-- A wire itself as a pair sweep. -/
theorem sweep_wire (f : F.Full) (p q : Point) {j} (hj : j ≤ F.n) :
    ∃ (b : Box Point), ∃ u, Sweep F b {p,q} u F.n ((F.n-j : ℕ)*p.2 + j*q.2) ∧
      (b.tensor fun i => F.τ (u i)) = Ten.wire ℚ p q (F.Slice j) := by
  let b := (Ten.wire ℚ p q (F.Slice j)).toBox
  choose u gu e using f.row
  choose v gv d using f.col
  have su : Sweep F b {p,q} (fun i => u i.1.1) (F.n-j) ((F.n-j : ℕ)*p.2) := by
    apply Sweep.port (by simp)
    · intro x y h; dsimp; rw [h.1 rfl]
    · intro i; simpa only [i.1.2] using gu i.1.1
  have sv : Sweep F b {p,q} (fun i => v i.2.1) j (j*q.2) := by
    apply Sweep.port (by simp)
    · intro x y h; dsimp; rw [h.2 rfl]
    · intro i; simpa only [i.2.2] using gv i.2.1
  have := su.mul sv
  rw [Nat.sub_add_cancel hj] at this
  refine ⟨_,_,this, congrArg b.tensor (show _ = (Ten.wire ℚ p q (F.Slice j)).val from ?_)⟩
  funext i
  simp [Ten.wire_val,τ_apply,Matrix.mul_apply,e,d]
  have eq : i.1 = i.2 ↔ i.2.1 = i.1.1 := Subtype.ext_iff.trans eq_comm
  simp only [eq]

variable (F)

/-- Slice upper limit. -/
def Limit (j : ℕ) (p q : Point) (s : ℝ) : Prop :=
  Nonempty (F.Slice j) →
    dist p.1 q.1 * log (Nat.card (F.Slice j)) + ((F.n-j : ℕ)*p.2 + j*q.2) ≤ F.n * s

end Fock

theorem Arena.bound_pair_iff (T : Arena) (p q : Point) (s : ℝ) :
    T.Bound {p,q} s ↔ ∀ h j, j ≤ (T.sys h).n → (T.sys h).Limit j p q s := by
  constructor
  · intro hs h j hj hne
    obtain ⟨b,u,g,e⟩ := Fock.sweep_wire (T.sys_full h) p q hj
    have := hs.le g zero_lt_one
    rwa [e,TF.wire,price_dist,WithBot.coe_le_coe,le_sub_iff_add_le] at this
  intro hs h x r hr
  apply (div_le_iff₀' (T.sys_pos h)).mpr
  have swept := x.swept.mono (B:={p} ∪ {q}) (by intro i hi; simpa using hi)
  obtain ⟨u,a,k,v,j,w,su,sv,e,degs,sum⟩ := swept.split
  have uval := su.of_single
  have vval := sv.of_single
  have l : x.tensor ≤ Ten.wire ℚ p q ((T.sys h).Slice j) := by
    unfold Test.tensor
    simp only [e]
    exact Fock.restrict_wire uval.2 vval.2 sv.grade
  have g := (T.price_triv hr).monotone l
  have nz : x.tensor.NZ := x.nz
  rw [← (T.price hr).coe_real nz] at g
  have ne : Nonempty ((T.sys h).Slice j) :=
    (Ten.wire_nz_iff p q _).mp ((T.price hr).ne_bot_iff _ |>.mp
      (ne_bot_of_le_ne_bot WithBot.coe_ne_bot g))
  rw [TF.wire,price_dist,WithBot.coe_le_coe] at g
  rw [sum,uval.1,vval.1,show a = (T.sys h).n - j by omega]
  exact (add_le_add g le_rfl).trans (hs h j (by omega) ne)

/-- Two-point formula. -/
def logistic (p q : Point) : ℝ :=
  let d := dist p.1 q.1
  if 0 < d then d * log (exp (p.2/d) + exp (q.2/d)) else max p.2 q.2

namespace Fock
variable (F : Fock) {p q : Point}

private def packet (p q : Point) (j : ℕ) : ℝ :=
  Nat.card (F.Slice j) * exp ((((F.n-j : ℕ):ℝ)*p.2+j*q.2) / dist p.1 q.1)

private theorem limit_iff (hd : 0 < dist p.1 q.1) (s j) :
    F.Limit j p q s ↔ F.packet p q j ≤ exp (F.n*s/dist p.1 q.1) := by
  unfold Limit packet
  rcases isEmpty_or_nonempty (F.Slice j) with e|e
  · exact iff_of_true (fun h => isEmptyElim h.some) (by
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_mul]; positivity)
  rw [imp_iff_right e, ← Real.log_le_log_iff (by
    have : 0 < Nat.card (F.Slice j) := Nat.card_pos
    positivity) (Real.exp_pos _),
    Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp, le_div_iff₀' hd,mul_add,mul_div_cancel₀ _ hd.ne']

private def splitDeg : (Σ j : Fin (F.n+1), F.Slice j.val) ≃ F.X where
  toFun x := x.2
  invFun x := ⟨⟨_,Nat.lt_succ_of_le (F.deg_le x)⟩,x,rfl⟩
  left_inv := by rintro ⟨⟨_,_⟩,x,e⟩; dsimp at e; subst_vars; rfl
  right_inv _ := rfl

private theorem packet_sum (hd : 0 < dist p.1 q.1) :
    ∑ j : Fin (F.n+1), F.packet p q j.val =
      exp (F.n * logistic p q / dist p.1 q.1) := by
  unfold logistic
  dsimp only
  rw [_root_.ite_eq_left hd,mul_div_assoc,mul_div_cancel_left₀ _ hd.ne',Real.exp_nat_mul,
    Real.exp_log (by positivity), add_comm (exp _) _, ← F.character,
    ← Equiv.sum_comp F.splitDeg, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change F.packet p q j.val = ∑ x : F.Slice j.val, _ ^ F.deg x * _ ^ (F.n-F.deg x)
  simp only [show ∀ x : F.Slice j.val, F.deg x = j.val from fun x => x.2,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [packet,Nat.card_eq_fintype_card,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add]
  ring_nf

theorem limit_logistic (p q : Point) {j} (hj : j ≤ F.n) :
    F.Limit j p q (logistic p q) := by
  rcases (dist_nonneg (x:=p.1) (y:=q.1)).eq_or_lt with e|hd
  · intro
    unfold logistic
    rw [← e,zero_mul,zero_add]
    dsimp
    rw [_root_.ite_eq_right (lt_irrefl _)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ q.2) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right p.2 _) (Nat.cast_nonneg _))).trans ?_
    rw [← add_mul,← Nat.cast_add,Nat.sub_add_cancel hj]
  rw [F.limit_iff hd, ← F.packet_sum hd]
  have nn : ∀ j, 0 ≤ F.packet p q j := fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have he := Finset.single_le_sum (f:=fun j : Fin (F.n+1) => F.packet p q j.val)
    (fun _ _ => nn _) (Finset.mem_univ ⟨j,by omega⟩)
  exact he

theorem lower_logistic (hd : 0 < dist p.1 q.1) {s}
    (g : ∀ j, j ≤ F.n → F.Limit j p q s) :
    F.n * logistic p q ≤ dist p.1 q.1 * log (F.n+1) + F.n*s := by
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin (F.n+1)) _ =>
    (F.limit_iff hd _ _).mp (g j.val (by omega)))
  rwa [F.packet_sum hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_exp,div_le_iff₀' hd,
    mul_add,mul_div_cancel₀ _ hd.ne'] at l

end Fock


theorem log_ratio {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => log (a*x+b) / x) atTop (𝓝 0) := by
  have p : Tendsto (fun x => a*x+b) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_id.const_mul_atTop ha)
  have g : Tendsto (fun x => log (a*x+b)/(a*x+b) * (a+b/x)) atTop (𝓝 0) := by
    simpa only [zero_mul] using!
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp p).mul
        (tendsto_const_nhds (x:=a) |>.add (tendsto_const_nhds (x:=b) |>.div_atTop tendsto_id))
  apply g.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),p.eventually (eventually_gt_atTop 0)]
    with x hx hx'
  field_simp

namespace Arena
variable (T : Arena)

theorem bound_pair (p q) : T.Bound {p,q} (logistic p q) :=
  (T.bound_pair_iff ..).mpr fun _ _ => (T.sys _).limit_logistic p q

theorem sys_atTop : Tendsto (fun h => ((T.sys h).n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun h => (T.sys_size h).le) tendsto_id)

/-- Squeeze a constant bound modulo log. -/
theorem pass {x y a : ℝ} (ha : 0 < a) (b c : ℝ)
    (h : ∀ᶠ h in atTop, (T.sys h).n * x ≤ c * log (a * (T.sys h).n+b) + (T.sys h).n * y) :
    x ≤ y := by
  have g : Tendsto (fun h => c * (log (a * (T.sys h).n+b) / (T.sys h).n) + y)
      atTop (𝓝 y) := by
    simpa only [mul_zero,zero_add] using!
      ((((log_ratio ha b).comp T.sys_atTop).const_mul c).add_const y)
  apply ge_of_tendsto g
  filter_upwards [h] with k hk
  rw [← mul_div_assoc, div_add' _ _ _ (T.sys_pos k).ne', le_div_iff₀' (T.sys_pos k)]
  rwa [mul_comm y]

theorem Bound.pair {T : Arena} {p q s} (hs : T.Bound {p,q} s) : logistic p q ≤ s := by
  by_cases hd : 0 < dist p.1 q.1
  · apply T.pass zero_lt_one 1 (dist p.1 q.1)
    exact .of_forall fun h => by
      rw [one_mul]
      exact (T.sys h).lower_logistic hd ((T.bound_pair_iff ..).mp hs h)
  simp only [logistic,_root_.ite_eq_right hd]
  exact max_le (hs.point (by simp)) (hs.point (by simp))

theorem bound_exists (A) : ∃ s, T.Bound A s := by
  suffices ∃ s, T.Bound (insert 0 A) s by
    obtain ⟨s,h⟩ := this
    exact ⟨s,h.mono (Finset.subset_insert ..)⟩
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨_, (T.bound_pair 0 0).mono (by simp)⟩
  | @insert p A _ ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨_, h.combine (T.bound_pair p 0) zero_lt_one zero_lt_one ?_⟩
    intro q hq
    by_cases e : q = p
    · subst q; exact ⟨0,by simp,p,by simp,by simp⟩
    exact ⟨q,by simpa [e] using hq,0,by simp,by simp⟩

/-- The sweep functional on nonempty configurations. -/
def phi (A : Finset Point) := sInf {s | T.Bound A s}

variable {A B C : Finset Point}

theorem bound_phi (A) : T.Bound A (T.phi A) :=
  fun {_} x {_} hr => le_csInf (T.bound_exists A) fun _ hs => hs x hr

theorem phi_le (ha : A.Nonempty) {s} (hs : T.Bound A s) : T.phi A ≤ s := by
  obtain ⟨p,hp⟩ := ha
  exact csInf_le (s:={s | T.Bound A s}) ⟨p.2,fun _ h => Bound.point h hp⟩ hs

@[simp] theorem phi_pair (p q) : T.phi {p,q} = logistic p q :=
  le_antisymm (T.phi_le (by simp) (T.bound_pair p q)) (T.bound_phi _).pair

@[simp] theorem phi_single (p) : T.phi {p} = p.2 := by
  simpa [logistic] using T.phi_pair p p

theorem phi_mono (ha : A.Nonempty) (h : A ⊆ B) : T.phi A ≤ T.phi B :=
  T.phi_le ha ((T.bound_phi B).mono h)

theorem phi_combine (A B) (hc : C.Nonempty) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ p ∈ C, ∃ u ∈ A, ∃ v ∈ B, p.1 = a • u.1 + b • v.1 ∧
      p.2 ≤ a * u.2 + b * v.2) :
    T.phi C ≤ a*T.phi A+b*T.phi B :=
  T.phi_le hc ((T.bound_phi A).combine (T.bound_phi B) ha hb hs)

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
