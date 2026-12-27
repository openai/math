module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tuning

/-!
# Quiet projection criterion

Frequencies along one axis in a prism. On nonnegative frequencies,
“all projections on bounded strictly positive bands vanish mod an
ideal” is multiplicatively closed (for projection-stable ideals).
With appropriate ideals (MuteScale), the criterion gains precision
on taking a p-th power (starting with ≥ 1 digit of precision).

Only test bands bounded and bounded away from zero; no assertion
of vanishing for an unbounded tail.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped RealInnerProductSpace
namespace BSD.H.Prism

variable {A : Type} [CommRing A] (F : Prism A)
variable {a b c : ℝ} {x y : A}

section Lower

variable (P : Page) (d : Plane)

/-- Frequency lower bound in one direction, on one page. -/
def Lower (a : ℝ) (x : A) : Prop :=
  ∀ b, b < a → b ≠ 0 → F.proj P (.cut d b) x = 0

variable {F P d}

namespace Lower

theorem mono (h : F.Lower P d a x) (le : b ≤ a) : F.Lower P d b x :=
  fun _ lt => h _ (lt.trans_le le)

theorem zero : F.Lower P d a 0 := fun _ _ _ => map_zero _

theorem one : F.Lower P d 0 1 := by
  intro b lt hb
  exact F.proj_one_eq_zero (by simp [Cell.mem_cut hb, lt.le]) P


theorem add (h : F.Lower P d a x) (k : F.Lower P d a y) :
    F.Lower P d a (x+y) := by
  intro b lt hb
  rw [map_add, h b lt hb, k b lt hb, add_zero]

theorem neg (h : F.Lower P d a x) : F.Lower P d a (-x) := by
  intro b lt hb
  rw [map_neg, h b lt hb, neg_zero]

theorem sub (h : F.Lower P d a x) (k : F.Lower P d a y) :
    F.Lower P d a (x-y) :=
  (sub_eq_add_neg x y).symm ▸ h.add k.neg

theorem proj (h : F.Lower P d a x) (U : Cell) :
    F.Lower P d a (F.proj P U x) := by
  intro b lt hb
  rw [proj_proj, inf_comm, ← proj_proj, h b lt hb, map_zero]

theorem full (h : F.Lower P d a x) (lt : b < a) (hb : b ≠ 0) :
    F.proj P (.cut (-d) (-b)) x = x := by
  simpa [h b lt hb] using F.proj_cut_add P x d hb

theorem transfer (h : F.Lower P d a x) {Q : Page} {d' : Plane}
    (e : P.place (-d) = Q.place (-d')) : F.Lower Q d' a x := by
  intro b lt hb
  have k := F.proj_absorb e (-b) x
  rw [h.full lt hb] at k
  exact (add_eq_right.mp (by simpa only [k] using F.proj_cut_add Q x d' hb))


private theorem gap {a b : ℝ} (h : a < b) : ∃ c, a < c ∧ c < b ∧ c ≠ 0 := by
  obtain ⟨c,hc,j⟩ := exists_between h
  by_cases e : c = 0
  · subst c
    obtain ⟨d,hd,k⟩ := exists_between j
    exact ⟨d,hc.trans hd,k,hd.ne'⟩
  · exact ⟨c,hc,j,e⟩

theorem mul (h : F.Lower P d a x) (k : F.Lower P d b y) :
    F.Lower P d (a+b) (x*y) := by
  intro c lt hc
  obtain ⟨u,hu,ha,h0⟩ := gap (show c-b<a by linarith)
  obtain ⟨v,hv,hb,k0⟩ := gap (show c-u<b by linarith)
  by_contra hn
  obtain ⟨q,hq,r,hr,hqr⟩ := F.mul_support (h.full ha h0) (k.full hb k0) hn
  rw [Cell.mem_cut (neg_ne_zero.mpr h0), inner_neg_left] at hq
  rw [Cell.mem_cut (neg_ne_zero.mpr k0), inner_neg_left] at hr
  rw [Cell.mem_cut hc, inner_add_right] at hqr
  linarith

theorem mul_zero (h : F.Lower P d 0 x) (k : F.Lower P d 0 y) :
    F.Lower P d 0 (x*y) := (h.mul k).mono (by simp)

theorem pow (h : F.Lower P d a x) (n : ℕ) :
    F.Lower P d (n*a) (x^n) := by
  induction n with
  | zero => simpa using (one (F := F) (P := P) (d := d))
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h


theorem mul_error {x' y'}
    (h : F.Lower P d a (x-x')) (k : F.Lower P d a (y-y'))
    (hx : F.Lower P d 0 x) (hy : F.Lower P d 0 y') :
    F.Lower P d a (x*y - x'*y') := by
  rw [show x*y - x'*y' = x*(y-y') + (x-x')*y' by ring]
  exact ((hx.mul k).mono (by simp)).add ((h.mul hy).mono (by simp))

theorem pow_error (h : F.Lower P d a (x-y)) (hx : F.Lower P d 0 x)
    (hy : F.Lower P d 0 y) (n : ℕ) :
    F.Lower P d a (x^n - y^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact .zero
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul_error h ((hx.pow n).mono (by simp)) hy

end Lower

theorem upper_cut (ha : a ≠ 0) : F.Lower P (-d) (-a) (F.proj P (.cut d a) x) := by
  intro b lt hb
  apply F.proj_disjoint
  rw [Cell.disjoint_iff]
  intro q h k
  rw [Cell.mem_cut hb, inner_neg_left] at h
  rw [Cell.mem_cut ha] at k
  linarith

theorem lower_sub_cut (ha : a ≠ 0) :
    F.Lower P d a (x - F.proj P (.cut d a) x) := by
  rw [sub_eq_iff_eq_add'.mpr (F.proj_cut_add P x d ha).symm]
  simpa using (upper_cut (F := F) (P := P) (d := -d) (x := x) (neg_ne_zero.mpr ha))
end Lower


variable (e : Axis)

abbrev NoMinus (x : A) := F.Lower default (Base.plane e) 0 x

def Mute (I : Ideal A) (x : A) : Prop :=
  ∀ B : Band, F.proj default (B.cell e) x ∈ I

theorem lower_page (P : Page) :
    F.Lower default (Base.plane e) a x ↔ F.Lower P (Base.plane e) a x := by
  simp only [Lower, F.proj_cut_base default P]

theorem mute_page (P : Page) (I : Ideal A) (x : A) :
    F.Mute e I x ↔ ∀ B : Band, F.proj P (B.cell e) x ∈ I := by
  simp only [Mute, Band.cell, F.proj_band default P]

def Stable (I : Ideal A) : Prop :=
  ∀ ⦃x⦄, x ∈ I → ∀ P U, F.proj P U x ∈ I

variable {F e} {I : Ideal A}

theorem Lower.horiz_proj (h : F.Lower default (Base.plane e) a x) (P : Page) (U : Cell) :
    F.Lower default (Base.plane e) a (F.proj P U x) :=
  (F.lower_page e P).mpr (((F.lower_page e P).mp h).proj U)

def nonnegative (F : Prism A) (e : Axis) : Subring A where
  carrier := _root_.Set.ofPred (F.NoMinus e)
  zero_mem' := Lower.zero
  one_mem' := Lower.one
  add_mem' := Lower.add
  neg_mem' := Lower.neg
  mul_mem' := Lower.mul_zero


theorem proj_cell (P : Page) (B : Band) :
    F.proj P (B.cell e) x =
      F.proj P (.cut (Base.plane e) B.b) x - F.proj P (.cut (Base.plane e) B.a) x := by
  have h := congrArg (F.proj P (.cut (Base.plane e) B.b))
    (F.proj_cut_add P x (Base.plane e) B.pos.ne')
  rw [map_add, proj_proj, proj_proj, inf_eq_right.mpr _, inf_comm] at h
  · exact (sub_eq_iff_eq_add'.mpr h.symm).symm
  · intro q hq
    exact (Cell.mem_cut B.pos_b.ne').mpr (((Cell.mem_cut B.pos.ne').mp hq).trans B.lt)

namespace Mute

theorem proj (h : F.Mute e I x) (s : F.Stable I) (P : Page) (U : Cell) :
    F.Mute e I (F.proj P U x) := by
  rw [mute_page F e P] at *
  intro B
  rw [proj_proj, inf_comm, ← proj_proj]
  exact s (h B) P U

theorem zero : F.Mute e I 0 := by intro B; simp

theorem one : F.Mute e I 1 := by intro B; rw [F.proj_one_eq_zero (B.zero_notMem_cell e)]; simp

theorem add (h : F.Mute e I x) (k : F.Mute e I y) : F.Mute e I (x+y) := by
  intro B; rw [map_add]; exact I.add_mem (h B) (k B)

theorem neg (h : F.Mute e I x) : F.Mute e I (-x) := by
  intro B; rw [map_neg]; exact I.neg_mem (h B)

theorem mono {J : Ideal A} (h : F.Mute e I x) (le : I ≤ J) : F.Mute e J x :=
  fun B => le (h B)


private theorem vanish (s : F.Stable I) (B : Band)
    (ha : a < B.a) (hc : B.b < c) {z : A}
    (h : F.Lower default (Base.plane e) c (x-y))
    (k : F.Lower default (-Base.plane e) (-a) z)
    (g : y-z ∈ I) :
    F.proj default (B.cell e) x ∈ I := by
  have h₁ := F.proj_zero_mono (show B.cell e ≤ .cut (Base.plane e) B.b from inf_le_right)
    (h _ hc B.pos_b.ne')
  rw [map_sub, sub_eq_zero] at h₁
  have h₂ := F.proj_zero_mono (show B.cell e ≤ .cut (-Base.plane e) (-B.a) from inf_le_left)
    (k _ (neg_lt_neg ha) (by simpa using B.pos.ne'))
  rw [h₁, ← sub_zero (F.proj _ _ y), ← h₂, ← map_sub]
  exact s g _ _

private theorem cuts (h : F.Mute e I x) (ha : 0 < a) (hc : a < c) :
    F.proj default (.cut (Base.plane e) c) x - F.proj default (.cut (Base.plane e) a) x ∈ I :=
  (proj_cell (F := F) (e := e) (x := x) default ⟨a,c,ha,hc⟩) ▸ h _


theorem mul (h : F.Mute e I x) (k : F.Mute e I y) (s : F.Stable I)
    (hx : F.NoMinus e x) (hy : F.NoMinus e y) :
    F.Mute e I (x*y) := by
  intro B
  obtain ⟨c,hc⟩ := exists_gt B.b
  have hc0 := (B.pos_b.trans hc).ne'
  obtain ⟨a,ha0,ha⟩ := exists_between (half_pos B.pos)
  have lt : a < c := by linarith [B.lt]
  refine vanish s B (a := a+a) (by linarith) hc
    ((lower_sub_cut hc0).mul_error (lower_sub_cut hc0) hx (hy.proj _))
    ((upper_cut (x := x) ha0.ne').mul (upper_cut (x := y) ha0.ne') |>.mono (by linarith))
    ?_
  exact (Ideal.Quotient.eq.mp (by
    rw [map_mul, map_mul, Ideal.Quotient.eq.mpr (h.cuts ha0 lt),
      Ideal.Quotient.eq.mpr (k.cuts ha0 lt)]))


theorem gain {J : Ideal A} (h : F.Mute e I x) (s : F.Stable J)
    (hx : F.NoMinus e x)
    (n : ℕ) (r : ∀ x y, x-y ∈ I → x^n-y^n ∈ J) :
    F.Mute e J (x^n) := by
  rcases n with _ | n
  · rw [pow_zero]; exact one
  intro B
  obtain ⟨c,hc⟩ := exists_gt B.b
  have hc0 := (B.pos_b.trans hc).ne'
  have hn : (1:ℝ) ≤ (n.succ : ℕ) := by exact_mod_cast Nat.succ_pos _
  have hn0 := zero_lt_one.trans_le hn
  obtain ⟨a,ha0,ha⟩ := exists_between (div_pos B.pos hn0)
  have b := (lt_div_iff₀' hn0).mp ha
  have lt := lt_of_le_of_lt (le_mul_of_one_le_left ha0.le hn)
    (b.trans (B.lt.trans hc))
  refine vanish s B b hc
    ((lower_sub_cut hc0).pow_error hx (hx.proj _) _)
    ?_
    (r _ _ (h.cuts ha0 lt))
  rw [← mul_neg]
  exact (upper_cut ha0.ne').pow _

end Mute


variable (F e)
variable {D : Type*} (p : Nat.Primes) (J : ℕ → Ideal A)

structure MuteScale : Prop where
  stable : ∀ k, F.Stable (J k)
  anti : Antitone J
  zero : J 0 = ⊤
  step : ∀ k (x : A), (p : ℕ) * x ∈ J (k+1) ↔ x ∈ J k
  thin : ∀ k, J 1 ≤ J k ⊔ Ideal.span {(p : A)}

variable {F e p J}

theorem MuteScale.pow (s : F.MuteScale p J) {k : ℕ} (hk : k ≠ 0)
    (x y : A) (h : x-y ∈ J k) :
    x^(p : ℕ) - y^(p : ℕ) ∈ J (k+1) := by
  let z := x-y
  have h₁ : (p : ℕ) * z ∈ J (k+1) := (s.step k z).mpr h
  have h₂ : z^2 ∈ J (k+1) := by
    obtain ⟨u,hu,v,hv,g⟩ := Submodule.mem_sup.mp
      (s.thin (k+1) (s.anti (Nat.pos_of_ne_zero hk) h))
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [show z^2 = (u + (p : A) * w) * z by rw [g, sq], add_mul, mul_right_comm (p : A)]
    exact (J _).add_mem ((J _).mul_mem_right _ hu) ((J _).mul_mem_right _ h₁)
  rw [show x = z+y by simp [z], add_pow_prime_eq p.prop,
    add_right_comm, add_sub_cancel_right]
  exact (J _).add_mem ((J _).mem_of_dvd (pow_dvd_pow z p.prop.two_le) h₂)
    ((J _).mul_mem_right _ ((J _).mul_mem_right _ h₁))


def MuteScale.tuning (s : F.MuteScale p J) (e : Axis)
    (f : (D → ℤ) →+* A) (h : ∀ x, F.NoMinus e (f x)) :
    Tuning p D where
  ring k := {
    carrier := {x | F.Mute e (J k) (f x)}
    zero_mem' := by simp only [_root_.Set.mem_ofPred_eq, map_zero]; exact .zero
    one_mem' := by simp only [_root_.Set.mem_ofPred_eq, map_one]; exact .one
    add_mem' := by
      simp only [_root_.Set.mem_ofPred_eq, map_add]
      exact fun hx hy => Mute.add hx hy
    neg_mem' := by
      simp only [_root_.Set.mem_ofPred_eq, map_neg]
      exact fun hx => Mute.neg hx
    mul_mem' := by
      simp only [_root_.Set.mem_ofPred_eq, map_mul]
      exact fun hx hy => hx.mul hy (s.stable k) (h _) (h _)
  }
  anti := fun _ _ le _ hx => Mute.mono hx (s.anti le)
  zero := by
    refine top_unique (fun _ _ _ => ?_)
    simp [s.zero]
  shift x k := by
    change F.Mute e (J (k+1)) (f ((p : ℕ) * x)) ↔ F.Mute e (J k) (f x)
    simp only [Mute, ← nsmul_eq_mul, map_nsmul]
    exact forall_congr' fun _ => (by rw [nsmul_eq_mul, s.step])
  gain x k hk hx := by
    change F.Mute e (J (k+1)) (f (x^(p : ℕ)))
    rw [map_pow]
    exact Mute.gain hx (s.stable _) (h _) _ (s.pow hk)




theorem Stable.of_le (s : F.Stable I) {P : Page} {U V : Cell}
    (h : F.proj P V x ∈ I) (le : U ≤ V) : F.proj P U x ∈ I := by
  simpa only [proj_proj, inf_eq_left.mpr le] using s h P U

theorem Mute.of_shells (s : F.Stable I) (P : Page)
    {r : ℝ} (hr : 1 < r) (ha : 0 < a)
    (h : ∀ n : ℤ, F.proj P ((Cell.band e a (r*a)).dilate (r^n)) x ∈ I) :
    F.Mute e I x := by
  have hr0 := zero_lt_one.trans hr
  let b (n : ℤ) := r^n * a
  have pos n : 0 < b n := mul_pos (zpow_pos hr0 n) ha
  let f n := Ideal.Quotient.mk I (F.proj P (.cut (Base.plane e) (b n)) x)
  have step : Function.Periodic f 1 := by
    intro n
    apply Ideal.Quotient.eq.mpr
    have lt : b n < b (n+1) := by
      unfold b; rw [zpow_add_one₀ hr0.ne']
      exact mul_lt_mul_of_pos_right
        (lt_mul_of_one_lt_right (zpow_pos hr0 n) hr) ha
    have hn := h n
    rw [Cell.dilate_band (zpow_pos hr0 n), ← mul_assoc, ← zpow_add_one₀ hr0.ne'] at hn
    exact proj_cell (F := F) (x := x) (e := e) P ⟨_,_,pos n, lt⟩ ▸ hn
  rw [mute_page F e P]
  intro B
  obtain ⟨m,hm,-⟩ := exists_mem_Ico_zpow (div_pos B.pos ha) hr
  obtain ⟨n,-,hn⟩ := exists_mem_Ico_zpow (div_pos B.pos_b ha) hr
  have hlo : b m ≤ B.a := (le_div_iff₀ ha).mp hm
  have hhi : B.b < b (n+1) := (div_lt_iff₀ ha).mp hn
  let S : Band := ⟨b m,b (n+1),pos m,hlo.trans_lt (B.lt.trans hhi)⟩
  have le : B.cell e ≤ S.cell e := by
    intro q hq
    change q ∈ B.cell e at hq
    change q ∈ S.cell e
    rw [Band.mem_cell] at hq ⊢
    exact ⟨hlo.trans_lt hq.1,hq.2.trans hhi⟩
  apply s.of_le _ le
  rw [proj_cell]
  apply Ideal.Quotient.eq.mp
  have all i : f i = f 0 := by simpa using step.int_mul i 0
  exact (all (n+1)).trans (all m).symm

end BSD.H.Prism

end OAI.NumberTheory.BirchSwinnertonDyer
