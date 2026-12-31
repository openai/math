module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.RealInk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Equation

/-!
# Transfer to real-amount marker actors

Even though we constructed letters for rational amounts only, we get
real amounts at the transferred stage via varying letters. Use rational
approximations *linear* for coherent addition/splitting identities.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Binomial

open MPoly MvPolynomial Spec Word Filter Topology
noncomputable section

variable {T : Type} {R U : Type*} [CommRing R] [AddCommGroup U] [Module ℝ U]

/-- Charges for a marker system. -/
public structure Prices (U : Type*) [AddCommGroup U] [Module ℝ U] where
  up : (ℝ × (ℕ →₀ ℝ)) →ₗ[ℝ] U
  principal : K → U
  shift : ℕ → U

@[expose] public def Pinned (warm : T → Prop) (charge : T → U)
    (equations : Word T → Prop) (t : T) (u : U) : Prop :=
  warm t ∧ charge t = u ∧ ∃ i, warm i ∧ charge i = -u ∧
    equations (diff (mul (atom t) (atom i)) (int 1))

/-- Coverage of one marker system in a stage. -/
public structure Contact.Charged (c : Contact T) (prices : Prices U)
    (n : ℕ) (warm : T → Prop) (charge : T → U) (equations : Word T → Prop) :
    Prop where
  letter (l : Letter) (hl : l.support ≤ n) :
    warm (c.letter l) ∧ charge (c.letter l) = prices.up l.fee
  eqn (q : Word T) : c.Eqn n q → equations q
  scalar (a : K) (ha : IsIntegral ℤ a) (hn : a ≠ 0) (r : ℚ) (hr : 0 ≤ r) :
    Pinned warm charge equations (c.scalar a r) ((r:ℝ) • prices.principal a)
  marker (j : ℕ) (hj : j < n) (r : ℚ) (hr : 0 ≤ r) :
    Pinned warm charge equations (c.marker j r) ((r:ℝ) • prices.shift j)

lemma rounding :
    ∃ q : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ,
      Tendsto (fun n => (q n x : ℝ)) atTop (𝓝 x) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  choose f _ _ hf using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  refine ⟨fun n => b.constr ℚ (f · n), ?_⟩
  intro x
  have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; simpa only [Module.Basis.constr_basis] using hf i
  | zero => simp
  | add x y _ _ ih₁ ih₂ => simpa using ih₁.add ih₂
  | smul a x _ ih =>
    simp_rw [map_smul]
    rw [Rat.smul_def a x]
    simpa using ih.const_mul (a:ℝ)

structure Scroll (T : Type) (R U : Type*) [CommRing R]
    [AddCommGroup U] [Module ℝ U] where
  warm : ℕ → T → Prop
  charge : T → U
  equations : ℕ → Word T → Prop
  c : Contact T
  price : Prices U
  charged : ∀ᶠ n in atTop, c.Charged price n (warm n) charge (equations n)
  relay : Relay T R U
  valid : relay.Valid warm charge equations
  q : ℕ → ℝ →ₗ[ℚ] ℚ
  lim (x : ℝ) : Tendsto (fun n => (q n x : ℝ)) atTop (𝓝 x)

namespace Scroll
variable (s : Scroll T R U)

lemma pos {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, 0 < s.q n r :=
  ((s.lim r).eventually (lt_mem_nhds hr)).mono fun _ h => Rat.cast_pos (K := ℝ) |>.mp h

lemma nonneg {r : ℝ} (hr : 0 ≤ r) : ∀ᶠ n in atTop, 0 ≤ s.q n r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  exact (s.pos hr).mono fun _ h => h.le

lemma share (n : ℕ) (r : ℝ) (a : ℚ) :
    s.q n (r * a) = s.q n r * a := by
  rw [mul_comm r, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

def token (f : Film) (r : ℝ) (n : ℕ) : T :=
  s.c.letter (.code f (s.q n r))

def ink : RealInk R U where
  ok := s.relay.ok
  up a w := s.price.up (a,w)
  principal := s.price.principal
  shift := s.price.shift
  write f r := s.relay.act (s.token f r)

lemma ok (f : Film) {r : ℝ} (hr : 0 ≤ r) :
    s.relay.admitted (s.token f r) ∧
    s.ink.ok (s.ink.write f r) (r • s.ink.bill f) := by
  apply s.valid.cost (s.lim r)
  filter_upwards [s.charged, s.nonneg hr, eventually_ge_atTop (need f)] with n hc hr hn
  obtain ⟨hw,he⟩ := hc.letter (.code f (s.q n r)) hn
  refine ⟨hw, he.trans ?_⟩
  change _ = _ • s.price.up (rate f, widthVec f)
  rw [← map_smul]
  simp [Letter.fee, max_eq_left hr, Prod.smul_mk]

lemma eqn (q : Word (ℕ → T))
    (hv : ∀ t ∈ q.vars, s.relay.admitted t)
    (he : ∀ᶠ n in atTop, s.c.Eqn n (q.reletter (· n))) :
    q.eval s.relay.act = 0 :=
  s.valid.eq q hv ((s.charged.and he).mono fun _ ⟨h₁,h₂⟩ => h₁.eqn _ h₂)

lemma at_zero (f : Film) (hf : Integral f) : s.ink.write f 0 = 1 := by
  have hq := s.eqn (diff (atom (s.token f 0)) (int 1))
    (by simpa [vars_diff] using (s.ok f le_rfl).1)
  simp only [eval_diff_zero, Word.eval, Int.cast_one] at hq
  apply hq
  filter_upwards [eventually_ge_atTop (need f)] with n hn
  simp only [reletter_diff, reletter, token, map_zero]
  exact .at_zero _ hf hn

lemma zero (r : ℝ) (hr : 0 < r) : s.ink.write 0 r = 0 :=
  s.eqn (atom (s.token 0 r)) (by simpa using (s.ok 0 hr.le).1)
    ((s.pos hr).mono fun _ h => .zero _ h)

lemma twin (f : Film) (r : ℝ) (hr : 0 ≤ r)
    (p : Word (ℕ → T)) (hv : ∀ t ∈ p.vars, s.relay.admitted t)
    (e : ℕ → Edit)
    (he : ∀ᶠ n in atTop,
      (e n).Valid ∧ (e n).support ≤ n ∧
      s.c.sides (e n) = (atom (s.token f r n), p.reletter (· n))) :
    s.ink.Twin (s.ink.write f r) (p.eval s.relay.act) := by
  let corr := fun inv n => s.c.letter (.correction (e n) inv)
  have hc (i : Bool) : s.relay.admitted (corr i) ∧ s.ink.ok (s.relay.act (corr i)) 0 := by
    apply s.valid.constant
    filter_upwards [he,s.charged] with n hn h
    simpa [Letter.fee] using h.letter (.correction (e n) i) hn.2.1
  refine ⟨_, ⟨(hc false).2, s.relay.act (corr true), ?_, by rw [neg_zero]; exact (hc true).2⟩, ?_⟩
  · have h := s.eqn (diff (mul (atom (corr false)) (atom (corr true))) (int 1))
      (by simpa [vars_diff] using And.intro (hc false).1 (hc true).1)
      (he.mono fun _ h => .inv _ h.1 h.2.1)
    simpa [eval_diff_zero] using h
  · apply (eval_diff_zero s.relay.act
      (atom (s.token f r)) (mul p (atom (corr false)))).mp
    refine s.eqn _ ?_ ?_
    · simp only [vars_diff, Word.vars, List.forall_mem_append]
      exact ⟨by simpa using (s.ok f hr).1, hv, by simpa using (hc false).1⟩
    · filter_upwards [he] with n hn
      have h := Contact.Eqn.correction (c := s.c) (e n) hn.1 hn.2.1
      rw [hn.2.2] at h
      exact h

lemma one (r : ℝ) (hr : 0 ≤ r) : s.ink.Twin (s.ink.write 1 r) 1 := by
  simpa only [Word.eval, Int.cast_one] using s.twin 1 r hr
    (int 1) (by simp) (fun n => .one (s.q n r))
    ((s.nonneg hr).mono fun n h => ⟨h,n.zero_le,rfl⟩)

lemma product (f g : Film) (hf : Integral f) (hg : Integral g)
    (r : ℝ) (hr : 0 ≤ r) :
    s.ink.Twin (s.ink.write (f*g) r) (s.ink.write f r * s.ink.write g r) := by
  apply s.twin _ r hr (mul (atom (s.token f r)) (atom (s.token g r)))
    (by simpa using And.intro (s.ok f hr).1 (s.ok g hr).1)
    (fun n => .product f g (s.q n r))
  filter_upwards [s.nonneg hr, eventually_ge_atTop (max (need f) (need g))] with n h hn
  exact ⟨⟨hf,hg,h⟩,hn,rfl⟩

lemma both (f : Film) (hf : Integral f)
    (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    s.ink.Twin (s.ink.write f (r+t)) (s.ink.write f r * s.ink.write f t) := by
  apply s.twin _ _ (add_nonneg hr ht) (mul (atom (s.token f r)) (atom (s.token f t)))
    (by simpa using And.intro (s.ok f hr).1 (s.ok f ht).1)
    (fun n => .both f (s.q n r) (s.q n t))
  filter_upwards [s.nonneg hr, s.nonneg ht, eventually_ge_atTop (need f)] with n hr ht hn
  exact ⟨⟨hf,hr,ht⟩,hn,by simp only [token, map_add]; rfl⟩

lemma pinned (t : ℕ → T) (r : ℝ) (u : U)
    (ht : ∀ᶠ n in atTop,
      Pinned (s.warm n) s.charge (s.equations n) (t n) ((s.q n r : ℝ) • u)) :
    s.relay.admitted t ∧ s.ink.Pin (s.relay.act t) (r • u) := by
  obtain ⟨ha,ho⟩ := s.valid.cost (t := t) (u := u) (s.lim r)
    (ht.mono fun _ h => ⟨h.1,h.2.1⟩)
  let P (n : ℕ) (i : T) := s.warm n i ∧
    s.charge i = -((s.q n r : ℝ) • u) ∧
    s.equations n (diff (mul (atom (t n)) (atom i)) (int 1))
  have : Nonempty T := ⟨t 0⟩
  choose! i hi using show ∀ n, (∃ i, P n i) → ∃ i, P n i from fun _ h => h
  have he : ∀ᶠ n in atTop, P n (i n) :=
    ht.mono fun n h => hi n h.2.2
  obtain ⟨hia,hio⟩ := s.valid.cost (t := i) (u := -u) (s.lim r)
    (he.mono fun _ h => ⟨h.1, h.2.1.trans (smul_neg ..).symm⟩)
  refine ⟨ha,ho,_,?_,(smul_neg r u) ▸ hio⟩
  have h := s.valid.eq (diff (mul (atom t) (atom i)) (int 1))
    (by simpa [vars_diff] using And.intro ha hia)
    (he.mono fun _ h => h.2.2)
  simpa only [eval_diff_zero, Word.eval, Int.cast_one] using h

lemma pin {x y : R} {u : U} (hx : s.ink.Pin x u) (hy : s.ink.Twin y x) :
    s.ink.Pin y u := by
  obtain ⟨hxo,z,hxz,hzo⟩ := hx
  obtain ⟨a,⟨hao,b,hab,hbo⟩,rfl⟩ := hy
  refine ⟨?_, z*b, ?_, ?_⟩
  · simpa only [add_zero] using! s.valid.mul hxo hao
  · rw [mul_mul_mul_comm, hxz, hab, mul_one]
  · simpa only [neg_zero, add_zero] using! s.valid.mul hzo hbo

lemma scalar (a : K) (ha : IsIntegral ℤ a) (hn : a ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) :
    s.ink.Pin (s.ink.write (C a) r) (r • s.ink.principal a) := by
  let t n := s.c.scalar a (s.q n r)
  obtain ⟨ht,hp⟩ := s.pinned t r (s.price.principal a)
    ((s.charged.and (s.nonneg hr)).mono fun _ ⟨hc,h⟩ => hc.scalar a ha hn _ h)
  apply s.pin hp
  exact s.twin (C a) r hr (atom t) (by simpa using ht)
    (fun n => .scalar a (s.q n r))
    ((s.nonneg hr).mono fun n h => ⟨⟨ha,hn,h⟩,n.zero_le,rfl⟩)

lemma marker (j : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    s.ink.Pin (s.ink.write (X j) r) (r • s.ink.shift j) := by
  let t n := s.c.marker j (s.q n r)
  have he := (s.nonneg hr).and (eventually_gt_atTop j)
  obtain ⟨ht,hp⟩ := s.pinned t r (s.price.shift j)
    ((s.charged.and he).mono fun _ ⟨hc,h,hj⟩ => hc.marker j hj _ h)
  apply s.pin hp
  exact s.twin (X j) r hr (atom t) (by simpa using ht)
    (fun n => .marker j (s.q n r))
    (he.mono fun _ ⟨h,hj⟩ => ⟨h,hj,rfl⟩)

theorem realized : s.ink.Realized where
  write_at_zero := s.at_zero
  write_zero := s.zero
  write_one := s.one
  write_mul := s.product
  write_both := s.both
  scalar := s.scalar
  marker := s.marker
  limit f _ _ hr := (s.ok f hr).2
  split f g hf hg r hr d hd := by
    let t i n := s.c.letter (.tail f g (s.q n r) d i)
    have hn := (eventually_ge_atTop (need f)).and (eventually_ge_atTop (need g))
    have ht i : s.relay.admitted (t i) ∧
        s.ink.ok (s.relay.act (t i)) (r • s.ink.tail f g d) := by
      apply s.valid.cost (s.lim r)
      filter_upwards [s.charged, s.nonneg hr.le, hn] with n hc h hn
      obtain ⟨hw,he⟩ := hc.letter (.tail f g (s.q n r) d i) (max_le hn.1 hn.2)
      refine ⟨hw, he.trans ?_⟩
      simp [RealInk.tail, ink, Letter.fee, max_eq_left h,
        tailRate, ← map_smul, Prod.smul_mk, mul_smul]
    refine ⟨_, fun i => (ht i).2, ?_⟩
    let term (i : Fin (d+1)) :=
      mul (mul (atom (s.token f (r * front i))) (atom (s.token g (r * back i))))
        (atom (t i))
    let q := diff (atom (s.token (f+g) r)) (termsSum (List.ofFn term))
    have hv : ∀ t ∈ q.vars, s.relay.admitted t := by
      simp only [q, vars_diff, List.forall_mem_append]
      refine ⟨by simpa using (s.ok (f+g) hr.le).1, ?_⟩
      intro u hu
      obtain ⟨p,hp,hu⟩ := mem_vars_termsSum.mp hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      simp [term] at hu
      rcases hu with rfl | rfl | rfl
      · exact (s.ok f (mul_nonneg hr.le (Rat.cast_nonneg.mpr (front_nonneg i)))).1
      · exact (s.ok g (mul_nonneg hr.le (Rat.cast_nonneg.mpr (back_nonneg i)))).1
      · exact (ht i).1
    have he : ∀ᶠ n in atTop, s.c.Eqn n (q.reletter (· n)) := by
      filter_upwards [s.pos hr, hn] with n h hn
      simp only [q, reletter_diff, reletter_termsSum, List.map_ofFn,
        Function.comp_def, term, reletter, token, share]
      exact .split _ _ _ d hf hg h hd hn.1 hn.2
    simpa only [q, eval_diff_zero, Word.eval, eval_termsSum, List.map_ofFn,
      Function.comp_def, Fin.sum_ofFn, term] using! s.eqn q hv he

end Scroll

/-- Transfer to a real-amount marker system. -/
public theorem transfer
    {p : Relay T R U}
    {warm : ℕ → T → Prop} {charge : T → U} {equations : ℕ → Word T → Prop}
    (hp : p.Valid warm charge equations)
    (c : Contact T) (price : Prices U)
    (hc : ∀ᶠ n in atTop, c.Charged price n (warm n) charge (equations n)) :
    ∃ w : Film → ℝ → R, (RealInk.mk p.ok (fun a v => price.up (a,v))
      price.principal price.shift w).Realized := by
  obtain ⟨q,hq⟩ := rounding
  let s : Scroll T R U := ⟨_,_,_,c,price,hc,p,hp,q,hq⟩
  exact ⟨_,s.realized⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Binomial
