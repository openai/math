module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Loan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Till.Red

/-!
# Inverting a small disturbance
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Filter

variable {R : Type} [Ring R]

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer src κ}
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
  {P : ∀ i, ℝ → Set (V i)} {h : Gauge src P} {X : Type}
  [AddCommGroup X] [Module T.target.R X] {W : Window (h.ball T) X}
variable {F G : Module.End T.target.R X} {f g : ∀ i, Module.End (src i).R (V i)}
  {ρ c : ℕ → ℝ} {d e : HZ} {a : HR}

private theorem tail (r : Receipts src P)
    (hh : ∀ᶠ i in uf.f, Expense (src i) (P i) (P i) (f i) (ρ i) (c i))
    (hc : Negligible N (uf.cls c))
    (hl : ∀ᶠ i in uf.f, 4 * ρ i ≤ d.rep i)
    (he : Den e) (eq : uf.cls (fun i => d.rep i ^ (i+1)) = e)
    {v x} (hx : W.Rep 1 v x) :
    T.lin (fun i => f i ^ (i+1)) v ∈ (h.ball T).b e.intReal := by
  let l := fun i => ρ i ^ (i+1)
  have hn : Negligible N (uf.cls (fun i => ((i+1:ℕ):ℝ)*c i)) := by
    rw [show uf.cls (fun i => ((i+1:ℕ):ℝ)*c i) = (N+1)*uf.cls c by unfold N; ultra; simp]
    exact (moderate_self.add moderate_one).mul_negligible hc
  refine h.b_map h (l := l) (hh.mono fun _ e => one_le_pow₀ e.one_le)
    (expense_small hn ((hh.and r).mono fun _ e => e.1.pow e.2 _))
    topCut_ge he.one_le qp_one ?_ ?_
  · have hq : topCut ≤ Q.intReal :=
      (one_mul topCut ▸ ((Q_space qp_one).lt (zero_le_one.trans den_Q.one_le)).le)
    have hp : 0 ≤ uf.cls l := by
      ultra; exact hh.mono fun _ e => pow_nonneg (zero_le_one.trans e.one_le) _
    refine (mul_le_mul_of_nonneg_left hq hp).trans ?_
    rw [← eq, one_mul]
    unfold Q l
    ultra
    filter_upwards [hh, hl] with i hh hi
    simp only [q, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    have := hh.one_le
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · have := hx.mem Den.one
    rwa [intReal_one, one_mul] at this

private theorem approx (en : uf.cls (fun i => d.rep i ^ (i+1)) = e)
    (eq : ∀ᶠ i in uf.f, g i * (d.rep i - f i) = (d.rep i : Module.End (src i).R (V i)) ^ (i+1) - f i ^ (i+1))
    (v : T.Obj V) :
    T.hz V e v - T.lin g (T.hz V d v - T.lin f v) = T.lin (fun i => f i ^ (i+1)) v := by
  apply T.ext
  filter_upwards [T.eventually eq, T.rep_hz en v, T.rep_hz d.cls_rep v, T.rep_lin f v,
    T.rep_lin (fun i => f i ^ (i+1)) v, T.rep_sub (T.hz V d v) (T.lin f v),
    T.rep_lin g (T.hz V d v - T.lin f v), T.rep_sub (T.hz V e v)
      (T.lin g (T.hz V d v - T.lin f v))]
    with ω eq he hd hf hp hs hg ht
  rw [ht, hg, hs, he, hd, hf, hp, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
  rw [← Int.cast_pow] at eq
  exact LinearMap.congr_fun eq.symm (T.rep v ω)

private theorem select {A : ℕ → Type} [∀ i, Nonempty (A i)] {p : ∀ i, A i → Prop}
    (h : ∀ᶠ i in uf.f, ∃ x, p i x) : ∃ x : ∀ i, A i, ∀ᶠ i in uf.f, p i (x i) := by
  classical
  refine ⟨fun i => if h : ∃ x, p i x then h.choose else Classical.ofNonempty, ?_⟩
  filter_upwards [h] with i hi
  simpa only [dite_eq_left hi] using hi.choose_spec

theorem SignalRed.left_inv (hF : SignalRed W F) :
    ∃ G : Module.End T.target.R X, Loan W W G 1 ∧ G*(1-F) = 1 := by
  obtain ⟨a, ha, hF⟩ := hF
  obtain ⟨f, d, hf⟩ := hF.pledged
  obtain ⟨ρ, c, hr, hc, hh⟩ := hf.expense
  have hd := hf.dyad.den
  have hl : ∀ᶠ i in uf.f, 4 * ρ i ≤ d.rep i := by
    have hx : a * d.intReal ≺ₙ d.intReal := by
      simpa using ha.mul_leO .rfl (zero_lt_one.trans_le hd.one_le).ne'
    have he := (((limited_ofNat 4).mul_ltO (hr.trans_lt hx)).lt (zero_le_one.trans hd.one_le)).le
    ultra at he
    exact he
  let e := uf.cls fun i => d.rep i ^ i
  have he : Dyad e := Dyad.pow (by rw [d.cls_rep]; exact hf.dyad) moderate_self
  have hex : ∀ᶠ i in uf.f, ∃ g : Module.End (src i).R (V i),
      Expense (src i) (P i) (P i) g (16*(d.rep i : ℝ)^i) (i*c i) ∧
      g * (d.rep i - f i) = (d.rep i : Module.End (src i).R (V i)) ^ (i+1) - f i ^ (i+1) := by
    filter_upwards [hh, hl, hf.left] with i hh hi h using hh.telescope h _ hi _
  obtain ⟨g,hg⟩ := select hex
  have dg : Dilation src P P g e 1 := by
    refine ⟨qp_one, hf.left, hf.left, he, _, _, ?_, ?_, hg.mono fun _ h => h.1⟩
    · rw [show uf.cls (fun i => 16 * (d.rep i : ℝ)^i) = 16*e.intReal by unfold e; ultra; simp, one_mul]
      exact (limited_ofNat _).mul_leO .rfl
    · rw [show uf.cls (fun i => i*c i) = N*uf.cls c by unfold N; ultra; simp]
      exact moderate_self.mul_negligible hc
  refine ⟨dg.map.scaled W W, dg.pledge.loan, ?_⟩
  apply LinearMap.ext; intro x
  obtain ⟨v, hv⟩ := W.exists_rep 1 x
  have shift {d} (hd : Den d) : W.Rep d (T.hz V d v) x :=
    by simpa using! hv.mul_left hd Den.one
  have hv' := dg.pledge.rep (W' := W) hd ((shift hd).sub (hf.first hv))
  have de := he.den.mul hd
  symm
  apply ((shift de).eq_iff hv' de).mpr
  have en : uf.cls (fun i => d.rep i ^ (i+1)) = e*d := by unfold e; ultra; simp [pow_succ]
  rw [approx en (hg.mono fun _ h => h.2)]
  exact tail hf.left hh hc hl de en hv

theorem Receipts.till (r : Receipts src P) (W : Window (h.ball T) X) :
    Till (fun F => Loan W W F 1) (SignalRed W) where
  zero := SignalRed.zero r
  one := Loan.one r
  neg := Loan.neg
  add := Loan.add
  mul hf hg := by simpa using! hf.comp hg
  sub := fun ⟨_, h, hf⟩ => hf.mono h.le qp_one
  rm := fun ⟨_, h, hf⟩ hg => ⟨_, h, by simpa using! hf.comp hg⟩
  mr := fun hf ⟨_, h, hg⟩ => ⟨_, h, by simpa using! hf.comp hg⟩
  addred := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    rcases leO_total a b with h | h
    · exact ⟨_, hb, (hf.mono h hg.qp).add hg⟩
    · exact ⟨_, ha, hf.add (hg.mono h hf.qp)⟩
  left_inv := SignalRed.left_inv

theorem Loan.isUnit_one_add (hF : Loan W W F a) (ha : a ≺ₙ (1 : HR)) : IsUnit (1+F) :=
  (hF.left.till W).unit_plus ⟨_, ha, hF⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
