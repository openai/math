module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Power

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
/-- Filtered multiplicative system of inks on a spectral ring R:
`all` means grade 0 contains everything. -/
structure FilterInk (R : Type) [CommRing R] [Spectra R] extends ScaleInk R where
  all : ∀ x, ink 0 x
  lower {m n : ℕ} : m ≤ n → ∀ {x}, ink n x → ink m x

variable {R : Type} [CommRing R] [Spectra R]

instance : CoeFun (FilterInk R) (fun _ => ℕ → Ink R) := ⟨fun g => g.ink⟩

lemma Ink.on_sub [Spectral R] (g : Ink R) {I J : Band} (h : I.sub J)
    {x} (hx : g (Gates.listen J x)) : g (Gates.listen I x) := by
  simpa only [listen_of_sub h] using g.listen hx I

lemma Ink.zsmul (g : Ink R) (n : ℤ) {x} (hx : g x) : g (n • x) := by
  rw [zsmul_eq_mul]
  exact g.intCast_mul hx n

/-- Listen on thin subintervals. This version works also for
properties other than ink. -/
lemma by_thin {p : Band → Prop} (I : Band) {h} (hh : 0 < h)
    (join : ∀ J L R : Band, J.sub I →
      L.a = J.a → L.b = R.a → R.b = J.b → p L → p R → p J)
    (piece : ∀ J : Band, J.sub I → Thin h J → p J) : p I := by
  have hp : 0 < h*I.a := mul_pos hh I.pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((I.b-I.a)/(h*I.a))
  suffices ∀ J : Band, J.sub I → J.b-J.a ≤ n*(h*I.a) → p J by
    exact this I ⟨le_rfl,le_rfl⟩ ((div_lt_iff₀ hp).mp hn).le
  clear hn
  induction n with
  | zero =>
    intro J _ hj
    simp only [Nat.cast_zero,zero_mul,sub_nonpos] at hj
    exact (J.lt.not_ge hj).elim
  | succ n ih =>
    intro J s hj
    have hm : J.a + h*I.a ≤ (1+h)*J.a := by
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left s.1 hh.le)
    by_cases e : J.b ≤ J.a + h*I.a
    · exact piece J s (e.trans hm)
    have lt := not_le.mp e
    let L : Band := ⟨J.a, J.a+h*I.a, J.pos, lt_add_of_pos_right _ hp⟩
    let R : Band := ⟨J.a+h*I.a, J.b, L.pos_b, lt⟩
    refine join J L R s rfl rfl rfl
      (piece L ⟨s.1,lt.le.trans s.2⟩ hm) (ih R ⟨s.1.trans L.lt.le,s.2⟩ ?_)
    dsimp only [R]
    rw [Nat.cast_succ,add_mul,one_mul] at hj
    linarith

lemma Ink.by_thin (g : Ink R) (I : Band) {h} (hh : 0 < h) {x}
    (piece : ∀ J : Band, J.sub I → Thin h J → g (Gates.listen J x)) :
    g (Gates.listen I x) := by
  refine Gates.by_thin I hh ?_ piece
  intro J L R _ a b c hl hr
  have e : Gates.listen J x = Gates.listen R x + Gates.listen L x := by
    simp only [listen_apply,a,b,c]
    abel
  rw [e]; exact g.add hr hl

namespace Token

/-- The gate for target order m outputs at scale `root m`. -/
def root (m : ℕ) := 10000000 * m

abbrev Active (s : ℕ) := 10000 ≤ s

def Paid (s : ℕ) := Active s ∧ s < 1000000

/-- Center band sI with a margin at either end. -/
def window (s : ℕ) (I : Band) : Band :=
  if hs : Active s then
    have p : (0 : ℝ) < s - 32 := sub_pos.mpr (by exact_mod_cast lt_of_lt_of_le (by decide) hs)
    ⟨(s-32)*I.a, (s+32)*I.b, mul_pos p I.pos,
      (mul_lt_mul_of_pos_left I.lt p).trans
        (mul_lt_mul_of_pos_right (by linarith) I.pos_b)⟩
  else I

lemma window_a {s} (hs : Active s) (I : Band) :
    (window s I).a = (s-32)*I.a := by simp [window,hs]

lemma window_b {s} (hs : Active s) (I : Band) :
    (window s I).b = (s+32)*I.b := by simp [window,hs]

lemma exists_window {s} (hs : Active s) (J : Band) :
    ∃ I, J.sub (window s I) := by
  have p : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (by decide) hs
  refine ⟨⟨J.a/s,J.b/s,div_pos J.pos p,div_lt_div_of_pos_right J.lt p⟩, ?_⟩
  rw [Band.sub,window_a hs,window_b hs]
  dsimp
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ p,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) J.pos.le
  · rw [← mul_div_assoc, le_div_iff₀ p,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) J.pos_b.le

lemma root_ge (m) : m ≤ root m := by unfold root; omega

lemma root_active {m} (hm : 0 < m) : Active (root m) := by
  unfold Active root; omega

/-- Token contract in test algebra, assuming `b^2 = b`. -/
structure Valid (m D : ℕ) (b : R) (z : ℕ → R) (y : R) : Prop where
  tag (g : FilterInk R) (I : Band)
    (hz : ∀ s, Paid s → g 1 (listen (window s I) ((D:R) * b + z s))) :
    g m (listen (window (root m) I) y)
  quiet (g : FilterInk R)
    (hz : ∀ s, Paid s → ∀ J, g 1 (listen J (z s))) (J) :
    g 1 (listen J (y - (D:R)^root m * b))

end Token
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
