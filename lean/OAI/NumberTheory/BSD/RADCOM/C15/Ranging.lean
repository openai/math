module
public import OAI.NumberTheory.BSD.RADCOM.C15.PrimeTest
public import OAI.NumberTheory.BSD.RADCOM.C15.Found
import OAI.NumberTheory.BSD.RADCOM.C15.ExcludedPrime
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Ranging for rational labels

Supply of prime-field tests, available uniformly for all shortenings
of the cheap key cuts. Any root supporting all final cuts is rational.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet Coh LitMult OAI.NumberTheory.HeckeWeil.AR Filter

variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a}

/-- Primes excluding a column. -/
def Avoids (q : Nat.Primes) (α : Option KB) : Prop :=
  ∀ v : Abs (some q), UnitDen v α ∧ v.abs (brkt (column α) (column α ^ q.val)) = 1

lemma frequently_avoids {α} (h : ¬ RationalLabel α) : ∃ᶠ q in cofinite, Avoids q α := by
  cases α with
  | none => exact False.elim (h trivial)
  | some x =>
    have hx : x ∉ Set.range (algebraMap ℚ KB) := by
      rintro ⟨r,rfl⟩
      exact h ⟨r,by simp⟩
    refine ((C15.frequently_excluded hx).and_eventually (cofinite_unitDen (some x))).mono ?_
    intro q hq v
    refine ⟨hq.2 v,?_⟩
    obtain ⟨σ,e⟩ := v.isEmb
    rw [e]
    simpa only [brkt,Pi.pow_apply,column_some_true,column_some_false,one_mul,mul_one,one_pow]
      using (hq.1 σ).2

lemma Session.Catch.excludes
    [W.Zonal] [BackAPI] [M.Action] [M.Transfer] [M.Alignment] [Arithmetic]
    {s : Session M} {d : Coord} {n w : ℚ} {z P U}
    (c : s.Catch d n z P U) (hn : 10 ≤ n) (hp : z.OK P w)
    (wide : 6*((s.q.val+1)*n) < w) (ne : U ≠ ⊥)
    {α} (avo : Avoids s.q α) :
    ¬ U ≤ (M.test z P d α 2).ker := by
  intro h
  have np : 0 < n := by linarith
  have qn := s.scale np.le
  have ell := hp.allows_ell (E := T.E) (by norm_num)
    (Post.OK.room d (by norm_num) (by linarith : 3*2 < w)) α
  have phi := s.allows_phi d np hp (by linarith)
  have twins := s.twins hp d (by positivity) wide
  have die : s.bar (z.court P) U ⊓ s.ker (z.court P) (s.phi d n z) = ⊥ := by
    apply le_bot_iff.mp
    rw [← twins.joint]
    refine le_inf ?_ ?_ <;>
      exact s.shoot (twins.allows _)
        (fun v => Coord.against_exclude (z.sound d _) hn (avo v).1 (avo v).2 s.small _)
        (inf_le_left.trans (s.bar_le ..))
        (.cons ((s.dies_bar ell h).mono inf_le_left) (.single ⟨phi,inf_le_right⟩))
  rw [Session.Catch, die, show W.bmass ⊥ = 0 by simp] at c
  have pu : 0 < len U := by simpa using strictMono_len (bot_lt_iff_ne_bot.mpr ne)
  exact (mul_pos (by norm_num : (0:ℝ) < 0.0001)
    (mul_pos pu s.pos)).not_ge c

namespace Found
variable {v : W.Place} {R : ℝ} {c : ℚ} {f k x y : Post a}
    (b : M.Found v R c f k x y)

abbrev courtF (N : ℕ) := f.deck c (b.mF N)
abbrev courtK (N : ℕ) := k.deck c (b.mK N)

def Located (d : Coord) (α : Option KB) : Prop :=
  ∀ {N}, b.n₀ ≤ N → b.final N ≤ (M.test f (b.courtF N).shape d α 2).ker

lemma n_pos : 0 < b.n₀ := lt_of_lt_of_le (by decide) b.pos

lemma ten : (10:ℚ) ≤ b.n₀ := by
  exact_mod_cast (le_trans (by decide : 10 ≤ _) b.pos)

lemma twenty : (20:ℚ) < b.n₀ := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 20 < _) b.pos)

lemma okF {N} (h : b.n₀ ≤ N) : f.OK (b.courtF N).shape (b.mF N) :=
  f.ok_ray c (by exact_mod_cast (b.final_cheap h).pos)

lemma twentyF {N} (h : b.n₀ ≤ N) : (20:ℚ) < b.mF N :=
  b.twenty.trans_le (by exact_mod_cast h.trans (b.final_cheap h).lower)

lemma okK {N} (h : b.n₀ ≤ N) : k.OK (b.courtK N).shape (b.mK N) :=
  k.ok_ray c (by exact_mod_cast (b.key_cheap h).pos)

/-- A cut aligned to all final cuts. -/
def Bond (P : HMat ℕ) (U : W.G.Back.Cut) : Prop :=
  ∀ {N}, b.n₀ ≤ N → M.Align k f P (b.courtF N).shape U (b.final N) 1

/-- A cut aligned up to N. -/
def Clear (N : ℕ) (z : Post a) (P : HMat ℕ) (w : ℚ) (U : W.G.Back.Cut) : Prop :=
  ∀ {n : ℕ}, b.n₀ ≤ n → n ≤ N → (n : ℚ) ≤ w →
    M.Align z x P ((n : ℚ) • x.ray c) U (b.low n) (n / 100000) ∧
    M.Align z y P ((n : ℚ) • y.ray c) U (b.high n) (n / 100000)

lemma bond_key {N} (h : b.n₀ ≤ N) : b.Bond (b.courtK N).shape (b.key N) :=
  fun h' => b.key_final h h'

lemma clear_key (N : ℕ) : b.Clear N k (b.courtK N).shape (b.mK N) (b.key N) :=
  fun h g _ => ⟨b.key_low h g,b.key_high h g⟩

lemma clear_final (N : ℕ) : b.Clear N f (b.courtF N).shape (b.mF N) (b.final N) :=
  fun h g _ => ⟨b.final_low h g,b.final_high h g⟩

variable [W.Zonal]

/-- The session catches all clear cuts up to width. -/
def Supplies (s : Session M) : Prop :=
  ∀ d {N z P w U}, z.OK P w → b.Clear N z P w U →
    s.q.val * b.n₀ ≤ N → s.q.val * (b.n₀ : ℚ) ≤ w →
      s.Catch d b.n₀ z P U

def Ranging (ρ : ℝ) (q : Nat.Primes) : Prop :=
  ∃ s : Session M, s.q = q ∧ s.h = ρ * logPrime q ∧ b.Supplies s

variable [M.Alignment]

section
variable {b} {N : ℕ} {z : Post a} {P : HMat ℕ} {w e : ℚ}
  {U : W.G.Back.Cut} {m : LitMult T.E}

lemma Bond.step (bond : b.Bond P U) (hz : k.OK P w) (he : 0 ≤ e)
    (hw : 2+e < w) (hm : Adm (e • k.sq) m) :
    b.Bond (P - e • k.sq) ((M.short k.fr P (e • k.sq) m).map U) := by
  intro N h
  have t := b.twentyF h
  exact (bond h).short hz (b.okF h) (by norm_num) he (by linarith) (by linarith) hm

lemma Clear.step (cl : b.Clear N z P w U) (hz : z.OK P w) (he : 0 ≤ e)
    (hm : Adm (e • z.sq) m) :
    b.Clear N z (P - e • z.sq) (w-e) ((M.short z.fr P (e • z.sq) m).map U) := by
  intro n h g hw
  have np : 0 < (n:ℚ) := by exact_mod_cast b.n_pos.trans_le h
  obtain ⟨a,a'⟩ := cl h g (by linarith)
  exact ⟨a.short hz (x.ok_ray c np) (by positivity) he (by linarith) (by linarith) hm,
    a'.short hz (y.ok_ray c np) (by positivity) he (by linarith) (by linarith) hm⟩

/-- Without a candidate, tests preserve rank on bonded cuts. -/
lemma Bond.disjoint [BackAPI] (bond : b.Bond P U) (hz : k.OK P w)
    {d : Coord} {α} (no : ¬ b.Located d α)
    (he : 0 ≤ e) (hw : 10 + d.deg * e < w) :
    U ⊓ (M.test k P d α e).ker = ⊥ := by
  by_contra ne
  apply no
  intro N h
  have g := bond h
  have g' : M.Align k f P (b.courtF N).shape (U ⊓ (M.test k P d α e).ker) (b.final N) 1 :=
    ⟨g.apart, inf_le_left.trans g.le, g.right, (mul_le_mul' inf_le_left le_rfl).trans g.kill⟩
  simpa using g'.force ne inf_le_right hz (b.okF h) zero_lt_one he
    (by linarith) (by linarith only [b.twentyF h])
end

variable [BackAPI] [M.Action] [M.Transfer] [Arithmetic]

lemma exists_ranging [M.Laws] [M.Energy] [BackLocal]
    (xy : x.Apart y) (cmp : M.Comparable v R c x y) :
    ∃ ρ > 0, ∀ᶠ q in cofinite, b.Ranging ρ q := by
  obtain ⟨ρ,pos,le,ev⟩ := cmp b.n₀ b.n_pos
  refine ⟨ρ,pos,?_⟩
  filter_upwards [ev,T.E.eventually_good] with q hit good
  let s : Session M := ⟨q, _, good, mul_pos pos (logPrime_pos _),
    mul_le_mul_of_nonneg_right le (logPrime_pos _).le⟩
  refine ⟨s,rfl,rfl,?_⟩
  intro d N z P w U oz cl hN hw
  have hi : b.n₀ ≤ s.q.val * b.n₀ :=
    Nat.le_mul_of_pos_left _ s.q.prop.pos
  have ax := b.lo_adm le_rfl
  have ay := b.hi_adm hi
  have n : 1 ≤ (b.n₀ : ℚ) := by exact_mod_cast b.n_pos
  have low := (cl le_rfl (hi.trans hN) ((s.scale (zero_le_one.trans n)).trans hw)).1
  have high := (cl hi hN (by rwa [Nat.cast_mul])).2
  rw [Nat.cast_mul] at high ay
  exact s.catch_of_align n xy ax ay (hit _ _ ax ay d) oz hw low high

lemma rational {ρ} (ev : ∀ᶠ q in cofinite, b.Ranging ρ q)
    {d α} (loc : b.Located d α) : RationalLabel α := by
  by_contra h
  obtain ⟨_,avo,s,rfl,_,sp⟩ := ((frequently_avoids h).and_eventually ev).exists
  obtain ⟨N,hN⟩ := exists_nat_gt (6*((s.q.val+1)*(b.n₀:ℚ)))
  have qn : s.q.val * b.n₀ ≤ N := by
    have : s.q.val * (b.n₀:ℚ) ≤ N := by linarith only [b.ten,s.scale (n := b.n₀) (by positivity),hN]
    exact_mod_cast this
  have hn := (Nat.le_mul_of_pos_left _ s.q.prop.pos).trans qn
  have final := b.final_cheap hn
  have wide := hN.trans_le (Nat.cast_le.mpr final.lower)
  exact (sp d (b.okF hn) (b.clear_final N) qn (by exact_mod_cast qn.trans final.lower)).excludes
    b.ten (b.okF hn) wide final.ne_bot avo (loc hn)

lemma finish {ρ} (ev : ∀ᶠ q in cofinite, b.Ranging ρ q)
    (loc : ∀ d, ∃ α, b.Located d α) : M.SupportedAt f R c := by
  choose α ha using loc
  refine ⟨α,fun d => b.rational ev (ha d),?_⟩
  filter_upwards [eventually_ge_atTop b.n₀] with N h
  have fin := b.final_cheap h
  exact ⟨_,fin.lower,fin.upper,_,fin.toRegular,fin.ne_bot,fin.cost,fun d => ha d h⟩

end Found
end OAI.NumberTheory.BSD.RADCOM.Mix
