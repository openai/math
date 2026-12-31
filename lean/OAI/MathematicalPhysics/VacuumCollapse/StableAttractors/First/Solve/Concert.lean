module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Rough
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveCamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Full linearization estimates and energy

From `Stage` (see Peak), bring the estimates together:

* Perturb the high-frequency defect energy estimate for `Tay.L` to
  the full linearization of the reduction; the perturbation on
  pure metric inputs gains regularity.
* Thus coercivity (`Loud`) at ordinary levels `s ≤ n−50`, after
  boosting the tests by a large multiple of the level-zero test.
* Also need the tests to be separating with a common regularizer;
  this too holds with sufficiently large boost (Margins).
* Thus `Stage.concert`: simultaneously good boost at all levels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget

@[expose] public section
noncomputable section

open Red
open scoped FastGear

variable {n m : ℕ} {v : Bool} {I : Set ℝ} {s t : ℝ}

variable {k : ℋ ℕ} {a : ℋ Anchor} {x y z : ℋ Cell} {p : ℋ Coat} {L : ℋ LiftOp}
  {f : ℋ Met} {e d : ℋ ℝ} {B : Bool}

/-! ## Linearization -/

lemma inputs (h : Ev (y.Allowed v e)) (l : Ev (Gear.Has k t y)) (c : m + 1 ≤ t) :
    Ev (Input m k v e y) := by
  evt [h, l]
  exact ⟨l.lower ¤[c], l.fst.lower c, h⟩

lemma reg_six {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {f : X 4 → E} (h : Gear.Has k 6 f) : COn 1 f {0}ᶜ :=
  fun x hx => (Tariff.c_two h ¤ x hx).of_le (by decide)

lemma Z_sub {k : ℕ} {u w : Vec} (h : Gear.Has k 6 u) (l : Gear.Has k 6 w) (g : Met) :
    Z g (u - w) = Z g u - Z g w := by
  funext x
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using!
    Z_lin (g := g) 1 (-1) (reg_six h x) (reg_six l x)

lemma C_sub {k : ℕ} {u w : Met} (h : Gear.Has k 6 u) (l : Gear.Has k 6 w) :
    C (u - w) = C u - C w := by
  funext x
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using!
    C_lin 1 (-1) (reg_six h x) (reg_six l x)

def gauge (c : Cell) := C c.g - c.a

lemma C_reg (hk : Ev (0 < k)) (h : Ev (Gear.Has k s f)) (lo : 7 ≤ s) :
    Ev (Gear.Has k 6 (C f)) :=
  ((C_bound hk (h.mono fun f => f.lower ¤[lo]) (Gear.big_norm h)).lower ¤[lo]).has

lemma gauge_reg (hk : Ev (0 < k)) (h : Ev (Gear.Has k 7 y)) : Ev (Gear.Has k 6 (gauge y)) := by
  evt [C_reg hk (h.mono fun g => g.fst) le_rfl, h] with a h
  exact a.sub (h.snd.snd.fst.lower ¤)

lemma gauge_sub (hk : Ev (0 < k)) (b : ℋ Met)
    (h : Ev (Gear.Has k 7 y)) (l : Ev (Gear.Has k 7 z)) :
    Ev (Z b (gauge (y - z)) = Z b (gauge y) - Z b (gauge z)) := by
  evt [gauge_reg hk h, gauge_reg hk l, h, l] with r s h l
  rw [← Z_sub r s]
  change Z _ (C (y.g - z.g) - (y.a - z.a)) = _
  rw [C_sub (h.fst.lower ¤) (l.fst.lower ¤), sub_sub_sub_comm]
  rfl

lemma Tariff.wrap (D : Tariff k s d) {b : ℋ Met} (h : Based k t b) (l : max 12 s + 2 ≤ t) :
    D.Cloth b :=
  ⟨h.lower ¤[l], layer_bound (h.bounded.lower l)⟩

namespace Camp

lemma bg (h : Camp n v k a x) : Based k (n + 1) a.g :=
  h.dock.based.lower ¤{fuel}

lemma entry21 (h : Camp n v k a x) (l : 21 ≤ n) :
    Ev (Entry (20 + 1) k v a x) :=
  (h.lower (by decide) l).entry

lemma gauge_split (h : Camp n v k a x) (w : Ev (Input 20 k v a.e y)) :
    Ev (Z a.g (gauge y) = Tay.L a.g x.g y.g - Z a.g y.a - dE x.g y.g) := by
  have lo := h.order
  evt [Tariff.basic (h.bg.lower ¤[lo]), Tariff.basic (h.base.lower ¤[lo]), w,
    C_reg h.pos (w.mono Input.higher) ¤] with a x w c
  rw [gauge, Z_sub c (w.has.snd.snd.fst.lower ¤), ← a.linear x
    (Tariff.regular w.higher ¤) w.allowed.1]
  abel

lemma gain (h : Camp n v k a x) (mlo : 20 ≤ m) (mhi : m + 1 ≤ n)
    (lo : 0 ≤ s) (hi : s ≤ m) (kind : Ev (y.β = 0) ∨ ∃ j : ℕ, s = j)
    (ok : Ev (y.Allowed v a.e))
    (hy : Ev (Gear.Has k (m + 1) y)) (b : Gear.O k (s + 1) y d) :
    Gear.O k (s + 0.01) (Tay.L a.g x.g y.g - Z a.g y.a - linT k v a x y) d := by
  suffices Gear.O k (s + 0.01) (dG x y + dcap a.ref x y) d by
    apply this.congr
    have i := inputs (m := 20) ok hy ¤[mlo]
    evt [i, h.gauge_split i, h.entry21 ¤[mlo, mhi]] with i g r
    unfold gauge at g
    rw [linT_eq r i, dT, show a.ref.g = a.g from rfl, g]
    abel
  have c := h.lower mlo ¤[mhi]
  refine Gear.Pace.add ?_ ((c.dcap_gain c.bound.snd.snd.snd.has c.stress
    (hy.mono fun a => a.fst.lower ¤[mlo])
    (hy.mono fun a => a.snd.snd.snd.lower ¤[mlo])
    lo hi b.snd.snd.snd b.fst).lower ¤)
  cases v
  · exact (c.room rfl).dG_gain mlo c.bound.snd.fst (h.gas.lower ¤[mhi])
      (hy.mono fun a => a.fst) (hy.mono fun a => a.snd.fst.lower ¤)
      lo hi kind b.fst (b.snd.fst.lower ¤)
  · exact (Gear.pace_zero b.nn).congr
      (c.allowed.mono fun g => (dbright_vac (g.2.noGas rfl) _).2.symm)

lemma push (h : Camp n v k a x) (mlo : 20 ≤ m) (mhi : m + 1 ≤ n)
    (ok : Ev (y.Allowed v a.e)) (b : Gear.Pace true B k (m + 1) y d) :
    Gear.Pace true B k (m - 1) (linT k v a x y) d := by
  refine b.upgrade fun _ b => ?_
  let D := Tariff.cold (k := k) (show 0 ≤ (m : ℝ) from ¤) b.nn
  have u : D.Wave true (-1 + 2) y.g := Tariff.wave (b.fst.lower ¤)
  have hi : max 12 (m : ℝ) + 2 ≤ n + 1 := ¤[mlo, mhi]
  have w := u.linear (D.wrap h.bg hi) (D.wrap h.base hi)
    (b.fst.has.mono fun f => Tariff.regular f ¤[mlo]) ¤ ¤ .high
  have z := h.bg.Z_bound ¤[mlo, mhi] ¤ ¤[mhi]
    (b.snd.snd.fst.has.mono fun a => a.lower ¤[mlo]) b.snd.snd.fst
  have g := h.gain mlo mhi ¤ le_rfl (.inr ⟨_, rfl⟩) ok b.has b
  exact (g.lower ¤).rhs ((w.lower ¤).sub (z.lower ¤))

lemma push' (h : Camp n v k a x) (mlo : 20 ≤ m) (mhi : m + 2 ≤ n)
    (ok : Ev (y.Allowed v a.e)) (b : Gear.Pace true B k (m + 2) y d) :
    Gear.Pace true B k m (linT k v a x y) d :=
  (h.push (m := m + 1) ¤[mlo] ¤[mhi] ok (b.lower ¤)).lower ¤

lemma dfilled (h : Camp n v k a x) (mlo : 20 ≤ m) (mhi : m + 1 ≤ n)
    (ok : Ev (y.Allowed v a.e)) (hy : Ev (Gear.Has k (m + 1) y))
    {j : ℕ} (lo : j ≤ m) (b : Gear.Pace true B k (j + 1) y d) :
    Gear.Pace true B k j (linFill k v a x y) d := by
  have c := h.lower mlo ¤[mhi]
  refine b.upgrade fun _ u => (c.dfilled_O c.stress (h.gas.lower ¤[mhi])
    (inputs ok hy le_rfl) lo (u.lower ¤) u.fst).congr ?_
  evt [h.entry21 ¤[mlo, mhi], inputs (m := 20) ok hy ¤[mlo]] with r i
  exact (linFill_eq r i).symm

end Camp

/-! ## Energy with the high multiplier (`edge`); then with low lift too -/

abbrev lead (k : ℕ) (p : Coat) (f : Met) : Cell := (High k p f, 0)
abbrev edge (k : ℕ) (v : Bool) (a : Anchor) (x : Cell) (p : Coat) (f : Met) :=
  linT k v a x (lead k p f)

lemma opLin_eq (k : ℕ) (v : Bool) (a : Anchor) (x : Cell) (p : Coat) (L : LiftOp) (f : Met) :
    opLin k v a x p L f = linT k v a x (route k p L f) := rfl

lemma opLin_split (k : ℕ) (v : Bool) (a : Anchor) (x : Cell) (p : Coat) (L : LiftOp) (f : Met) :
    opLin k v a x p L f = edge k v a x p f + linT k v a x (L f).cell :=
  map_add (linT k v a x) _ _

namespace Peak

lemma edge_gain (h : Peak n v I k a x p) (lo : 0 ≤ s) (hi : s + 50 ≤ n)
    (hf : Ev (Test k f)) (u : Gear.O k s f d) :
    Gear.O k (s + 0.01) (Tay.L a.g x.g (High k p f) - edge k v a x p f) d := by
  let m := n - 1
  let y : ℋ Cell := lead k p f
  have alt := h.altitude
  have m_eq : m + 1 = n := Nat.sub_add_cancel ¤[alt]
  have sm := hf.mono fun f => f 20
  have g : Gear.O k (s + 1) y d := (h.high_bound sm u).prod (Gear.pace_zero u.nn)
  have r := Gear.big_norm (hf.mono fun f => (f m).2)
  have i := ((h.high_bound sm r).prod (Gear.pace_zero (F := Cmd) r.nn)).has
  have w : Ev (y.Allowed v a.e) :=
    (h.high_sym sm).mono fun b => ⟨b, Cmd.Allowed.zero⟩
  apply (h.gain (m := m) ¤[m_eq, alt] ¤[m_eq] lo ¤[m_eq, hi]
    (.inl (Ev.all rfl)) w i g).congr
  evt []
  rw [show y.a = 0 from rfl, Z_nil, sub_zero]

/-- Coercivity modulo lower norm for the high multiplier. -/
lemma edge_leak (h : Peak n v I k a x p) (hs : s ∈ I) (hi : s + 50 ≤ n) (t : ℝ) :
    Leak k s t (fun f => p.hear k s 0 f (edge k v a x p f)) := by
  have lo := h.nn hs
  obtain ⟨η, pos, hg⟩ := h.toCrest.defect hs
    (h.bg.lower ¤[lo, hi]) (h.base.lower ¤[lo, hi])
  refine ⟨η, pos, ?_⟩
  intro f d hf hd u w
  let D := Tariff.cold (k := k) lo u.nn
  apply (hg d D
    (Tariff.layer_bound (h.bg.bounded.lower ¤[lo, hi]))
    (Tariff.layer_bound (h.met.lower ¤[lo, hi])) f hf hd
    (Tariff.wave (u.lower ¤))
    (u.squeeze w ¤)).adjust
  have g : Gear.o k (-s - 0.01) (p.lab s 0 f) d :=
    h.lab_O hs hf (u.squeeze w (show s - 0.01 < s from ¤)) ¤
  simp only [sq, ← map_sub]
  exact (pair_soft (h.edge_gain lo hi hf u) g ¤
    (hd.mono fun h => mul_pos h h)).congr (Ev.all (pairLin_comm ..))

lemma full_leak (h : Peak n v I k a x p) (hs : s ∈ I) (hi : s + 50 ≤ n)
    (l : Load n v k a.e L) :
    Leak k s 0 (fun f => p.hear k s 0 f (opLin k v a x p L f)) := by
  obtain ⟨η, pos, hg⟩ := h.edge_leak hs hi 0
  refine ⟨η, pos, fun f d hf hd u w => (hg f d hf hd u w).adjust ?_⟩
  have alt := h.altitude
  have e : n - 1 + 1 = n := Nat.sub_add_cancel ¤[alt]
  have g := h.push (m := n - 1) ¤[e, alt] e.le
    ((l f w.has).1.mono And.left) ((l.bound w).fst.lower ¤[e])
  have b : Gear.o k s (edge k v a x p f - opLin k v a x p L f) d := by
    apply (g.neg.lower ¤[hi]).congr
    evt []; rw [opLin_split, ← sub_sub, sub_self, zero_sub]
  simpa only [map_sub] using h.hear_soft (α := 0) hs hf u b hd

end Peak

/-! ## Simultaneous boost -/

open Filter

theorem Stage.coercive (h : Stage n v I k a x p L) (hs : s ∈ I) (hi : s + 50 ≤ n) :
    ∀ᶠ α in atTop, ∀ D : ℋ ℝ, Huge D →
      Ev (Loud k s (p.lab s α) (opLin k v a x p L) (1 / D)) :=
  h.climb hs id _ (Ev.all fun _ hf => hf)
    (h.full_leak hs hi h.low) h.strong0

theorem Stage.concertHuge (h : Stage n v I k a x p L) :
    ∃ α ≥ (0 : ℝ), ∃ R : ℋ (Met → Met), ∀ C : ℋ ℝ, Huge C →
      Ev (∀ s ∈ I, Tune k s (p.lab s α) R C ∧
        (s + 50 ≤ n → Loud k s (p.lab s α) (opLin k v a x p L) (1 / C))) := by
  obtain ⟨R, r⟩ := h.relay h.pos
  have e : ∀ᶠ α in atTop, ∀ s ∈ I, ∀ D : ℋ ℝ, Huge D →
      Ev (Tune k s (p.lab s α) R D ∧
        (s + 50 ≤ n → Loud k s (p.lab s α) (opLin k v a x p L) (1 / D))) := by
    refine (eventually_all_finite h.fin).mpr fun s hs => ?_
    have t := r s hs
    by_cases hi : s + 50 ≤ n
    · refine (t.and (h.coercive hs hi)).mono fun α a D d => ?_
      evt [a.1 D d, a.2 D d] with r l
      exact ⟨r, fun _ => l⟩
    · exact t.mono fun _ u _ d => (u _ d).mono fun r => ⟨r, fun a => (hi a).elim⟩
  obtain ⟨α, g, z⟩ := (e.and (eventually_ge_atTop 0)).exists
  exact ⟨α, z, R, fun D d => (Ev.forall_mem_finite h.fin).mpr fun s hs => g s hs D d⟩

/-- At one boost `α`, get separation on the whole list `I` with a
single regularizer `R`, and coercivity on the ordinary levels. -/
theorem Stage.concert (h : Stage n v I k a x p L) :
    ∃ α ≥ (0 : ℝ), ∃ R : ℋ (Met → Met), ∃ C > (0 : ℝ),
      Ev (∀ s ∈ I, Tune k s (p.lab s α) R C ∧
        (s + 50 ≤ n → Loud k s (p.lab s α) (opLin k v a x p L) (1 / C))) := by
  obtain ⟨α, z, R, g⟩ := h.concertHuge
  exact ⟨α, z, R, uniform_cost g⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
