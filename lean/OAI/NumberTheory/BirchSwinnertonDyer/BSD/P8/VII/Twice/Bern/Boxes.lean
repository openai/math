module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern.Bernstein
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Forms

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern

def mass (q : Quartic) : ℤ := q.foldr (fun m z => |m.c| + z) 0

@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (m : Term) (q : Quartic) :
    mass (m :: q) = |m.c| + mass q := rfl

theorem mass_S : mass surfaceForm ≤ 352 := by decide
theorem mass_δ (i : Fin 4) : mass (deltaForm i) ≤ 352 := by fin_cases i <;> decide

theorem Tracks.value {w : W} {k : Fin 4 → ℤ} {x : Fin 4 → ℝ}
    (hk : ∀ i, Tracks w (diag 1) 256 (k i) (x i)) (q : Quartic) :
    Tracks w (diag 4) (mass q * 256^4) (value q k) (value q x) := by
  induction q with
  | nil => simp; exact .zero
  | cons m q ih =>
    rw [mass_cons, add_mul, value_cons, value_cons, Int.cast_id]
    apply Tracks.add _ ih
    rw [show |m.c| * 256^4 = |m.c| * 256 * 256 * 256 * 256 by ring]
    exact ((((hk m.i).intMul m.c).mul (hk m.j)).mul (hk m.k)).mul (hk m.l)

structure Band where
  a : ℤ
  b : ℤ

def Holds (u : Band) (x : ℝ) : Prop :=
  -32 ≤ u.a ∧ u.b ≤ 32 ∧ (u.a : ℝ) ≤ x ∧ x ≤ u.b

namespace Band

def mid (u : Band) := (u.a + u.b) / 2
def lo (u : Band) : Band := ⟨u.a, u.mid⟩
def hi (u : Band) : Band := ⟨u.mid, u.b⟩

end Band

variable {u : Band} {x : ℝ}

theorem Holds.le (h : Holds u x) : u.a ≤ u.b := by
  exact_mod_cast h.2.2.1.trans h.2.2.2

theorem Holds.split (h : Holds u x) : Holds u.lo x ∨ Holds u.hi x := by
  rcases le_total x (u.mid : ℝ) with e|e
  · have : u.mid ≤ u.b := by unfold Band.mid; have := h.le; omega
    exact .inl ⟨h.1, this.trans h.2.1, h.2.2.1, e⟩
  · have : u.a ≤ u.mid := by unfold Band.mid; have := h.le; omega
    exact .inr ⟨h.1.trans this, h.2.1, e, h.2.2.2⟩

def Blend (u : Band) (w x : ℝ) : Prop :=
  u.a * (1-w) + u.b * w = x ∧ |u.a| + |u.b| ≤ 64

theorem Holds.blend (h : Holds u x) : ∃ w ∈ Set.Icc (0 : ℝ) 1, Blend u w x := by
  have m : |u.a| + |u.b| ≤ 64 := add_le_add
    (abs_le.mpr ⟨h.1, h.le.trans h.2.1⟩) (abs_le.mpr ⟨h.1.trans h.le, h.2.1⟩)
  rcases eq_or_lt_of_le h.2.2.1 with e|e
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [e], m⟩
  have pos : 0 < (u.b : ℝ) - u.a := sub_pos.mpr (e.trans_le h.2.2.2)
  refine ⟨(x - u.a) / (u.b - u.a : ℝ), ⟨div_nonneg (sub_nonneg.mpr e.le) pos.le,
    (div_le_one pos).mpr (sub_le_sub_right h.2.2.2 _)⟩, ?_, m⟩
  field_simp
  ring

inductive Axis
  | i
  | j
  | k

namespace Axis

def d : Axis → Tri
  | i => (1,0,0)
  | j => (0,1,0)
  | k => (0,0,1)

def get (w : W) : Axis → ℝ
  | i => w.1
  | j => w.2.1
  | k => w.2.2

def pack (t : Axis) (u : Band) : ℤ := u.a + u.b * B ^ idx t.d

theorem tracks (t : Axis) (w : W) (u : Band) :
    Tracks w t.d (|u.a| + |u.b|) (t.pack u)
      (u.a * (1 - t.get w) + u.b * t.get w) := by
  have h₀ : weight w t.d 0 = 1 - t.get w := by
    cases t <;> simp [weight, d, fac, get]
  have h₁ : weight w t.d t.d = t.get w := by
    cases t <;> simp [weight, d, fac, get]
  simpa only [pack, h₀, h₁, show idx 0 = 0 from rfl, pow_zero, mul_one] using
    (Tracks.single (w := w) 0 (show 0 ≤ t.d from ⟨by simp, by simp, by simp⟩) u.a).add
      (Tracks.single _ le_rfl u.b)

def next : Axis → Axis
  | i => j
  | j => k
  | k => i

def unit (t : Axis) : ℤ := t.pack ⟨1,1⟩

def encode (t : Axis) (u : Band) : ℤ :=
  t.pack u * t.next.unit * t.next.next.unit

theorem unit_tracks (t : Axis) (w : W) : Tracks w t.d 2 t.unit 1 := by
  simpa [unit] using t.tracks w ⟨1,1⟩

theorem encode_tracks (t : Axis) (w : W) (h : Blend u (t.get w) x) :
    Tracks w (diag 1) 256 (t.encode u) x := by
  have p := ((t.tracks w u).mono h.2).mul (t.next.unit_tracks w) |>.mul
    (t.next.next.unit_tracks w)
  rw [mul_one, mul_one, h.1,
    show t.d + t.next.d + t.next.next.d = diag 1 by cases t <;> rfl] at p
  exact p

end Axis

open Axis

def fixed : ℤ := i.encode ⟨32,32⟩

theorem fixed_tracks (w : W) : Tracks w (diag 1) 256 fixed 32 :=
  i.encode_tracks w ⟨by push_cast; ring, by decide⟩

def frame {α : Type} (n : Fin 4) (c x y z : α) : Fin 4 → α :=
  match n.val with
  | 0 => ![c,x,y,z]
  | 1 => ![x,c,y,z]
  | 2 => ![x,y,c,z]
  | _ => ![x,y,z,c]

def pack (n : Fin 4) (u v t : Band) : Fin 4 → ℤ :=
  frame n fixed (i.encode u) (j.encode v) (k.encode t)

theorem pack_tracks (n : Fin 4) {u v t : Band} {x y z : ℝ}
    (hx : Holds u x) (hy : Holds v y) (hz : Holds t z) :
    ∃ w, Inside w ∧ ∀ l, Tracks w (diag 1) 256 (pack n u v t l) (frame n 32 x y z l) := by
  obtain ⟨a, ha, ax⟩ := hx.blend
  obtain ⟨b, hb, by'⟩ := hy.blend
  obtain ⟨c, hc, cz⟩ := hz.blend
  let w : W := (a,b,c)
  refine ⟨w, ⟨ha,hb,hc⟩, fun l => ?_⟩
  have sx := i.encode_tracks w ax
  have sy := j.encode_tracks w by'
  have sz := k.encode_tracks w cz
  have sf := fixed_tracks w
  fin_cases n <;> fin_cases l <;> assumption

inductive Test
  | surface (neg : Bool)
  | coord (n : Fin 4) (neg : Bool)

def sign {R : Type} [Neg R] (neg : Bool) (r : R) := if neg then -r else r

def test (v : Fin 4 → ℤ) : Test → ℤ
  | .surface b => sign b (S v)
  | .coord l b => sign b (2 * δ v l) - fixed ^ 4

theorem Tracks.sign {w : W} {d : Tri} {m z : ℤ} {x : ℝ}
    (h : Tracks w d m z x) (b : Bool) : Tracks w d m (sign b z) (sign b x) := by
  cases b
  · exact h
  · exact h.neg

theorem fixed_fourth (w : W) :
    Tracks w (diag 4) (256^4) (fixed^4) (32^4) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl]
  simp only [pow_mul, sq]
  exact ((fixed_tracks w).mul (fixed_tracks w)).mul ((fixed_tracks w).mul (fixed_tracks w))

def Lower (v : Fin 4 → ℝ) : Prop :=
  S v = 0 → ∃ l, 32 ^ 4 < 2 * |δ v l|

theorem lower_test {w : W} {p : Fin 4 → ℤ} {v : Fin 4 → ℝ} (hw : Inside w)
    (h : ∀ l, Tracks w (diag 1) 256 (p l) (v l)) (t : Test)
    (hp : positive (test p t)) : Lower v := by
  intro hS
  have g (q : Quartic) (hq : mass q ≤ 352) :
      Tracks w (diag 4) (352 * 256^4) (value q p) (value q v) :=
    (Tracks.value h q).mono (mul_le_mul_of_nonneg_right hq (by decide))
  cases t with
  | surface b =>
    have pos : 0 < sign b (S v) :=
      ((g _ mass_S).sign b).pos hw (by decide) hp
    cases b <;> simp [sign, hS] at pos
  | coord l b =>
    have pos := ((((g _ (mass_δ l)).intMul 2).sign b).sub (fixed_fourth w)).pos hw
      (by decide) hp
    rw [Int.cast_ofNat] at pos
    change 0 < sign b (2 * δ v l) - _ at pos
    refine ⟨l, (sub_pos.mp pos).trans_le ?_⟩
    cases b <;> simp [sign] <;> linarith [le_abs_self (δ v l), neg_le_abs (δ v l)]

inductive Tree
  | leaf (t : Test)
  | node (a b : Tree)

def step (f g : Band → Band → Band → Bool) : Axis → Band → Band → Band → Bool
  | i, u,v,w => f u.lo v w && g u.hi v w
  | j, u,v,w => f u v.lo w && g u v.hi w
  | k, u,v,w => f u v w.lo && g u v w.hi

def check (n : Fin 4) : Tree → Axis → Band → Band → Band → Bool :=
  Tree.rec
    (fun t _ u v w => positive (test (pack n u v w) t))
    (fun _ _ f g ax => step (f ax.next) (g ax.next) ax)

theorem lower_check (n : Fin 4) (tree : Tree) (ax : Axis)
    {u v w : Band} {x y z : ℝ} (hx : Holds u x) (hy : Holds v y) (hz : Holds w z)
    (h : check n tree ax u v w) : Lower (frame n 32 x y z) := by
  induction tree generalizing ax u v w with
  | leaf t =>
    obtain ⟨p,hp,g⟩ := pack_tracks n hx hy hz
    exact lower_test hp g t h
  | node a b ha hb =>
    change step (check n a ax.next) (check n b ax.next) ax u v w = true at h
    cases ax <;> rw [step, Bool.and_eq_true] at h
    · exact hx.split.elim (fun e => ha _ e hy hz h.1) (fun e => hb _ e hy hz h.2)
    · exact hy.split.elim (fun e => ha _ hx e hz h.1) (fun e => hb _ hx e hz h.2)
    · exact hz.split.elim (fun e => ha _ hx hy e h.1) (fun e => hb _ hx hy e h.2)

def outer : Band := ⟨-32,32⟩

def good (n : Fin 4) (tree : Tree) := check n tree i outer outer outer

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern
