module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Fill.Extrapolate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Read

/-!
# Decoding ranges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set FP
open Complex (I)

/-- Natural detector parameters; potentially large b,d binary internally.
Also core (a prime cutoff) potentially large; g dimension bound. -/
structure Band where
  y : ℚ
  b : ℕ
  d : ℕ
  h : ℕ
  g : ℕ
  fuel : ℕ
  core : ℕ

namespace Band

variable (c : Band)

def offset := 8*c.h

def cutoff (n : ℕ) := n * 3 ^ (c.h+1)

def focus (p j : ℕ) : Lens :=
  ⟨c.y,c.b,c.d,c.h,p^j,c.cutoff (p^j),p⟩

def tank (a : Tape) : ℕ :=
  c.fuel * ((a.length+1)*(a.length+1))

variable (f : Lens.Packet → ℤ)

def single (a : Tape) (p j : ℕ) : ℤ :=
  let t := c.tank a
  if (c.b : ℤ) ≤ t then
    let n := (p : ℤ)^j
    f (c.y, cap t c.b, cap t c.d, c.h, cap t n, cap t (n * 3 ^ (c.h+1)), p, a)
  else 0

def decode (d : Tape × Query) : ℤ :=
  if (d.2.1 : ℤ) ≤ c.core then
    Fill.trace (2*c.g) c.offset d.2.2
      (fun i => c.single f d.1 d.2.1 (c.offset+i))
  else
    c.single f d.1 d.2.1 d.2.2

variable {α : Type} [Code α]

structure Fast (u : α → Band) : Prop where
  y : F (fun x => (u x).y)
  b : F (fun x => ((u x).b : ℤ))
  d : F (fun x => ((u x).d : ℤ))
  h : F (fun x => (u x).h)
  g : F (fun x => (u x).g)
  fuel : F (fun x => (u x).fuel)
  core : F (fun x => ((u x).core : ℤ))

variable {u : α → Band} {f}

theorem Fast.comp (e : Fast u) {γ : Type} [Code γ] {a : γ → α} (ha : F a) :
    Fast (fun x => u (a x)) :=
  ⟨e.y.comp ha, e.b.comp ha, e.d.comp ha, e.h.comp ha, e.g.comp ha, e.fuel.comp ha, e.core.comp ha⟩

theorem Fast.single (e : Fast u) (hf : F f) {d : α → Tape} {p j : α → ℕ}
    (hd : F d) (hp : F p) (hj : F j) :
    F (fun x => (u x).single f (d x) (p x) (j x)) := by
  rcases e with ⟨y,b,t,h,g,fuel,core⟩
  unfold Band.single tank
  generalize eb : (fun x => ((u x).b : ℤ)) = B at b
  generalize et : (fun x => ((u x).d : ℤ)) = T at t
  simp only [fun x => congrFun eb x, fun x => congrFun et x]
  with_reducible_and_instances fun_prop

theorem Fast.decode (e : Fast u) (hf : F f) {d : α → Tape × Query} (hd : F d) :
    F (fun x => (u x).decode f (d x)) := by
  unfold Band.decode offset
  refine F.ite (F.le (by fun_prop) e.core)
    (Fill.f_trace (F.mul_nat (.const _) e.g) (F.mul_nat (.const _) e.h) hd.snd.snd
      ((e.comp F.ident.fst).single hf (hd.fst.comp F.ident.fst) (hd.snd.fst.comp F.ident.fst)
        (F.add (F.mul_nat (.const _) (e.h.comp F.ident.fst)) F.ident.snd)))
    (e.single hf hd.fst hd.snd.fst hd.snd.snd)

/-- Powers to detect individually. -/
def Wanted (W : ℝ) (p j : ℕ) : Prop :=
  p.Prime ∧ 0 < j ∧
  ((p ≤ c.core ∧ c.offset ≤ j ∧ j < c.offset + 4*c.g) ∨
   (c.core < p ∧ (p:ℝ)^j ≤ W))

structure Ready (s : Scene) (W : ℝ) : Prop where
  h1 : 1 ≤ c.h
  k0 : 0 ≤ s.k
  β0 : 0 ≤ s.β
  fuel : c.b ≤ c.fuel * s.k ^ 2
  db : c.d ≤ c.b
  detect (p j) : c.Wanted W p j → (c.focus p j).Sharp s j

namespace Ready

variable {c} {s : Scene} {W : ℝ} (r : Ready c s W)

include r

variable (ok : Lens.Works f)
include ok

theorem digital {T : Target} {a : Tape}
    (h : s.Holds T (observation a)) {p j : ℕ} (hw : c.Wanted W p j) :
    c.single f a p j = T.t p j := by
  have q := r.detect p j hw
  have e := ok _ _ _ q
  unfold single
  dsimp only
  split
  · rename_i ht
    have ht' : c.b ≤ c.tank a := by exact_mod_cast ht
    have cap_eq (u : ℕ) (hu : u ≤ c.b) : cap (c.tank a) u = u := by
      simp [cap,hu.trans ht']
    have n : p^j ≤ c.b := q.included.trans q.Nb
    have N : c.cutoff (p^j) ≤ c.b := q.Nb
    have nk : ((p:ℤ)^j * 3^(c.h+1)) = c.cutoff (p^j) := by simp [cutoff]
    rw [nk, ← Int.natCast_pow, cap_eq _ le_rfl, cap_eq _ r.db, cap_eq _ n, cap_eq _ N]
    exact e.digital a T c.y rfl h
  · rename_i ht
    refine (e.short _ T h ?_).symm
    simp only [observation,List.length_map]
    by_contra! high
    have bad : c.b ≤ c.tank a := by
      unfold tank
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      refine r.fuel.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [sq]
      exact mul_self_le_mul_self r.k0 (by linarith)
    exact ht (by exact_mod_cast bad)

variable {P : ℕ} (cp : P ≤ c.core)

omit ok in
theorem extrapolate {T : Target} (hg : T.g ≤ c.g)
    (samples : ℕ → ℕ → ℤ)
    (h : ∀ p j, c.Wanted W p j → samples p j = T.t p j)
    {p j : ℕ} (ha : Allowed P W p j) (hp : P ≤ c.core) :
    (if (p : ℤ) ≤ c.core then
      Fill.trace (2*c.g) c.offset j (fun i => samples p (c.offset+i))
    else samples p j) = T.t p j := by
  have cp' : (p : ℤ) ≤ c.core ↔ p ≤ c.core := by simp
  split
  · rename_i yes
    refine Fill.trace_t hg _ fun i hi => h _ _ ⟨ha.1,?_,.inl ⟨cp'.mp yes, by omega, by omega⟩⟩
    unfold offset
    have := r.h1
    omega
  · rename_i no
    have high : c.core < p := not_le.mp (mt cp'.mpr no)
    have a := ha.2.resolve_left (hp.trans_lt high).not_ge
    exact h _ _ ⟨ha.1,a.1,.inr ⟨high,a.2⟩⟩

include cp

theorem agree {o : Observation} {T U : Target} (gt : T.g ≤ c.g) (gu : U.g ≤ c.g)
    (ht : s.Holds T o) (hu : s.Holds U o)
    {p j : ℕ} (ha : Allowed P W p j) :
    T.t p j = U.t p j :=
  (r.extrapolate gt T.t (by simp) ha cp).symm.trans
    (r.extrapolate gu T.t (fun _ _ hw => (ok _ _ _ (r.detect _ _ hw)).unique _ _ _ ht hu) ha cp)

omit cp ok in
theorem slack {o : Observation} {T : Target}
    (h : Promise s.M c.g s.Y s.L s.R s.D s.k s.β T o) :
    s.Holds T o :=
  ⟨h.2.1,h.2.2.mono le_rfl (by linarith [r.β0])⟩

theorem reads : Reads s.M c.g P s.Y s.L s.R s.D s.k s.β W (c.decode f) where
  traces _ _ _ h k _ _ ha := r.agree ok cp h.1 k.1 (r.slack h) (r.slack k) ha
  factors _ T U h k p hp hl := T.P_eq_of_t_eq U p fun _ _ _ =>
    r.agree ok cp h.1 k.1 (r.slack h) (r.slack k) ⟨hp,.inl hl⟩
  digital a _ h _ _ ha :=
    r.extrapolate h.1 (c.single f a) (fun _ _ => r.digital ok h.2) ha cp
  short _ _ h hl _ _ ha := by
    have z := r.extrapolate h.1 (fun _ _ => 0)
      (fun _ _ hw => ((ok _ _ _ (r.detect _ _ hw)).short _ _ (r.slack h) hl).symm) ha cp
    simpa [Fill.trace_zero] using z.symm

end Ready
end Band

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
