module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Store

/-! # Split saturation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits
open scoped Classical

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]


open Filter Polynomial

variable (u : Store S p A)

/-- Saturation: a family of faithful finite-split extensions, with
a filter and an algebra of signals over samples. Any free mask on
a signal can be opened across the samples. -/
structure Sat where
  ι : Type 1
  lim : Filter ι
  [live : lim.NeBot]
  v : ι → Store S p A
  push : ∀ i, u.B →ₐ[Cp p] (v i).B
  path : ∀ i, u.Path (v i) (push i)
  R : Type 1
  [ring : CommRing R]
  [alg : Algebra (Cp p) R]
  get : ∀ i, R →ₐ[Cp p] (v i).B
  of : u.B →ₐ[Cp p] R
  get_of : ∀ i x, get i (of x) = push i x
  solve {t : Tool S.Site} {x : R} (h : ∀ᶠ i in lim, Free (mask p t (get i x)) (v i).r) :
    ∃ y : R, ∀ᶠ i in lim, Free (pieces p t (get i y) (get i (x-y))) (v i).r

namespace Sat
attribute [instance] live ring alg
attribute [simp] get_of

/-! ## Existence via finite term problems -/

namespace Build

inductive Term where
  | lit (x : u.B)
  | add (x y : Term)
  | mul (x y : Term)
  | left (t : Tool S.Site) (x : Term)

abbrev Job := Tool S.Site × Term u

variable {u}

def depth : Term u → ℕ
  | .lit _ => 0
  | .add x y | .mul x y => max (depth x) (depth y)
  | .left _ x => depth x + 1


variable (u) in
structure Point where
  v : Store S p A
  push : u.B →ₐ[Cp p] v.B
  path : u.Path v push
  val : Job u → v.B

variable (i : Point u)

def eval : Term u → i.v.B
  | .lit x => i.push x
  | .add x y => eval x + eval y
  | .mul x y => eval x * eval y
  | .left t x => i.val (t,x)

def Meets (j : Job u) :=
  Free (mask p j.1 (eval i j.2)) i.v.r →
  Free (pieces p j.1 (i.val j) (eval i j.2 - i.val j)) i.v.r

section
variable (j : Job u) (h : Free (mask p j.1 (eval i j.2)) i.v.r)

@[simps] abbrev grow (h : Free (mask p j.1 (eval i j.2)) i.v.r) : Point u where
  v := i.v.split j.1 (eval i j.2)
  push := CAlgHom.comp i.push
  path := i.path.trans (.split h)
  val k := if k = j then -X else C (i.val k)

lemma eval_grow (x : Term u) (hx : depth x ≤ depth j.2) :
    eval (grow i j h) x = C (eval i x) := by
  induction x with
  | lit => rfl
  | add x y ix iy | mul x y ix iy =>
    rw [depth, max_le_iff] at hx
    rw [eval, eval, ix hx.1, iy hx.2]; simp
  | left t x =>
    rw [eval, eval, grow_val, ite_eq_right]
    rintro rfl
    exact (Nat.not_succ_le_self (depth x)) hx


lemma meets_new : Meets (grow i j h) j := by
  intro _
  rw [eval_grow _ _ _ _ le_rfl, grow_val, ite_eq_left rfl, sub_neg_eq_add]
  exact Store.split_free ..

lemma meets_old (k : Job u) (hk : depth k.2 ≤ depth j.2) (hne : k ≠ j)
    (hm : Meets i k) : Meets (grow i j h) k := by
  have e : i.v.Path (grow i j h).v CAlgHom := .split h
  rw [Meets, eval_grow _ _ _ _ hk, grow_val, ite_eq_right hne]
  intro hf
  have hp := e.extd.free (hm (e.free.mp (by rw [issue_mask]; exact hf)))
  rw [issue_pieces, map_sub] at hp
  exact hp

end

lemma finite_meets (s : Finset (Job u)) : ∃ i, ∀ j ∈ s, Meets i j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨⟨u, AlgHom.id _ _, .refl _, 0⟩, by simp⟩
    obtain ⟨j,hj,max⟩ := s.exists_max_image (fun k => depth k.2) hs
    obtain ⟨i,hi⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
    by_cases h : Free (mask p j.1 (eval i j.2)) i.v.r
    · refine ⟨grow i j h, fun k hk => ?_⟩
      rcases eq_or_ne k j with rfl | e
      · exact meets_new i _ h
      exact meets_old _ _ _ k (max k hk) e (hi k (Finset.mem_erase.mpr ⟨e,hk⟩))
    · refine ⟨i, fun k hk => ?_⟩
      rcases eq_or_ne k j with rfl | e
      · exact fun g => (h g).elim
      exact hi k (Finset.mem_erase.mpr ⟨e,hk⟩)

variable (u)

def all : Filter (Point u) := atTop.map fun s => (finite_meets s).choose

lemma meets_eventually (j : Job u) : ∀ᶠ i in all u, Meets i j := by
  rw [all, eventually_map]
  filter_upwards [eventually_finset_mem_atTop j] with s hs
  exact (finite_meets s).choose_spec j hs

def signals : Subalgebra (Cp p) (∀ i : Point u, i.v.B) where
  carrier := Set.range fun x => (fun i => eval i x)
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨.add x y, rfl⟩
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨.mul x y, rfl⟩
  algebraMap_mem' c := ⟨.lit (algebraMap _ _ c), funext fun i => i.push.commutes _⟩

def create : Sat u where
  ι := Point u
  lim := all u
  live := by unfold all; infer_instance
  v := Point.v
  push := Point.push
  path := Point.path
  R := signals u
  get i := (Pi.evalAlgHom _ _ i).comp (signals u).val
  of := (AlgHom.pi Point.push).codRestrict (signals u) (fun x => ⟨.lit x, rfl⟩)
  get_of _ _ := rfl

  solve := by
    rintro t ⟨_,x,rfl⟩ h
    refine ⟨⟨_, .left t x, rfl⟩, ?_⟩
    filter_upwards [meets_eventually u (t,x), h] with i hi he
    exact hi he

end Build

instance : Nonempty (Sat u) := ⟨Build.create u⟩

variable {u} (s : Sat u)

def val := s.of.comp u.val

@[simp] lemma get_val (i) (x) : s.get i (s.val x) = (s.v i).val x := by
  rw [val, AlgHom.comp_apply, get_of]; exact (s.path i).extd.val_apply _

/-- Tap entailment in saturation. -/
def Tapped (l : Line S.Site) (x : s.R) :=
  ∀ᶠ i in s.lim, Free (tap p l (s.get i x)) (s.v i).r

lemma tapped_of_iff (l : Line S.Site) (x : u.B) :
    s.Tapped l (s.of x) ↔ Free (tap p l x) u.r := by
  simp only [Tapped, get_of, ← issue_tap, (s.path _).free, eventually_const]

lemma tapped_zero (l : Line S.Site) : s.Tapped l 0 := by
  simp [Tapped, free_zero]

lemma tapped_const (l : Line S.Site) (c : Cp p)
    (h : ∀ᶠ n in atTop, ‖c‖ ≤ Real.exp (-(l n).score)) :
    s.Tapped l (algebraMap _ _ c) := by
  simp [Tapped, tap_const l c h, free_zero]


namespace Tapped
variable {s} {l m : Line S.Site} {x y : s.R}

lemma weaken (hx : s.Tapped l x) (h : ∀ᶠ n in atTop, (m n).Fits (l n)) :
    s.Tapped m x := hx.mono fun _ hi => hi.tapWeaken h

lemma flat_le {c : S.Site} {a b} (hx : s.Tapped (flat c b) x) (h : a ≤ b) :
    s.Tapped (flat c a) x := hx.mono fun _ hi => hi.flatWeaken h

lemma add (hx : s.Tapped l x) (hy : s.Tapped l y) : s.Tapped l (x+y) := by
  simp only [Tapped, map_add]
  exact (hx.and hy).mono fun i h => h.1.tapAdd h.2

lemma neg (hx : s.Tapped l x) : s.Tapped l (-x) := by
  simpa only [Tapped, map_neg, tap_neg] using hx

lemma sub (hx : s.Tapped l x) (hy : s.Tapped l y) : s.Tapped l (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma mul {sites : ℕ → S.Site} {a b : ℕ → ℝ}
    (hx : s.Tapped (fun n => ⟨sites n,a n⟩) x)
    (hy : s.Tapped (fun n => ⟨sites n,b n⟩) y) :
    s.Tapped (fun n => ⟨sites n,a n + b n⟩) (x*y) := by
  simp only [Tapped, map_mul]
  exact (hx.and hy).mono fun i h => (h.1.add h.2).weaken (tap_mul ..)


lemma flat_mul {c : S.Site} {a b} (hx : s.Tapped (flat c a) x) (hy : s.Tapped (flat c b) y) :
    s.Tapped (flat c (a+b)) (x*y) :=
  mul (sites:=fun _ => c) (a:=fun _ => a) (b:=fun _ => b) hx hy

lemma root {c : S.Site} {a b} {n : ℕ} (hx : s.Tapped (flat c b) x) (hn : 0 < n)
    (hy : s.Tapped (flat c (n*a)) (x^n)) :
    s.Tapped (flat c a) x := by
  simp only [Tapped, map_pow] at hy
  exact (hy.and hx).mono fun _ h => (h.1.add h.2).weaken (tap_pow_recover _ _ _ _ hn)

end Tapped

lemma reflect {x y : Asset S p u.B}
    (h : ∀ᶠ i in s.lim, (s.v i).r + issue (s.push i) x ≤ (s.v i).r + issue (s.push i) y) :
    u.r + x ≤ u.r + y :=
  let ⟨i,hi⟩ := h.exists; (s.path i).reflect hi

lemma pay {x : Asset S p u.B} {c : ℝ}
    (h : ∀ b, c < b → ∀ᶠ i in s.lim,
      (s.v i).r + issue (s.push i) x ≤ (s.v i).r + cash b) :
    u.r + x ≤ u.r + cash c :=
  cash_close fun b hb => s.reflect (by simpa using h b hb)
