module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Tube

/-!
# Wind operator, tunes and peg arithmetic
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Tone

variable {X : QP ℚ}

def aces (X : QP ℚ) : Aces (Tone X) where
  short {A B C} i _ := Short A B C i.val

theorem ok_tensor (X : QP ℚ) :
    ((aces X).duo (aces X)).OK (aces X) tensor :=
  Aces.ok_duo (fun A _ _ _ _ _ h => Short.right h A)
    (fun A _ _ _ _ _ h => Short.left h A)

end Tone
namespace Bolt

variable {X U : QP ℚ}

def aces (e : U ⟶ X) (P) : Aces (Bolt e P) where
  short {A B C} i p := Short A B C (read i) (read p)

theorem ok_rest (e : U ⟶ X) (P) :
    (aces e P).OK (Tone.aces U) rest :=
  fun _ _ _ _ _ h => Short.lit h

end Bolt

namespace Coupon
open Paint Aces

variable {n : ℕ}

abbrev Seat := Bool × Fin 4
abbrev Score (n : ℕ) := Fin n → Seat

def side (s : Seat) : ℚ := if s.1 then -1 else 1

variable {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

/-- Signed sum over one octave. -/
def beat (f : Seat → A) : A := ∑ s, side s • f s

/-- Signed sum over several octaves. -/
def wind (f : Score n → A) : A :=
  ∑ c, (∏ i, side (c i)) • f c

theorem beat_spec (f : Seat → A) :
    beat f = ∑ i, f (false,i) - ∑ i, f (true,i) := by
  simp [beat,side,Fintype.sum_prod_type,sub_eq_neg_add]

theorem beat_last (f : Seat → A)
    (h : ∀ i, i ≠ 3 → f (false,i) = f (true,i)) :
    beat f = f (false,3) - f (true,3) := by
  rw [beat_spec, ← Finset.sum_sub_distrib, Finset.sum_eq_single 3]
  · intro i _ hi; rw [h i hi, sub_self]
  · simp

theorem beat_vanish (f : Seat → A) (p : Equiv.Perm (Fin 4))
    (h : ∀ i, f (false, p i) = f (true,i)) :
    beat f = 0 := by
  rw [beat_spec, ← Equiv.sum_comp p]
  simp [h]

theorem map_wind {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (g : F) (f : Score n → A) :
    g (wind f) = wind (fun c => g (f c)) := by simp [wind,map_rat_smul]

theorem wind_congr {f g : Score n → A} (h : ∀ c, f c = g c) :
    wind f = wind g := congrArg _ (funext h)

theorem wind_zero (f : Score n → A) (h : ∀ c, f c = 0) :
    wind f = 0 := by simp [wind,h]

theorem wind_empty (f : Score 0 → A) (c) : wind f = f c := by
  have : Unique (Score 0) := ⟨⟨c⟩,fun _ => funext fun i => Fin.elim0 i⟩
  simp [wind]; exact congrArg f (Subsingleton.elim ..)

def pluck (i : Fin (n+1)) (c : Score n) (s : Seat) : Score (n+1) :=
  i.insertNth (α := fun _ => Seat) s c

@[simp] theorem pluck_self (i : Fin (n+1)) (c : Score n) (s : Seat) :
    pluck i c s i = s := Fin.insertNth_apply_same ..

@[simp] theorem pluck_else (i : Fin (n+1)) (c : Score n) (s : Seat) (j) :
    pluck i c s (i.succAbove j) = c j := Fin.insertNth_apply_succAbove ..

@[simp] theorem pluck_succ (c : Score n) (s : Seat) (j) :
    pluck 0 c s (Fin.succ j) = c j := by simpa using pluck_else 0 c s j

theorem wind_insert (f : Score (n+1) → A) (i : Fin (n+1)) :
    wind f = wind (fun c => beat (fun s => f (pluck i c s))) := by
  rw [wind, ← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Seat) i),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  rw [beat, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (∏ j, side (pluck i c s j)) • f (pluck i c s) = _
  rw [Fin.prod_univ_succAbove _ i, smul_smul, mul_comm]
  simp only [pluck_self,pluck_else]

theorem wind_const (x : A) :
    wind (fun _ : Score (n+1) => x) = 0 := by
  rw [wind_insert _ 0]
  exact wind_zero _ fun _ => beat_vanish _ 1 (fun _ => rfl)

/-- A nowhere vanishing regular scalar. -/
@[ext] structure Tune (X : QP ℚ) where
  val : X.space.All → ℂ
  alg (x) : AlgAt val x
  nonzero (x) : val x ≠ 0

namespace Tune
variable {X : QP ℚ}

instance : CommMonoid (Tune X) where
  one := ⟨1, fun _ => .one, fun _ => one_ne_zero⟩
  mul p q :=
    ⟨p.val * q.val, fun x => (p.alg x).mul (q.alg x),
      fun x => mul_ne_zero (p.nonzero x) (q.nonzero x)⟩
  mul_one p := Tune.ext (mul_one p.val)
  one_mul p := Tune.ext (one_mul p.val)
  mul_assoc p q r := Tune.ext (mul_assoc p.val q.val r.val)
  mul_comm p q := Tune.ext (mul_comm p.val q.val)

@[simp] theorem one_val : (1 : Tune X).val = 1 := rfl
@[simp] theorem mul_val (p q : Tune X) : (p*q).val = p.val*q.val := rfl

def asHom : Tune X →* (X.space.All → ℂ) where
  toFun := val
  map_one' := rfl
  map_mul' _ _ := rfl

def iso (p : Tune X) : Tone.top X ≅ Tone.top X where
  hom := ⟨p.val, p.alg, fun _ => ⟨trivial,trivial⟩⟩
  inv := ⟨p.val⁻¹, fun x => (p.alg x).inv (p.nonzero x), fun _ => ⟨trivial,trivial⟩⟩
  hom_inv_id := Tone.hom_ext (by
    rw [Tone.id_val,Tone.bit_lit Tone.lit_top]
    exact funext fun _ => mul_inv_cancel₀ (p.nonzero _))
  inv_hom_id := Tone.hom_ext (by
    rw [Tone.id_val,Tone.bit_lit Tone.lit_top]
    exact funext fun _ => inv_mul_cancel₀ (p.nonzero _))

@[simp] theorem iso_val (p : Tune X) : p.iso.hom.val = p.val := rfl

end Tune

/-! ### Peg arithmetic -/

def swing {T : Type*} [One T] (q : T) (s : Seat) : T :=
  if s = (false,3) then q else 1

/-- The right-hand coordinates of a vertex. -/
def script (v : Tri n) : Set (Fin n) := {i | v.c i = .R}

@[simp] theorem mem_script {v : Tri n} {i} : i ∈ script v ↔ v.c i = .R := Iff.rfl

def tag (X : QP ℚ) (v : Tri n) : Tone X := ⟨script v = ∅⟩

@[simp] theorem lit_tag (X : QP ℚ) (v : Tri n) :
    (tag X v).lit ↔ script v = ∅ := Iff.rfl

private theorem right_of {a b : Peg} (h : a ≤ b) (ha : a = .R) : b = .R := by
  subst a
  change 2 ≤ b.idx at h
  cases b <;> simp [Peg.idx] at h ⊢

theorem script_mono : Monotone (script (n := n)) :=
  fun _ _ le i => right_of (le i)

variable {i : Fin n} {f : Peg ⥤ Tri n}

theorem script_lm (h : Line i f) :
    script (f.obj .L) = script (f.obj .M) := by
  ext j
  by_cases hj : j = i
  · simp [hj,h.here]
  · simp [h.there j hj L M]

theorem script_r (h : Line i f) :
    script (f.obj .R) = insert i (script (f.obj .M)) := by
  ext j
  by_cases hj : j = i
  · simp [hj,h.here]
  · simp [hj,h.there j hj R M]

theorem tag_short {X : QP ℚ} (h : Line i f) (p)
    (hp : script (f.obj .M) = ∅ → ∀ x, p x ≠ 0) :
    Tone.Short (tag X (f.obj .L)) (tag X (f.obj .M)) (tag X (f.obj .R)) p where
  iff := by simp [script_lm h]
  not := by rw [lit_tag, script_r h]; exact (Set.insert_nonempty _ _).ne_empty
  nonzero := by simpa only [lit_tag,script_lm h]

variable {T : Type*} [CommMonoid T]

def pass (x : T) (a b : Peg) : T := if a = .L ∧ b ≠ .L then x else 1

@[simp] theorem pass_self (x : T) (a) : pass x a a = 1 :=
  _root_.ite_eq_right (fun h => h.2 h.1)

private theorem left_of {a b : Peg} (h : a ≤ b) (hb : b = .L) : a = .L := by
  subst b
  change a.idx ≤ 0 at h
  cases a <;> simp [Peg.idx] at h ⊢

theorem pass_mul {a b c : Peg} (x : T) (h : a ≤ b) (k : b ≤ c) :
    pass x a b * pass x b c = pass x a c := by
  by_cases e : b = .L
  · simp [left_of h e,e]
  · have : c ≠ .L := mt (left_of k) e
    simp [pass,e,this]

def phrase (p : Fin n → T) (v w : Tri n) : T := ∏ j, pass (p j) (v.c j) (w.c j)

variable (p : Fin n → T)

@[simp] theorem phrase_self (v) : phrase p v v = 1 := by simp [phrase]

theorem phrase_mul {v w y : Tri n} (h : v ≤ w) (k : w ≤ y) :
    phrase p v w * phrase p w y = phrase p v y := by
  rw [phrase, phrase, phrase, ←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => pass_mul _ (h j) (k j)

theorem phrase_line (h : Line i f) (a b) : phrase p (f.obj a) (f.obj b) = pass (p i) a b := by
  rw [phrase, Finset.prod_eq_single i]
  · rw [h.here,h.here]
  · intro j _ hj; rw [h.there j hj a b, pass_self]
  · simp

theorem phrase_lm (h : Line i f) : phrase p (f.obj L) (f.obj M) = p i :=
  phrase_line p h L M

theorem phrase_mr (h : Line i f) : phrase p (f.obj M) (f.obj R) = 1 :=
  phrase_line p h M R

theorem map_phrase {T' F : Type*} [CommMonoid T'] [FunLike F T T'] [MonoidHomClass F T T']
    (g : F) (v w) : g (phrase p v w) = phrase (fun j => g (p j)) v w := by
  rw [phrase, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [pass,apply_ite g]

end Coupon


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
