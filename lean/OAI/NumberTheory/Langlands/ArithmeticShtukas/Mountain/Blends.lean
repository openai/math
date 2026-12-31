module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Terms

/-!
# Linear combinations of earnings

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open DG LatticeModifications Cache Sweep Detect.Signal

variable {M V : Type}

namespace Parcel

section
variable {A B : DGCat.{0}} {D : Set (Task M)} {r : Task M → ℝ}
  {active : Task M → Set (Nick M A B)} {v : A.Obj} {l m : ℝ}
  {d : ℕ} {f g : B.Obj → ℝ}

open Polynomial

lemma plot_zero : Spire d 0 (plot D r active 0 v) := by
  refine ⟨0, by simp, by simp, ?_⟩
  rintro _ _ ⟨_, _, _, _, _, rfl⟩
  simp

lemma plot_add (p : Spire d l (plot D r active f v)) (q : Spire d m (plot D r active g v)) :
    Spire d (l + m) (plot D r active (f + g) v) := by
  obtain ⟨P, dP, xP, hP⟩ := p
  obtain ⟨Q, dQ, xQ, hQ⟩ := q
  refine ⟨P+Q, (natDegree_add_le ..).trans (max_le dP dQ), by rw [eval_add, xP, xQ], ?_⟩
  rintro _ _ ⟨τ, hτ, rfl, b, hb, rfl⟩
  rw [eval_add, hP ⟨τ, hτ, rfl, b, hb, rfl⟩, hQ ⟨τ, hτ, rfl, b, hb, rfl⟩, Pi.add_apply, mul_add]

lemma plot_smul (p : Spire d l (plot D r active f v)) (c : ℝ) :
    Spire d (c • l) (plot D r active (c • f) v) := by
  obtain ⟨P, dP, xP, hP⟩ := p
  refine ⟨C c * P, (natDegree_C_mul_le ..).trans dP, ?_, ?_⟩
  · rw [eval_mul, eval_C, xP, smul_eq_mul]
  rintro _ _ ⟨τ, hτ, rfl, b, hb, rfl⟩
  rw [eval_mul, eval_C, hP ⟨τ, hτ, rfl, b, hb, rfl⟩, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end

variable {X Y : Dial} {u : Parcel M X Y} {d : ℕ} {s : ℚ}
  {D : Set (Task M)} {x x' : X.C.Obj → ℝ} {y y' : Y.C.Obj → ℝ}
  {G : Detect.Signal.Grid} {τ : Task M}

lemma XSpire.zero : u.XSpire D d s 0 :=
  fun _ => plot_zero

lemma XSpire.add (p : u.XSpire D d s x) (q : u.XSpire D d s x') :
    u.XSpire D d s (x + x') :=
  fun v => plot_add (p v) (q v)

lemma XSpire.smul (p : u.XSpire D d s x) (c : ℝ) : u.XSpire D d s (c • x) :=
  fun v => plot_smul (p v) c

lemma YSpire.zero : u.YSpire D d s 0 0 :=
  fun _ => plot_zero

lemma YSpire.add (p : u.YSpire D d s y x) (q : u.YSpire D d s y' x') :
    u.YSpire D d s (y + y') (x + x') :=
  fun v => plot_add (p v) (q v)

lemma YSpire.smul (p : u.YSpire D d s y x) (c : ℝ) :
    u.YSpire D d s (c • y) (c • x) :=
  fun v => plot_smul (p v) c

lemma Flare.zero : u.Flare G τ 0 :=
  fun _ _ _ => BareBeacon.zero

lemma Flare.add (p : u.Flare G τ x) (q : u.Flare G τ x') : u.Flare G τ (x + x') :=
  fun y b h => (p y b h).add (q y b h)

lemma Flare.smul (p : u.Flare G τ x) (c : ℝ) : u.Flare G τ (c • x) :=
  fun y b h => (p y b h).smul c

end Parcel

namespace Cargo

variable {X Y : Dial} {u : Parcel M X Y} {t : Terms M V}
  {x x' : V → X.C.Obj → ℝ} {y y' : V → Y.C.Obj → ℝ}

lemma zero : Cargo u t 0 0 where
  xSpire _ _ _ _ _ := Parcel.XSpire.zero
  ySpire _ _ _ _ _ _ _ _ := Parcel.YSpire.zero
  flare _ _ _ _ := Parcel.Flare.zero

lemma add (p : Cargo u t x y) (q : Cargo u t x' y') : Cargo u t (x+x') (y+y') where
  xSpire m l s _ hw := (p.xSpire m l s hw).add (q.xSpire m l s hw)
  ySpire m l s _ _ hv hw av := (p.ySpire m l s hv hw av).add (q.ySpire m l s hv hw av)
  flare ht _ hw hl := (p.flare ht hw hl).add (q.flare ht hw hl)

lemma smul (p : Cargo u t x y) (c : ℝ) : Cargo u t (c • x) (c • y) where
  xSpire m l s _ hw := (p.xSpire m l s hw).smul c
  ySpire m l s _ _ hv hw av := (p.ySpire m l s hv hw av).smul c
  flare ht _ hw hl := (p.flare ht hw hl).smul c

lemma sum {ι : Type*} (s : Finset ι)
    {f : ι → V → X.C.Obj → ℝ} {g : ι → V → Y.C.Obj → ℝ}
    (h : ∀ i ∈ s, Cargo u t (f i) (g i)) :
    Cargo u t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s h' ih =>
    rw [Finset.sum_insert h', Finset.sum_insert h']
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Cargo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
