import OAI.Geometry.Skein.Lee.ColoringFiltration

/-!
A transposition joins or splits permutation cycles. Disjoint transpositions give filtered saddle
maps on colorings of a tangle.
-/

namespace OAI.Geometry.Skein.Lee.Complexes

noncomputable section
open Function Set Equiv Equiv.Perm Fintype

open ColoringSystem
variable {A : Type} [Finite A]
namespace OrbitColoring

abbrev InvariantFunctions (p : Perm A) (T : Type) := {f : A→T // ∀ i, f (p i) = f i}

def system (p : Perm A) : ColoringSystem where
  Colorings := InvariantFunctions p
  recolor f x := ⟨f ∘ x.val, fun i => congrArg f (x.prop i)⟩

abbrev Orbits (p : Perm A) := Quotient (SameCycle.setoid p)

instance (p : Perm A) : Fintype (Orbits p) := by
  letI := Fintype.ofFinite A; exact Fintype.ofFinite _

def orbitOf (p : Perm A) : A → Orbits p := Quotient.mk _

omit [Finite A] in
lemma cover (p : Perm A) : Surjective (orbitOf p) := Quotient.mk_surjective

omit [Finite A] in
lemma equivalent {p : Perm A} (a b : A) : orbitOf p a = orbitOf p b ↔ p.SameCycle a b := Quotient.eq

lemma const {p : Perm A}
    {T : Type} (f : InvariantFunctions p T) {a b} (h : p.SameCycle a b) : f.val a = f.val b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ i h => rw [pow_succ',mul_apply,f.property]; exact h

def orbitCoordinates (p : Perm A) : Coordinates (system p) (Orbits p) := by
  let j (T : Type) (x : Orbits p → T) : InvariantFunctions p T :=
    ⟨x ∘ orbitOf p, fun i => congrArg x ((equivalent _ _).mpr (SameCycle.rfl.apply_left))⟩
  refine ⟨fun T => Equiv.ofBijective (j T) ⟨fun a b e => (cover _).injective_comp_right (a₁ := a)
        (a₂ := b) (congrArg Subtype.val e), ?_⟩, fun _ _ => rfl⟩
  intro f; exact ⟨(Quotient.lift f.val fun _ _ h => OrbitColoring.const f h), Subtype.ext rfl⟩

end OrbitColoring
open OrbitColoring
variable {p r : Perm A} {x y : A} [DecidableEq A]

private def FirstHit (p : Perm A) (x y c : A) (n : ℕ) :=
  (p^n) x = c ∧ ∀ i, 0 < i → i < n → (p^i) x ≠ x ∧ (p^i) x ≠ y

private lemma closest (p : Perm A) (x y : A) :
    ∃ n > 0, FirstHit p x y x n ∨ FirstHit p x y y n := by
  have h : ∃ n : ℕ, 0 < n ∧ ((p^n) x = x ∨ (p^n) x = y) := by
    obtain ⟨n, g, _, e⟩ := (SameCycle.refl p x).exists_pow_eq''
    exact ⟨n, g, Or.inl e⟩
  have h' := Nat.find_spec h
  have u (i : ℕ) (j : 0 < i) (k : i < Nat.find h) : (p^i) x ≠ x ∧ (p^i) x ≠ y :=
    not_or.mp (fun v => Nat.find_min h k ⟨j, v⟩)
  exact ⟨_, h'.1, h'.2.imp (fun e => ⟨e, u⟩) (fun e => ⟨e, u⟩)⟩

omit [Finite A] in
private lemma switch (f : r = swap x y*p) {n c} (t : 0 < n) (e : FirstHit p x y c n) :
    FirstHit r x y (swap x y c) n := by
  have i (j : ℕ) (u : j < n) : (r^j) x = (p^j) x := by
    induction j with
    | zero => rfl
    | succ j g =>
      have l := e.2 (j+1) (by omega) u
      rw [pow_succ', mul_apply, g (by omega)]; conv => lhs; rw [f, mul_apply];
      rw [← mul_apply p (p^j), ← pow_succ']; exact swap_apply_of_ne_of_ne l.1 l.2
  refine ⟨?_, fun j h v => i j v ▸ e.2 j h v⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
  rw [pow_succ', mul_apply, i n (by omega), f, mul_apply, ← mul_apply p (p^n), ←pow_succ', e.1]

private lemma around (d : x ≠ y) {n} (g : 0 < n) (e : FirstHit p x y x n) : ¬p.SameCycle x y := by
  intro w; have h := w.exists_nat_pow_eq; have r := Nat.find_spec h
  have v : 0 < Nat.find h := by
    apply Nat.pos_of_ne_zero; intro i; rw [i, pow_zero] at r; exact d r
  by_cases t : n ≤ Nat.find h
  · obtain ⟨k, u⟩ := Nat.exists_eq_add_of_le t
    rw [u, add_comm, pow_add, mul_apply, e.1] at r; have i := Nat.find_min' h r; omega
  exact (e.2 _ v (by omega)).2 r

lemma parity (f : r = swap x y*p) (d : x ≠ y) : p.SameCycle x y ↔ ¬r.SameCycle x y := by
  obtain ⟨n,g,h|h⟩ := closest p x y
  · have e : r.SameCycle x y := ⟨(n : ℤ), by
      rw [zpow_natCast, (switch f g h).1, swap_apply_left]
    ⟩
    exact iff_of_false (around d g h) (not_not_intro e)
  have i := switch f g h; rw [swap_apply_right] at i
  exact iff_of_true ⟨(n : ℤ), by rw [zpow_natCast, h.1]⟩ (around d g i)

omit [Finite A] in
lemma traded {T} (f : r = swap x y*p) (s : InvariantFunctions p T) (e : s.val x = s.val y) (i : A) :
    s.val (r i) = s.val i := by
  rw [f, mul_apply, s.prop i |>.symm]
  by_cases a : p i = x
  · simp [a, e]
  by_cases b : p i = y
  · simp [b, e]
  rw [swap_apply_of_ne_of_ne a b]

end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

open Function Fintype Equiv Equiv.Perm OrbitColoring ColoringSystem
open Classical
noncomputable section
variable {A : Type} [Finite A] {p r : Perm A}

open Option

variable {x y : A} (h : ¬ p.SameCycle x y)

abbrev OtherOrbits (p : Perm A) (y : A) := {i : Orbits p // i ≠ orbitOf p y}

abbrev otherOrbit : OtherOrbits p y := ⟨orbitOf p x, fun i => h ((equivalent _ _).mp i)⟩
local notation "B" => OtherOrbits p y
private def optionEquiv (p : Perm A) (y : A) : Option (OtherOrbits p y) ≃ Orbits p :=
  optionSubtypeNe _

def splitCoordinates (p : Perm A) (y : A) : (system p).Coordinates (Option (OtherOrbits p y)) :=
  NaturalEquiv.trans (D := freeSystem (Orbits p)) ⟨fun T => Equiv.arrowCongr (optionEquiv p y)
      (Equiv.refl T), fun _ _ => rfl⟩ (orbitCoordinates p)

theorem both_x {U} (s : Option B→ U) :
    ((splitCoordinates p y).equiv U s).val x = s (some (otherOrbit h)) := by
  change s ((optionEquiv p y).symm _) = _; congr 1; exact (Equiv.symm_apply_eq _).mpr rfl

theorem both_y {U} (s : Option B→ U) : ((splitCoordinates p y).equiv U s).val y = s none := by
  change s ((optionEquiv p y).symm _) = _; congr 1; exact (Equiv.symm_apply_eq _).mpr rfl

variable [DecidableEq A] (e : r = swap x y * p)

include e in
omit [Finite A] in
lemma backflow : p = swap x y*r := by rw [e, ←mul_assoc, swap_mul_self, one_mul]

section
variable (d : x ≠ y)

include d h e in
lemma same_orbit : r.SameCycle x y := of_not_not ((not_congr (parity e d)).mp h)

def extendColoring {U} (s : OtherOrbits p y → U) : InvariantFunctions p U :=
  (splitCoordinates p y).equiv _ (Option.elim' (s (otherOrbit h)) s)

def mergedColoring {U} (s : OtherOrbits p y→ U) : InvariantFunctions r U :=
  ⟨(extendColoring h s).val, Complexes.traded e (extendColoring h s)
      (by unfold extendColoring; rw [both_y, both_x h];rfl)⟩

def mergedCoordinates : (system r).Coordinates B := by
  refine ⟨fun U => Equiv.ofBijective (mergedColoring h e) ⟨fun a b i => ?_, ?_⟩, ?_⟩
  · have t : extendColoring h a = extendColoring h b :=
      Subtype.ext (congrArg (fun z : OrbitColoring.InvariantFunctions r U => z.val) i)
    unfold extendColoring at t
    exact funext fun q => congrFun (((splitCoordinates p y).equiv _).injective t) (some q)
  · intro F
    have g := OrbitColoring.const F (same_orbit h e d)
    let f : InvariantFunctions p U := ⟨F.val, traded (backflow e) F g⟩
    obtain ⟨q, u'⟩ := ((splitCoordinates p y).equiv _).surjective f
    have i : q none = q (some (otherOrbit h)) := by
      rw [←both_x h q, ←both_y q, u']; exact g.symm
    have j : extendColoring h (q∘ some)=f := by unfold extendColoring; rw [show Option.elim' ((q∘ some) (otherOrbit h)) (q∘ some)=q from funext <| by rintro (_|x); exacts [i.symm,rfl],u']
    exact ⟨q∘ some, Subtype.ext (congrArg (fun z : OrbitColoring.InvariantFunctions p U => z.val)
          j)⟩
  ·
    intro U V k s; change mergedColoring h e (k∘s) = _
    apply Subtype.ext
    let T := (system p).recolor k (extendColoring h s)
    have ts : T = extendColoring h (k ∘ s) := by
      unfold T extendColoring
      erw [← NaturalEquiv.natural (splitCoordinates p y) k]
      apply congrArg ((splitCoordinates p y).equiv V)
      funext i
      cases i <;> rfl
    exact congrArg (fun z : OrbitColoring.InvariantFunctions p V => z.val) ts.symm

end

structure SaddleMap (p r : Perm A) (x y : A) (f : Amplitude (InvariantFunctions p Bool))
    (g : Amplitude (InvariantFunctions r Bool)) :
    Prop where
  same (a : InvariantFunctions p Bool) (b : InvariantFunctions r Bool) : b.val x = b.val y→a.val = b.val → g b = leeRoot (b.val x)*f a
  miss (b : InvariantFunctions r Bool) : b.val x ≠ b.val y → g b = 0

variable {f : Amplitude (InvariantFunctions p Bool)} {g : Amplitude (InvariantFunctions r Bool)}
  {q : ℤ}

include h e in
theorem pull_up (d : x ≠ y) (s : SaddleMap p r x y f g) (m : f ∈ (system p).filtration q) :
    g ∈ (system r).filtration (q+1) := by

  rw [knownFiltration (splitCoordinates p y)] at m; rw [knownFiltration (mergedCoordinates h e d)]; apply ((mergedCoordinates h e d).filtration_eq_pullback).mpr
  have hh (c) :=
    s.same (extendColoring h c) (mergedColoring h e c) (OrbitColoring.const _ (same_orbit h e d))
      rfl
  have H (c : Colors B) :
      (mergedCoordinates h e d).pull g c = merge (otherOrbit h) ((splitCoordinates p y).pull f)
        c := by
    change g (mergedColoring h e c) = _; rw [hh]; unfold merge; change leeRoot (((splitCoordinates p y).equiv _ _).val x)*_ = _*f _
    rw [both_x h]; rfl
  rw [funext H]; exact merge_filtered _ ((splitCoordinates p y).filtration_eq_pullback.mp m)

include h e in
theorem pull_down (d : x ≠ y) (s : SaddleMap r p x y g f) (m : g ∈ (system r).filtration q) :
    f ∈ (system p).filtration (q+1) := by
  rw [knownFiltration (mergedCoordinates h e d)] at m; rw [knownFiltration (splitCoordinates p y)]; apply ((splitCoordinates p y).filtration_eq_pullback).mpr
  let F := fun c : Colors (Option B) => (splitCoordinates p y).equiv Bool c
  have H (c : Colors (Option B)) :
      (splitCoordinates p y).pull f c = split (otherOrbit h) ((mergedCoordinates h e d).pull g)
        c := by
    unfold split; split
    · rename_i i
      have j : c (some (otherOrbit h)) = c none := i.symm
      let t := mergedColoring h e (c∘ some)
      change f (F c) = _*g t
      have g₁ : (F c).val x = c none := (both_x h c).trans j
      have g₂ : extendColoring h (c ∘ some)=F c := congrArg ((splitCoordinates p y).equiv _) (funext <| by rintro (_|_); exacts [j,rfl])
      rw [s.same t (F c) (g₁.trans (both_y c).symm) (congrArg Subtype.val g₂), g₁]
    rename_i i; exact s.miss (F c) fun k => i ((both_y c).symm.trans (k.symm.trans (both_x h c)))
  rw [funext H]; exact split_filtered _ ((mergedCoordinates h e d).filtration_eq_pullback.mp m)

include e in
theorem saddleMap_mem_filtration (d : x ≠ y) (s : SaddleMap p r x y f g) (m : f ∈ (system p).filtration q) :
    g ∈ (system r).filtration (q+1) := by

  by_cases h : p.SameCycle x y
  exact pull_down ((parity e d).mp h) (backflow e) d s m
  exact pull_up h e d s m

end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

noncomputable section
open Function Set Equiv Equiv.Perm OrbitColoring ColoringSystem
open Classical
open scoped BigOperators
variable {A I : Type} [Finite A] {p r : Perm A} {w : Finset I} {x y : I → A}

structure DisjointSwaps (p r : Perm A) (w : Finset I) (x y : I → A) : Prop where
  move (i) : i ∈ w → r (p.symm (x i)) = y i
  return_ (i) : i ∈ w → r (p.symm (y i)) = x i
  stay (a) : (∀ j ∈ w, a ≠ x j ∧ a ≠ y j) → r (p.symm a) = a

structure MultiSaddleMap (p r : Perm A) (w : Finset I) (x y : I→ A)
    (f : Amplitude (InvariantFunctions p Bool)) (g : Amplitude (InvariantFunctions r Bool)) :
    Prop where
  same (a : InvariantFunctions p Bool) (b : InvariantFunctions r Bool) : (∀ j ∈ w, b.val (x j) = b.val (y j))→a.val = b.val → g b = (∏ j ∈ w, leeRoot (b.val (x j)))*f a
  miss (b : InvariantFunctions r Bool) : (∃ j ∈ w, b.val (x j) ≠ b.val (y j)) → g b = 0

variable [DecidableEq A]
open Classical
namespace DisjointSwaps

omit [Finite A] [DecidableEq A] in
lemma previous (h : DisjointSwaps p r w x y) {s : Colors A} (t : ∀ a, s (r a) = s a)
    (m : ∀ i ∈ w, s (x i) = s (y i))
    (a : A) : s (p a) = s a := by
  by_cases u : ∃ i ∈ w, p a = x i
  · obtain ⟨i, u, e⟩ := u; have g := h.move i u; rw [← e, p.symm_apply_apply] at g
    rw [e, m i u, ←g, t]
  by_cases v : ∃ i ∈ w, p a = y i
  · obtain ⟨i, v, e⟩ := v; have g := h.return_ i v; rw [←e, p.symm_apply_apply] at g
    rw [e, ←m i v, ←g, t]
  have g := h.stay (p a) fun i h => ⟨fun t => u ⟨i, h, t⟩, fun t => v ⟨i, h, t⟩⟩
  rw [p.symm_apply_apply] at g; rw [←g, t]

def transform (h : DisjointSwaps p r w x y) (f : Amplitude (InvariantFunctions p Bool))
    (b : InvariantFunctions r Bool) :=
  if m : ∀ i ∈ w, b.val (x i) = b.val (y i) then (∏ i ∈ w, leeRoot (b.val (x i)))* f
    ⟨b.val, h.previous b.prop m⟩ else 0

omit [Finite A] [DecidableEq A] in
lemma isMultiSaddleMap (h : DisjointSwaps p r w x y) (f) :
    MultiSaddleMap p r w x y f (h.transform f) where
  same a b m e := by rw [transform,dite_eq_left m]; rw [show (⟨b.val,h.previous b.prop m⟩ : InvariantFunctions p Bool)=a from Subtype.ext e.symm]
  miss := by rintro b ⟨i,u,e⟩; exact dite_eq_right fun h=>e (h i u)

end DisjointSwaps
variable {f : Amplitude (InvariantFunctions p Bool)} {g : Amplitude (InvariantFunctions r Bool)}
  {q : ℤ}

lemma mosaic_filtered (d : Injective (Sum.elim x y)) (h : DisjointSwaps p r w x y)
    (m : MultiSaddleMap p r w x y f g) (e : f ∈ ColoringSystem.filtration (system p) q) :
    g ∈ ColoringSystem.filtration (system r) (q+w.card) := by
  classical
  induction w using Finset.induction generalizing g r with
  | empty =>
    have j : r=p := Equiv.ext fun a => by simpa using h.stay (p a) (by simp)
    subst r; have k : g=f := funext fun b=>by simpa using m.same b b (by simp) rfl
    simpa [k] using e
  | insert i w k ih =>
    have vk : x i≠y i := fun h=> by cases d (a₁:=Sum.inl i) (a₂:=Sum.inr i) (by exact h)
    let l := swap (x i) (y i)*r
    have v (j) (u : j ∈ w) := h.move j (by simp [u])
    have ξ (j) (u : j ∈ w) : swap (x i) (y i) (x j) = x j := swap_apply_of_ne_of_ne
      (fun e => k ((Sum.inl.inj (d (a₁ := Sum.inl j) (a₂ := Sum.inl i) e)) ▸ u)) (fun e => by cases d (a₁ := Sum.inl j) (a₂ := Sum.inr i) e)
    have η (j) (u : j ∈ w) : swap (x i) (y i) (y j) = y j := swap_apply_of_ne_of_ne
      (fun e => by cases d (a₁ := Sum.inr j) (a₂ := Sum.inl i) e) (fun e => k ((Sum.inr.inj (d (a₁ := Sum.inr j) (a₂ := Sum.inr i) e)) ▸ u))
    have t : DisjointSwaps p l w x y := {
      move j u := by change (swap (x i) (y i) * r) _ =_; rw [mul_apply,v j u, η j u]
      return_ j u := by change (swap (x i) (y i) * r) _ =_; rw [mul_apply,h.return_ j (by simp [u]),ξ j u]
      stay a u := by
        change (swap (x i) (y i)* r) _ = _; rw [mul_apply]
        by_cases e : a = x i; · rw [e, h.move i (by simp), swap_apply_right]
        by_cases f : a = y i; · rw [f, h.return_ i (by simp), swap_apply_left]
        rw [h.stay a (by intro j b; cases Finset.mem_insert.mp b with | inl t => subst j; exact ⟨e,f⟩ | inr t => exact u _ t),swap_apply_of_ne_of_ne e f] }
    have w₂ : SaddleMap l r (x i) (y i) (t.transform f) g := {
      miss b k := m.miss _ ⟨_, Finset.mem_insert_self .., k⟩
      same a b u z := by
        by_cases r : ∀ j ∈ w, a.val (x j) = a.val (y j)
        · let b₀ : OrbitColoring.InvariantFunctions p Bool := ⟨a.val, t.previous a.prop r⟩
          rw [(t.isMultiSaddleMap f).same b₀ a r rfl, m.same b₀ b (by replace r : ∀ j ∈ w, b.val (x j) = b.val (y j) := z ▸ r; simpa [u] using r) z, Finset.prod_insert k, mul_assoc, z]
        simp only [not_forall] at r; obtain ⟨j, k', s'⟩ := r; rw [z] at s'
        rw [m.miss b ⟨_, by simp [k'],s'⟩, (t.isMultiSaddleMap f).miss a ⟨_,k',by rw [z]; exact s'⟩,mul_zero] }
    rw [Finset.card_insert_of_notMem k, Nat.cast_add, Nat.cast_one, ←add_assoc]
    exact saddleMap_mem_filtration (backflow (p := r) rfl) vk w₂ (ih t (t.isMultiSaddleMap f))

end

end OAI.Geometry.Skein.Lee.Complexes

/-! Wires with internal points, projection matching. -/

namespace OAI.Geometry.Skein.Lee.Complexes

open Function Fintype Equiv Equiv.Perm OrbitColoring ColoringSystem
open Classical
noncomputable section
structure Matching (A B : Type) where
  Interior : Type
  [finiteInterior : Fintype Interior]
  strands : A⊕ Interior ≃ B⊕ Interior
attribute [instance] Matching.finiteInterior
variable {A B : Type}
namespace Matching
variable (M N K : Matching A B)

structure Coloring (U : Type) where
  L : A → U
  R : B → U
  inside : M.Interior → U
  agrees : ∀ i : A ⊕ M.Interior, Sum.elim L inside i = Sum.elim R inside (M.strands i)

namespace Coloring
variable {M} {U V : Type} (f : U → V) (s : Coloring M U)

@[ext] lemma ext_of_eq {u v : Coloring M U} (l : ∀ i, u.L i = v.L i) (r : ∀ i, u.R i = v.R i)
    (a : ∀ i, u.inside i = v.inside i) :
    u = v := by
  have l := funext l; have r := funext r; have a := funext a; cases u; cases v; subst_vars; congr

def recolor : Coloring M V where
 L := f∘s.L
 R := f∘s.R
 inside := f∘s.inside
 agrees i := by
   rw [show Sum.elim (f∘s.L) (f∘s.inside)=f∘Sum.elim s.L s.inside from funext <| by rintro (_|_)<;>rfl,
     show Sum.elim (f ∘ s.R) (f ∘ s.inside)=f∘Sum.elim s.R s.inside from funext <| by rintro (_|_)<;>rfl]
   exact congrArg f (s.agrees i)

end Coloring

def coloringSystem (M : Matching A B) : ColoringSystem := {Colorings := M.Coloring, recolor := Coloring.recolor}

abbrev State := Coloring M Bool

instance {U : Type} [Finite A] [Finite B] [Finite U] : Fintype (M.Coloring U) :=
  by
    exact @Fintype.ofFinite _ <| Finite.of_injective (fun c => (c.L,c.R,c.inside)) fun x y h => Coloring.ext_of_eq (congrFun (Prod.mk.inj h).1) (congrFun (Prod.mk.inj (Prod.mk.inj h).2).1) (congrFun (Prod.mk.inj (Prod.mk.inj h).2).2)

structure CompatiblePair (U : Type) where
  source : M.Coloring U
  target : N.Coloring U
  left_eq : source.L = target.L
  right_eq : source.R = target.R

namespace CompatiblePair
variable {M N U V} (f : U→V) (v : CompatiblePair M N U)

@[ext] lemma ext_of_eq {a b : CompatiblePair M N U} (j : a.source = b.source)
    (k : a.target = b.target) :
    a = b := by
  cases a; cases b; subst_vars; congr

def recolor : CompatiblePair M N V where
  source := v.source.recolor f
  target := v.target.recolor f
  left_eq := congrArg (f ∘ ·) v.left_eq
  right_eq := congrArg (f ∘ ·) v.right_eq

end CompatiblePair

def pairSystem : ColoringSystem := {Colorings := CompatiblePair M N, recolor := CompatiblePair.recolor}

abbrev Endpoints := (A⊕ M.Interior) ⊕ (B⊕N.Interior)

abbrev sourcePoint (i : A) : Endpoints M N := .inl (Sum.inl i)

abbrev leftInterior (i : M.Interior) : Endpoints M N := .inl (Sum.inr i)

abbrev targetPoint (i : B) : Endpoints M N := .inr (Sum.inl i)

abbrev rightInterior (i : N.Interior) : Endpoints M N := .inr (Sum.inr i)

private def shuffle {C D : Type} : (B⊕ C) ⊕ (A⊕ D) ≃ (A⊕ C) ⊕ (B⊕ D) where
 toFun := Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr∘ Sum.inr))
 invFun := Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr∘ Sum.inr))
 left_inv := by rintro ((a|a)|(b|b))<;>rfl
 right_inv := by rintro ((a|a)|(b|b))<;>rfl

def closurePermutation : Perm (Endpoints M N) := (sumCongr M.strands N.strands.symm).trans shuffle

lemma closurePermutation_left (a) :
    closurePermutation M N (Sum.inl a) = Sum.elim (targetPoint M N) (leftInterior M N)
      (M.strands a) := by
  change shuffle (C := M.Interior) (D := N.Interior) (Sum.inl (M.strands a)) = _; cases M.strands a <;> rfl

lemma closurePermutation_right (b) :
    closurePermutation M N (Sum.inr b) = Sum.elim (sourcePoint M N) (rightInterior M N)
      (N.strands.symm b) := by
  change shuffle (C := M.Interior) (D := N.Interior) (Sum.inr (N.strands.symm b)) = _; cases N.strands.symm b <;> rfl

lemma comp_sumElim {A B C D : Type*} (f : C→D) (g : A→ C) (k : B→C) (w) :
    f (Sum.elim g k w) = Sum.elim (f∘g) (f∘k) w := by
  cases w <;> rfl

namespace CompatiblePair
variable {M N U} (g : CompatiblePair M N U)

def colors : Endpoints M N→ U :=
  Sum.elim (Sum.elim g.source.L g.source.inside) (Sum.elim g.target.R g.target.inside)

end CompatiblePair

def orbitEquiv : NaturalEquiv (pairSystem M N) (system (closurePermutation M N)) := by
  let g (U) (t : CompatiblePair M N U) : InvariantFunctions (closurePermutation M N) U :=
    ⟨t.colors, by
    rintro (i|i)
    · rw [closurePermutation_left, comp_sumElim t.colors]; change Sum.elim t.target.R t.source.inside (M.strands i) = _; rw [←t.right_eq]
      exact (t.source.agrees i).symm
    rw [closurePermutation_right, comp_sumElim t.colors]
    change Sum.elim t.source.L t.target.inside (N.strands.symm i) = _
    rw [t.left_eq, t.target.agrees, N.strands.apply_symm_apply];rfl⟩
  refine ⟨fun U => Equiv.ofBijective (g U) ⟨fun t s e => ?_, ?_⟩, ?_⟩
  · have e (i) : t.colors i = s.colors i := congrFun (congrArg Subtype.val e) i
    exact CompatiblePair.ext_of_eq (Coloring.ext_of_eq (fun i => e (sourcePoint M N i))
        (t.right_eq ▸ s.right_eq ▸ show ∀ i, t.target.R i = s.target.R i from fun i => e
          (targetPoint M N i))
      (fun i => e (leftInterior M N i))) (Coloring.ext_of_eq (t.left_eq ▸ s.left_eq ▸ show ∀ i, t.source.L i = s.source.L i from fun i => e (sourcePoint M N i)) (fun i => e (targetPoint M N i)) (fun i => e (rightInterior M N i)))
  · rintro ⟨f, v⟩
    let p : M.Coloring U :=
      { L := f ∘ sourcePoint M N, R := f ∘ targetPoint M N, inside := f ∘ leftInterior M N,
        agrees := fun i => by
          have h := v (Sum.inl i); rw [closurePermutation_left, comp_sumElim f] at h
          rw [h]; cases i<;>rfl }
    let q : N.Coloring U :=
      { L := f ∘ sourcePoint M N, R := f ∘ targetPoint M N, inside := f ∘ rightInterior M N,
        agrees := fun i => by
          have h := v (Sum.inr (N.strands i)); rw [closurePermutation_right, N.strands.symm_apply_apply, comp_sumElim f] at h
          rw [h]; cases N.strands i<;>rfl }
    exact ⟨⟨p,q,rfl,rfl⟩,Subtype.ext (funext <| by rintro ((i|i)|(j|j))<;>rfl)⟩
  intro _ _ f x
  exact Subtype.ext (funext <| by rintro ((i|i)|(j|j))<;>rfl)

end Matching
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

noncomputable section
open Function Equiv Classical OrbitColoring ColoringSystem
open scoped BigOperators
variable {A B : Type}
namespace Matching
variable (M N K : Matching A B)

abbrev StateMatrix := Matrix N.State M.State ℂ

variable {M N K} {U : Type}

def SameEnds (a : Coloring M U) (b : Coloring N U) := a.L = b.L ∧ a.R = b.R

namespace SameEnds

lemma refl (a : Coloring M U) : SameEnds a a := ⟨rfl, rfl⟩

lemma symm {a : Coloring M U} {b} (h : SameEnds (N := N) a b) : SameEnds b a := ⟨h.1.symm, h.2.symm⟩

lemma trans {a : Coloring M U} {b} {c} (h : SameEnds (N := N) a b) (w : SameEnds (N := K) b c) :
    SameEnds a c :=
  ⟨h.1.trans w.1, h.2.trans w.2⟩

end SameEnds

def supportedMaps (M N : Matching A B) : Submodule ℂ (StateMatrix M N) where
  carrier := {f|∀a b, ¬SameEnds a b→f b a=0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' fx gx a b u := (congrArg₂ (·+·) (fx a b u) (gx a b u)).trans (add_zero _)
  smul_mem' k f h a b u := by change k*f b a=_; rw [h a b u,mul_zero]

abbrev PairAmplitude (M N : Matching A B) := Amplitude (CompatiblePair M N Bool)

def restrictEntries (M N : Matching A B) : StateMatrix M N →ₗ[ℂ] PairAmplitude M N :=
  LinearMap.pi fun c => LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) c.source ∘ₗ LinearMap.proj
    (R := ℂ) (φ := fun _ => Amplitude M.State) c.target

def extendByZero (M N : Matching A B) (x : PairAmplitude M N) : StateMatrix M N :=
  fun b a => if h : SameEnds a b then x ⟨a, b, h.1, h.2⟩ else 0

lemma supported_extendByZero (x : PairAmplitude M N) : extendByZero M N x ∈ supportedMaps M N :=
    fun _ _ u => dite_eq_right u

@[simp] lemma extendByZero_apply {x : PairAmplitude M N} {a b} (h : SameEnds a b) :
    (extendByZero M N x) b a = x ⟨a, b, h.1, h.2⟩ :=
  dite_eq_left h

variable [Fintype A]

def boundaryFactor (t : Colors A) := ∏ i, leeRoot (t i)

def normalizedEntry {A B : Type} [Fintype A] {M N : Matching A B} (f : StateMatrix M N)
    (c : CompatiblePair M N Bool) :=
  f c.target c.source / boundaryFactor c.source.L

@[simp] lemma boundaryFactor_ne_zero (t : Colors A) : boundaryFactor t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (by simp)
-- Filtered Hom in weight q.
private def normalizeEntries (M N : Matching A B) : StateMatrix M N→ₗ[ℂ] PairAmplitude M N :=
  LinearMap.pi fun c => (boundaryFactor c.source.L)⁻¹ • (LinearMap.proj (R := ℂ)
      (φ := fun _ => ℂ) c ∘ₗ restrictEntries M N)

@[simp] private lemma normalizeEntries_eq (f : StateMatrix M N) :
    normalizeEntries M N f = normalizedEntry f :=
  funext fun _ => by unfold normalizedEntry; rw [div_eq_inv_mul];rfl

def filteredMaps (M N : Matching A B) (q : ℤ) : Submodule ℂ (StateMatrix M N) :=
  supportedMaps M N ⊓ ((M.pairSystem N).filtration (q-Fintype.card A)).comap (normalizeEntries M N)

lemma mem_filteredMaps_iff {f : StateMatrix M N} {q} :
    f ∈ filteredMaps M N q ↔ f ∈ supportedMaps M N ∧ normalizedEntry f ∈ (pairSystem M N).filtration
      (q-Fintype.card A) := by
  change (_ ∧ normalizeEntries M N f ∈ (pairSystem M N).filtration (q-Fintype.card A)) ↔ _
  rw [normalizeEntries_eq]
  rfl

lemma entry_zero_of_incompatible {f : StateMatrix M N} {q} (t : f ∈ filteredMaps M N q) {a b}
    (u : ¬SameEnds a b) :
    f b a = 0 :=
  (mem_filteredMaps_iff.mp t).1 a b u

variable [Finite B]

-- Take the normalized circle indices.
abbrev orbitCoordinates (M N : Matching A B) :=
  ((OrbitColoring.orbitCoordinates (closurePermutation M N)).trans (orbitEquiv M N).symm :
      (pairSystem M N).Coordinates (Orbits (closurePermutation M N)))

structure ColoringEquiv (M N : Matching A B) where
  key : (coloringSystem M).NaturalEquiv (coloringSystem N)
  align {U : Type} (s : M.Coloring U) : SameEnds s (key.equiv U s)

namespace ColoringEquiv
variable (z : ColoringEquiv M N) (d : ColoringEquiv N K)

abbrev val {U} := (z.key.equiv U : M.Coloring U ≃ N.Coloring U)

def refl (M : Matching A B) : M.ColoringEquiv M := ⟨NaturalEquiv.refl _, SameEnds.refl⟩

def symm : ColoringEquiv N M where
  key := z.key.symm
  align {U} s := by obtain ⟨s,rfl⟩ := z.val.surjective s; change SameEnds _ (z.val.symm (z.val s)); rw [Equiv.symm_apply_apply]; exact (z.align s).symm

def trans : ColoringEquiv M K := ⟨z.key.trans d.key, fun x => (z.align x).trans (d.align _)⟩

variable {P Q : Matching A B}

def mapPair (D : ColoringEquiv P Q) : NaturalEquiv (pairSystem M P) (pairSystem N Q) :=
 let f (U) (x : CompatiblePair M P U) : CompatiblePair N Q U :=
   ⟨z.val x.source, D.val x.target, ((z.align x.source).1.symm.trans x.left_eq).trans (D.align _).1,
   ((z.align x.source).2.symm.trans x.right_eq).trans (D.align _).2⟩
 let g (U) (x : CompatiblePair N Q U) : CompatiblePair M P U :=
   ⟨z.symm.val x.source, D.symm.val x.target, ((z.symm.align x.source).1.symm.trans x.left_eq).trans
       (D.symm.align _).1,
   ((z.symm.align x.source).2.symm.trans x.right_eq).trans (D.symm.align _).2⟩
 ⟨fun U => ⟨f U, g U, fun x => CompatiblePair.ext_of_eq (z.val.symm_apply_apply x.source)
       (D.val.symm_apply_apply x.target), fun x => CompatiblePair.ext_of_eq
       (z.val.apply_symm_apply x.source) (D.val.apply_symm_apply x.target)⟩,
   fun p x => CompatiblePair.ext_of_eq (z.key.natural p x.source) (D.key.natural p x.target)⟩

omit [Fintype A] [Finite B] in
lemma pullback_supported {f : StateMatrix N Q} (D : ColoringEquiv P Q) (t : f ∈ supportedMaps N Q) :
    (Matrix.of (fun b a => f (D.val b) (z.val a)) : StateMatrix M P) ∈ supportedMaps M P :=
      fun _ _ u => t _ _ fun i => u (((z.align _).trans i).trans (D.align _).symm)

lemma pullback_filtered {f : StateMatrix N Q} (D : ColoringEquiv P Q) {q}
    (h : f ∈ filteredMaps N Q q) :
    (Matrix.of (fun b a => f (D.val b) (z.val a)) : StateMatrix M P) ∈ filteredMaps M P q := by
  rw [mem_filteredMaps_iff] at h ⊢
  refine ⟨z.pullback_supported D h.1, ?_⟩
  let x : StateMatrix M P := fun b a => f (D.val b) (z.val a)
  change Matching.normalizedEntry x ∈ _
  have v : Matching.normalizedEntry x=Matching.normalizedEntry f ∘ ((z.mapPair D).equiv Bool) := funext fun d => by change _/boundaryFactor _=_/boundaryFactor (z.val d.source).L; rw [← (z.align d.source).1]; rfl
  rw [v]; exact (ColoringSystem.mem_filtration_iff (z.mapPair D) _ (Matching.orbitCoordinates M P)).mp h.2

end ColoringEquiv
end Matching
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes.Matching

open Function Set Equiv OrbitColoring ColoringSystem Sum
open Classical
noncomputable section
variable {A B : Type}
variable (M : Matching A B) (z : M.Interior)

private abbrev left := (inr z : A⊕ M.Interior)

private abbrev right := (inr z : B⊕ M.Interior)

abbrev RemainingPoints := {i : M.Interior // i ≠ z}

private def remainingEquiv (C : Type) : C⊕ RemainingPoints M z ≃ {i : C⊕ M.Interior // i ≠ inr z} :=
 let f : C ⊕ RemainingPoints M z → {i : C⊕ M.Interior // i ≠ inr z} :=
   Sum.elim (fun x => ⟨inl x, inl_ne_inr⟩) (fun y => ⟨inr y.val, fun e => y.prop (inr.inj e)⟩)
 Equiv.ofBijective f ⟨by
    rintro (c|i) (d|j) h
    · exact congrArg inl (inl.inj (congrArg (fun z : {i : C⊕ M.Interior // i ≠ inr z} => z.val) h))
    · exact False.elim (inl_ne_inr (show inl c = (inr j.val : C⊕ _) from congrArg Subtype.val h))
    · exact False.elim (inl_ne_inr (show inl d = (inr i.val : C⊕ _) from congrArg Subtype.val
            h.symm))
    exact congrArg inr (Subtype.ext (inr.inj (congrArg (fun z : {i : C⊕ M.Interior // i ≠
            inr z} => z.val) h))), by
    rintro ⟨i|c,h⟩
    · exact ⟨inl i, rfl⟩
    exact ⟨inr (⟨c, fun p => h (congrArg inr p)⟩ : RemainingPoints M z), rfl⟩⟩

private abbrev target := M.strands (left M z)

private def bypassPoint : A⊕ M.Interior ≃ B ⊕ M.Interior :=
  M.strands.trans (Equiv.swap (right M z) (target M z))

private lemma bypassPoint_fixed : bypassPoint M z (left M z) = right M z := swap_apply_right ..

private def eraseStrands : A⊕ RemainingPoints M z ≃ B⊕ RemainingPoints M z :=
  (remainingEquiv M z A).trans ((Equiv.subtypeEquiv (p := fun i => i ≠ left M z)
        (q := fun i => i ≠ right M z) (bypassPoint M z) fun i => by
    rw [← bypassPoint_fixed M z]; exact (not_congr (bypassPoint M z).injective.eq_iff).symm).trans (remainingEquiv M z B).symm)

def erase : Matching A B := ⟨RemainingPoints M z, eraseStrands M z⟩

private lemma emptyCross (i : A⊕ (erase M z).Interior) :
    ((remainingEquiv M z B) ((erase M z).strands i)).val = bypassPoint M z
      ((remainingEquiv M z A i).val) := by
  unfold erase eraseStrands; change A ⊕ RemainingPoints M z at i; simp

variable {M z} (d : target M z ≠ right M z)
section
variable (M z)

def extendColoring {U : Type} (v : (erase M z).Interior→U) (p : U) (w : M.Interior) :=
  if h : w = z then p else v ⟨w, h⟩

private lemma elim_remaining {U C : Type} (g : C→U) (f : M.Interior→U)
    (i : C⊕ RemainingPoints M z) :
    Sum.elim g f (remainingEquiv M z C i).val = Sum.elim g (f ∘ Subtype.val) i := by
  cases i <;> rfl

end

private theorem equal_t {U : Type} {u : Coloring M U} :
    u.inside z = Sum.elim u.R u.inside (target M z) :=
  u.agrees (left _ _)

private theorem free_out {h : A⊕ M.Interior} (x : h ≠ left M z) : M.strands h ≠ target M z :=
  fun p => x (M.strands.injective p)

private theorem inside_rule {U : Type} {f : M.Coloring U} (i) :
    Sum.elim f.L f.inside i = Sum.elim f.R f.inside (bypassPoint M z i) := by
  rw [f.agrees];change _ = Sum.elim f.R f.inside (swap (right M z) (target M z) (M.strands i))
  by_cases h : M.strands i = right M z; · rw [h, swap_apply_left]; exact equal_t
  by_cases p : M.strands i = target M z; · rw [p, swap_apply_right];exact equal_t.symm
  rw [swap_apply_of_ne_of_ne h p]

private def eraseColoring {U : Type} (M : Matching A B) (z : M.Interior) (s : M.Coloring U) :
    (erase M z).Coloring U := {
    L := s.L, R := s.R, inside := s.inside∘ (fun x : RemainingPoints M z => x.val)
    agrees i := by
      exact (elim_remaining M z s.L s.inside i).symm.trans ((inside_rule (f := s) (z := z) _).trans ((congrArg _ (emptyCross M z i)).symm.trans (elim_remaining M z s.R s.inside _))) }

include d in
private lemma erase_injective {U} {s t : Coloring M U} (e : eraseColoring M z s =
      eraseColoring M z t) :
    s = t := by
  have l : s.L = t.L := congrArg (@Coloring.L _ _ (erase M z) U) e
  have r : s.R = t.R := congrArg (@Coloring.R _ _ (erase M z) U) e
  have h (y : M.Interior) (p : y ≠ z) : s.inside y = t.inside y :=
    congrFun (congrArg Coloring.inside e) (⟨y, p⟩ : RemainingPoints M z)
  refine Coloring.ext_of_eq (congrFun l) (congrFun r) fun i => ?_
  by_cases g : i = z
  · subst i
    rw [equal_t (M := M) (u := s), equal_t (M := M) (u := t)]
    cases u : target M z with
    | inl y => rw [r]; rfl
    | inr y => exact h y fun p=>d (u.trans (congrArg inr p))
  exact h i g

include d in
private lemma erase_surjective {U} (f : (erase M z).Coloring U) :
    ∃ s : M.Coloring U, eraseColoring M z s = f := by
  let D : {i : B⊕M.Interior // i ≠ inr z} := ⟨target M z, d⟩
  let v := Sum.elim f.R f.inside ((remainingEquiv M z B).symm D)
  let k := Matching.extendColoring M z f.inside v
  have h (x : RemainingPoints M z) : k x.val = f.inside x := dite_eq_right x.prop
  have e : k ∘ (fun x : RemainingPoints M z => x.val) = f.inside := funext h
  have l (x) : Sum.elim f.L k (remainingEquiv M z A x).val = Sum.elim f.L f.inside x :=
    (elim_remaining ..).trans (congrArg (fun i => Sum.elim f.L i x) e)
  have r (x) : Sum.elim f.R k (remainingEquiv M z B x).val = Sum.elim f.R f.inside x :=
    (elim_remaining ..).trans (congrArg (fun i => Sum.elim f.R i x) e)
  have i : Sum.elim f.R k (target M z) = v := by
    have v := r ((remainingEquiv M z B).symm D); rw [Equiv.apply_symm_apply] at v; exact v
  have j : k z = v := dite_eq_left rfl
  let b : M.Coloring U := {
    L := f.L, R := f.R, inside := k
    agrees x := by
      by_cases g : x = left M z; · rw [g]; exact j.trans i.symm
      obtain ⟨y, o⟩ := (remainingEquiv M z A).surjective (⟨x, g⟩ : {i : A⊕ M.Interior // i ≠ inr z})
      have n := f.agrees y
      erw [← r, ← l, emptyCross, o] at n
      change _ = Sum.elim f.R k (swap (right M z) (target M z) (M.strands x)) at n
      by_cases t : M.strands x = right M z
      · rw [t, swap_apply_left] at n; rw [t]; exact n.trans (i.trans j.symm)
      rw [swap_apply_of_ne_of_ne t (free_out g)] at n
      exact n }
  exact ⟨b, Coloring.ext_of_eq (fun _ => rfl) (fun _ => rfl) h⟩

def eraseEquiv (d : M.target z ≠ M.right z) : ColoringEquiv M (erase M z) := {
  key := ⟨fun _ => Equiv.ofBijective (eraseColoring M z) ⟨fun _ _ e => erase_injective d e,
        erase_surjective d⟩, fun _ _ => rfl⟩
  align _ := ⟨rfl, rfl⟩ }

variable (M)

variable {V : Type}

def throughWithLoops [Fintype V] (e : A ≃ B) : Matching A B := ⟨V, sumCongr e (Equiv.refl _)⟩

def IsSplit : Prop := ∃ e : A≃B, M.strands = sumCongr e (Equiv.refl _)

lemma split_of_fixed (h : ∀ z : M.Interior, target M z = right M z) : IsSplit M := by
  suffices u : ∀ a : A, ∃ b : B, M.strands (inl a) = inl b by
    choose f t using u
    let e :=
      Equiv.ofBijective f ⟨fun a b r => inl.inj (M.strands.injective
            ((t a).trans ((congrArg inl r).trans (t b).symm))), by
      intro b; obtain ⟨z|s,l⟩ := M.strands.surjective (inl b)
      · exact ⟨z, inl.inj ((t z).symm.trans l)⟩
      exact False.elim (inl_ne_inr (l.symm.trans (h s)))⟩
    exact ⟨e,Equiv.ext (by rintro (a|b); exacts [t a,h b])⟩
  intro a; cases u : M.strands (inl a) with
  | inl y=>exact ⟨y,rfl⟩
  | inr y=>exact False.elim (inl_ne_inr (M.strands.injective (u.trans (h y).symm)))

lemma exists_split : ∃ P : Matching A B, IsSplit P ∧ Nonempty (M.ColoringEquiv P) := by
  suffices T :
      ∀ n : ℕ, ∀ M : Matching A B, Fintype.card M.Interior = n → ∃ P : Matching A B, IsSplit P ∧
        Nonempty (M.ColoringEquiv P) from T _ M rfl
  intro n; induction n using Nat.strong_induction_on with | h n t
  intro M e; by_cases h : M.IsSplit
  · exact ⟨M, h, ⟨ColoringEquiv.refl _⟩⟩
  obtain ⟨z, h⟩ := Classical.not_forall.mp (mt (split_of_fixed M) h)
  have v : Fintype.card (erase M z).Interior < n := by
    have o := Fintype.card_congr (optionSubtypeNe z)
    rw [← e, ← o, Fintype.card_option]; exact Nat.lt_succ_self _
  obtain ⟨P, p, ⟨q⟩⟩ := t _ v (erase M z) rfl
  exact ⟨P, p, ⟨(eraseEquiv h).trans q⟩⟩

end

end OAI.Geometry.Skein.Lee.Complexes.Matching
