module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondBeatJets
public import Mathlib.Data.Matrix.Mul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities

/-!
# Vacuum solutions in differential rings

Beginning the algebraic core of the Beat proof. We are going to do spacetime geometry (and later
phase space geometry) over differential rings encoding high-frequency
fields, and even over rings of principal symbols. Pulling calculations
back to the abstract algebra here pays off hugely in simplicity of
reasoning (and Lean speed!); many explicit expansions with estimates
turn into equations and passage through ring maps.

* `GPair`: metric and inverse. `Vacuum`: Ricci-flat. `Sol`: this together
  with a solution of the linearized vacuum equation. We have the usual
  facts about Lie and conformal variations.
* `Hom`: differential ring map condition. `RPass`: such a map defined on
  *some subalgebra*, presented relationally (for taking principal symbols).
  `RLink`: just a relation compatible with operations (so a subalgebra of
  the product); we do naturality at that level so it will also cover
  control/estimates. `RPass` is a special case, for preservation of
  solutions and other equations.
* Dual numbers (including `Sol.switch`, exchanging a variation with
  a variation of the background). Also jets (double dual numbers).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped TensRing

open Diff
open scoped DualNumber

abbrev i4 := Fin 4
abbrev i3 := Fin 3
abbrev iZ := i4 ⊕ i3
abbrev V4 (R : Type) := i4 → R
abbrev V3 (R : Type) := i3 → R
abbrev M4 (R : Type) := i4 → i4 → R

variable {R S : Type} [CommRing R] [CommRing S]

open scoped Quick

variable {ι : Type}

@[simp] abbrev vmap {R S : Type} (f : R → S) (u : ι → R) : ι → S :=
  fun i => f (u i)

@[simp] abbrev mmap {R S : Type} (f : R → S) (u : ι → ι → R) : ι → ι → S :=
  fun i j => f (u i j)

/-- Metric and inverse. -/
structure GPair (R : Type) [CommRing R] where
  g : M4 R
  u : M4 R
  pair : Pair g u

omit [CommRing R] [CommRing S] in
theorem symm_mmap {g : ι → ι → R} (f : R → S) (h : Symm g) : Symm (mmap f g) :=
  fun i j => congrArg f (h i j)

namespace GPair

@[ext] theorem ext {m n : GPair R} (hg : m.g = n.g) : m = n := by
  obtain ⟨g, u, p⟩ := m; obtain ⟨g', u', p'⟩ := n
  cases hg; cases p.unique p'; rfl

def map (f : R →+* S) (m : GPair R) : GPair S where
  g := mmap f m.g
  u := mmap f m.u
  pair := {
    symm := symm_mmap _ m.pair.symm
    symm_inv := symm_mmap _ m.pair.symm_inv
    mul := fun i j => by simpa using congrArg f (m.pair.mul i j)
  }

variable (m : GPair R) (f : R →+* S)

@[simp] theorem map_g : (m.map f).g = mmap f m.g := rfl
@[simp] theorem map_u : (m.map f).u = mmap f m.u := rfl

abbrev sharp := mv m.u
abbrev flat := mv m.g

variable [Algebra ℚ R]

theorem flat_sharp (v : V4 R) : m.flat (m.sharp v) = v := by
  funext i
  unfold flat sharp mv
  tens_ring [m.pair.mul]

theorem sharp_flat (v : V4 R) : m.sharp (m.flat v) = v := by
  funext i
  unfold sharp flat mv
  tens_ring [m.pair.inv.mul]

end GPair

variable [Algebra ℚ R] [Algebra ℚ S]

/-! ## Vacuum equations -/

def Vacuum (D : Diff i4 R) (m : GPair R) : Prop := D.ric m.g m.u = 0

/-- Vacuum plus linearized vacuum. -/
structure Sol (D : Diff i4 R) (m : GPair R) (w : M4 R) : Prop where
  sym : Symm w
  vacuum : Vacuum D m
  lin : D.dRic m.g m.u w = 0

section
variable {D : Diff i4 R} {m : GPair R} {w : M4 R}

theorem Sol.gauge (h : Sol D m w) (V : V4 R) : Sol D m (w + D.lie V m.g) where
  sym i j := congrArg₂ (· + ·) (h.sym i j) (D.lie_symm V m.pair.symm i j)
  vacuum := h.vacuum
  lin := by
    rw [dRic_add, h.lin, zero_add, D.dRic_lie m.pair, h.vacuum]
    funext i j
    simp [Diff.lie]

theorem lie_add (V W : V4 R) (g : M4 R) :
    D.lie (V + W) g = D.lie V g + D.lie W g := by
  funext i j
  simp only [Diff.lie, Pi.add_apply, D.add]
  tens_ring

theorem lie_neg (V : V4 R) (g : M4 R) :
    D.lie (-V) g = -D.lie V g := by
  funext i j
  simp only [Diff.lie, Pi.neg_apply, D.neg]
  tens_ring

omit [Algebra ℚ R] in
theorem lie_zero (D : Diff i4 R) (g : M4 R) : D.lie 0 g = 0 := by
  funext i j; simp [Diff.lie]

theorem coeff_trace {m : GPair R} {w : M4 R} {a : R} (eq : w = a • m.g) :
    algebraMap ℚ R (1/4) * trace m.u w = a := by
  simp only [eq, trace, Pi.smul_apply, smul_eq_mul]
  tens_ring [m.pair.symm_inv, m.pair.mul]

/-- In vacuum, conformal variations have vanishing Hessian. -/
theorem Sol.conformal {a : R} (h : Sol D m (a • m.g)) : D.hess m.g m.u a = 0 := by
  have eq (i j) := D.dRic_conformal m.pair a i j
  simp only [h.lin, Pi.zero_apply, i4, Fintype.card_fin, Nat.cast_ofNat] at eq
  have aux : D.hess m.g m.u a = (- D.box m.g m.u a * algebraMap ℚ R (1/2)) • m.g := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul]
    tens_ring [← eq i j]
  have t : algebraMap ℚ R (1/4) * D.box m.g m.u a = _ := coeff_trace aux
  have b0 : D.box m.g m.u a = 0 := by tens_ring [t]
  rw [aux, b0, neg_zero, zero_mul, zero_smul]

/-- In four dimensions the Einstein equation gives Ricci-flatness. -/
theorem Vacuum.of_ein (h : D.ein m.g m.u = 0) : Vacuum D m := by
  have aux : D.ric m.g m.u = (D.scal m.g m.u * algebraMap ℚ R (1/2)) • m.g :=
    funext fun i => funext fun j => sub_eq_zero.mp (congrFun (congrFun h i) j)
  have t : algebraMap ℚ R (1/4) * D.scal m.g m.u = _ := coeff_trace aux
  have t0 : D.scal m.g m.u = 0 := by tens_ring [t]
  rw [Vacuum, aux, t0, zero_mul, zero_smul]

theorem Sol.smul {b} {s} (r : Sol D m b) (hs : ∀ i, D i s = 0) : Sol D m (s • b) where
  sym := symm_mmap (s * ·) r.sym
  vacuum := r.vacuum
  lin := by rw [D.dRic_smul _ _ _ hs, r.lin, smul_zero]

end

/-! ## Passage of differential geometry -/

/-- Zero derivatives. -/
def still : Diff ι R where
  D _ _ := 0
  add _ _ _ := by simp
  mul _ _ _ := by simp
  swap _ _ _ := rfl

/-- Compatibility under derivatives. -/
abbrev Hom (D : Diff ι R) (P : Diff ι S) (f : R →+* S) : Prop :=
  ∀ i x, f (D i x) = P i (f x)

omit [Algebra ℚ R] [Algebra ℚ S] in
lemma hom_still (f : R →+* S) : Hom (ι := Unit) still still f :=
  fun _ _ => map_zero _

/-- Binary relation compatible with differential algebra operations. -/
structure RLink (D : Diff ι R) (P : Diff ι S) where
  rel : R → S → Prop
  add {x a y b} : rel x a → rel y b → rel (x+y) (a+b)
  mul {x a y b} : rel x a → rel y b → rel (x*y) (a*b)
  rat (q) : rel (algebraMap ℚ R q) (algebraMap ℚ S q)
  deriv (i) {x a} : rel x a → rel (D i x) (P i a)

/-- Partial map presented relationally: the relation is compatible with
differential algebra operations and the target is unique when defined. -/
structure RPass (D : Diff ι R) (P : Diff ι S) extends RLink D P where
  uniq : ∀ {x a b}, rel x a → rel x b → a = b

namespace RLink

section
variable {D : Diff ι R} {P : Diff ι S} (p : RLink D P)

variable {x y : R} {a b : S}

theorem zero : p.rel 0 0 := by simpa using p.rat 0
theorem one : p.rel 1 1 := by simpa using p.rat 1
theorem two : p.rel 2 2 := by simpa only [map_ofNat] using p.rat 2

theorem neg (hx : p.rel x a) : p.rel (-x) (-a) := by
  simpa using p.mul (p.rat (-1)) hx

theorem sub (hx : p.rel x a) (hy : p.rel y b) : p.rel (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using p.add hx (p.neg hy)

variable {κ : Type}

abbrev vec (k : κ → R) (l : κ → S) := ∀ i, p.rel (k i) (l i)
abbrev mat (g : κ → κ → R) (h : κ → κ → S) := ∀ i j, p.rel (g i j) (h i j)
abbrev metric (m : GPair R) (n : GPair S) := p.mat m.g n.g ∧ p.mat m.u n.u

theorem delta [DecidableEq κ] (i j : κ) :
    p.rel (if i = j then 1 else 0) (if i = j then 1 else 0) :=
  if h : i = j then by rw [ite_eq_left h, ite_eq_left h]; exact p.one
  else by rw [ite_eq_right h, ite_eq_right h]; exact p.zero

variable [Fintype κ]

theorem sum {k : κ → R} {l} (hk : p.vec k l) : p.rel (∑ i, k i) (∑ i, l i) :=
  Finset.sum_hom_rel p.zero fun i _ _ => p.add (hk i)

theorem dot {k t : κ → R} {l s} (hk : p.vec k l) (ht : p.vec t s) :
    p.rel (k ⬝ᵥ t) (l ⬝ᵥ s) :=
  p.sum fun i => p.mul (hk i) (ht i)

theorem mv {g : κ → κ → R} {h k l} (hg : p.mat g h) (hk : p.vec k l) :
    p.vec (mv g k) (mv h l) :=
  fun i => p.dot (hg i) hk

theorem bil {g : κ → κ → R} {h k l k' l'} (hg : p.mat g h)
    (hk : p.vec k k') (hl : p.vec l l') :
    p.rel (Diff.bil g k l) (Diff.bil h k' l') :=
  p.sum fun i => p.sum fun j => p.mul (p.mul (hg i j) (hk i)) (hl j)

variable {u b₀ : κ → κ → R} {u' b' : κ → κ → S}

theorem trace (hu : p.mat u u') (hb : p.mat b₀ b') :
    p.rel (trace u b₀) (trace u' b') :=
  p.sum fun i => p.dot (hu i) (hb i)

theorem dInv (hu : p.mat u u') (hb : p.mat b₀ b') :
    p.mat (dInv u b₀) (dInv u' b') :=
  fun i j => p.neg <| p.sum fun a => p.sum fun c =>
    p.mul (p.mul (hu i a) (hb a c)) (hu c j)

end

/-! Passage relations lift through dual numbers and jets. -/

section
variable {D : Diff ι R} {P : Diff ι S} (p : RLink D P)

def dual : RLink D.onDual P.onDual where
  rel x y := p.rel x.fst y.fst ∧ p.rel x.snd y.snd
  add hx hy := ⟨p.add hx.1 hy.1, p.add hx.2 hy.2⟩
  mul hx hy := ⟨p.mul hx.1 hy.1, by
    rw [DualNumber.snd_mul, DualNumber.snd_mul]
    exact p.add (p.mul hx.1 hy.2) (p.mul hx.2 hy.1)⟩
  rat q := ⟨p.rat q, p.zero⟩
  deriv i _ _ h := ⟨p.deriv i h.1, p.deriv i h.2⟩

def jets : RLink D.onJets P.onJets := p.dual.dual

theorem jets_iff {x : Jet R} {y : Jet S} :
    p.jets.rel x y ↔
      p.rel (jb x) (jb y) ∧ (∀ c, p.rel (js c x) (js c y)) ∧ p.rel (jc x) (jc y) :=
  ⟨fun h => ⟨h.1.1, fun | false => h.2.1 | true => h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1 true⟩, h.2.1 false, h.2.2⟩⟩

end

/-! Naturality. -/

section
variable [Fintype ι] {D : Diff ι R} {P : Diff ι S} (p : RLink D P)
  {g u b : ι → ι → R} {g' u' b' : ι → ι → S}

theorem lie {v v'} (hv : p.vec v v') (hg : p.mat g g') :
    p.mat (D.lie v g) (P.lie v' g') :=
  fun i j => p.sum fun k =>
    p.add (p.add (p.mul (hv k) (p.deriv k (hg i j)))
      (p.mul (p.deriv i (hv k)) (hg k j))) (p.mul (p.deriv j (hv k)) (hg i k))

variable (hg : p.mat g g') (hu : p.mat u u')
include hg hu

theorem christ (k i j) : p.rel (D.christ g u k i j) (P.christ g' u' k i j) :=
  p.sum fun l =>
    p.mul (p.mul (hu k l) (p.sub
      (p.add (p.deriv i (hg j l)) (p.deriv j (hg i l)))
      (p.deriv l (hg i j)))) (p.rat _)

theorem nabla1 {v v'} (hv : p.vec v v') :
    p.mat (D.nabla1 g u v) (P.nabla1 g' u' v') :=
  fun i j => p.sub (p.deriv i (hv j)) (p.sum fun a => p.mul (p.christ hg hu a i j) (hv a))

theorem nabla2 (hb : p.mat b b') (i j k) :
    p.rel (D.nabla2 g u b i j k) (P.nabla2 g' u' b' i j k) :=
  p.sub (p.deriv i (hb j k)) (p.sum fun a =>
    p.add (p.mul (p.christ hg hu a i j) (hb a k))
      (p.mul (p.christ hg hu a i k) (hb j a)))

theorem div2 (hb : p.mat b b') :
    p.vec (D.div2 g u b) (P.div2 g' u' b') :=
  fun k => p.trace hu (fun i j => p.nabla2 hg hu hb i j k)

theorem ric : p.mat (D.ric g u) (P.ric g' u') :=
  let h := p.christ hg hu
  fun i j => p.sum fun k =>
    p.add (p.sub (p.deriv k (h k j i)) (p.deriv j (h k k i))) (p.sum fun c =>
      p.sub (p.mul (h k k c) (h c j i)) (p.mul (h k j c) (h c k i)))

theorem dRic (hb : p.mat b b') :
    p.mat (D.dRic g u b) (P.dRic g' u' b') := by
  have g2 : p.dual.mat (dual2 g b) (dual2 g' b') := fun i j => ⟨hg i j, hb i j⟩
  have u2 : p.dual.mat (dual2 u (Diff.dInv u b)) (dual2 u' (Diff.dInv u' b')) :=
    fun i j => ⟨hu i j, p.dInv hu hb i j⟩
  have r := p.dual.ric g2 u2
  rw [ric_dual, ric_dual] at r
  exact fun i j => (r i j).2

end

end RLink

/-! Passage of equations. -/

namespace RPass

section
variable {D : Diff ι R} {P : Diff ι S} (p : RPass D P)

def dual : RPass D.onDual P.onDual where
  toRLink := p.toRLink.dual
  uniq hx hy := TrivSqZeroExt.ext (p.uniq hx.1 hy.1) (p.uniq hx.2 hy.2)

def jets : RPass D.onJets P.onJets := p.dual.dual

variable {x y : R} {a b : S} {κ : Type}

theorem eq (e : x = y) (hx : p.rel x a) (hy : p.rel y b) : a = b :=
  p.uniq hx (e.symm ▸ hy)

theorem symmetry {g : κ → κ → R} {h} (hg : p.mat g h) (hs : Symm g) : Symm h :=
  fun i j => p.eq (hs ..) (hg i j) (hg j i)

variable [Fintype κ]

theorem pair [DecidableEq κ] {g u : κ → κ → R} {h v} (hg : p.mat g h) (hu : p.mat u v)
    (m : Pair g u) : Pair h v where
  symm := p.symmetry hg m.symm
  symm_inv := p.symmetry hu m.symm_inv
  mul i j := p.eq (m.mul i j) (p.sum fun a => p.mul (hg i a) (hu a j)) (p.delta i j)

end

variable {D : Diff i4 R} {P : Diff i4 S} (p : RPass D P)
  {m : GPair R} {n : GPair S} {b : M4 R} {b' : M4 S}

theorem vacuum (hm : p.metric m n) (r : Vacuum D m) : Vacuum P n := by
  funext i j
  exact p.eq (congrFun (congrFun r i) j) (p.ric hm.1 hm.2 i j) p.zero

theorem sol (hm : p.metric m n) (hb : p.mat b b') (r : Sol D m b) : Sol P n b' where
  sym := p.symmetry hb r.sym
  vacuum := p.vacuum hm r.vacuum
  lin := by
    funext i j
    exact p.eq (congrFun (congrFun r.lin i) j) (p.dRic hm.1 hm.2 hb i j) p.zero

end RPass

namespace Hom
variable {D : Diff ι R} {P : Diff ι S} {f : R →+* S} (h : Hom D P f)

def pass (h : Hom D P f) : RPass D P where
  rel x y := f x = y
  add := by rintro _ _ _ _ rfl rfl; exact map_add ..
  mul := by rintro _ _ _ _ rfl rfl; exact map_mul ..
  rat := f.map_rat_algebraMap
  deriv := by rintro _ _ _ rfl; exact h ..
  uniq h₁ h₂ := h₁.symm.trans h₂

theorem metric (m : GPair R) : h.pass.metric m (m.map f) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end Hom

section
variable {D : Diff i4 R} {P : Diff i4 S} {f : R →+* S}
  {m : GPair R} {w : M4 R}

theorem Vacuum.map (h : Vacuum D m) (hf : Hom D P f) : Vacuum P (m.map f) :=
  hf.pass.vacuum (hf.metric m) h

theorem Sol.map (h : Sol D m w) (hf : Hom D P f) : Sol P (m.map f) (mmap f w) :=
  hf.pass.sol (hf.metric m) (fun _ _ => rfl) h

theorem Hom.lie (hf : Hom D P f) (v : V4 R) (g : M4 R) :
    mmap f (D.lie v g) = P.lie (vmap f v) (mmap f g) :=
  funext fun i => funext fun j => hf.pass.lie (fun _ => rfl) (fun _ _ => rfl) i j

end

/-! ## Dual numbers and solutions -/

section
open TrivSqZeroExt
variable {D : Diff i4 R} {m : GPair R} {w : M4 R}

def GPair.dual (m : GPair R) (hs : Symm w) : GPair R[ε] where
  g i j := ⟨m.g i j, w i j⟩
  u i j := ⟨m.u i j, dInv m.u w i j⟩
  pair := by exact m.pair.dual hs

theorem vacuum_dual {hs : Symm w} :
    Vacuum D.onDual (m.dual hs) ↔ Sol D m w := by
  change D.onDual.ric (dual2 _ _) (dual2 _ _) = 0 ↔ _
  rw [ric_dual]
  constructor
  · intro h
    exact ⟨hs, congrArg (mmap fst) h, congrArg (mmap snd) h⟩
  · intro h
    rw [h.vacuum, h.lin]; rfl

variable (n : GPair R[ε])

abbrev GPair.snd (n : GPair R[ε]) := mmap TrivSqZeroExt.snd n.g

omit [Algebra ℚ R] in
theorem GPair.sym_snd : Symm n.snd := symm_mmap _ n.pair.symm

theorem GPair.dual_eta : (n.map db).dual n.sym_snd = n := ext rfl

theorem GPair.snd_u : mmap TrivSqZeroExt.snd n.u = dInv (n.map db).u n.snd :=
  congrArg (fun p => mmap TrivSqZeroExt.snd p.u) n.dual_eta.symm

theorem Vacuum.sol (h : Vacuum D.onDual n) : Sol D (n.map db) n.snd :=
  (vacuum_dual (hs := n.sym_snd)).mp (n.dual_eta.symm ▸ h)

section
omit [Algebra ℚ R]
theorem hom_db (d : Diff ι R) : Hom d.onDual d db := fun _ _ => rfl
theorem hom_jb (d : Diff ι R) : Hom d.onJets d jb := fun _ _ => rfl
theorem hom_jslice (d : Diff ι R) (c) :
    Hom d.onJets d.onDual (jslice c) := fun _ _ => jslice_d ..
end

/-- First variation of the squared norm of a covector (metric varies too). -/
theorem norm_snd (q : V4 R[ε]) :
    let l := (n.map db).sharp (vmap db q)
    (bil n.u q q).snd = 2 * (l ⬝ᵥ vmap snd q) - bil n.snd l l := by
  have u (i j) := congrFun (congrFun n.snd_u i) j
  simp only [GPair.map_u, mmap, dInv, show ⇑(db (R := R)) = fst from rfl] at u
  simp only [GPair.sharp, bil, dotProduct, mv, snd_sum, DualNumber.snd_mul, fst_mul,
    vmap, u, GPair.map_u, mmap, show ⇑(db (R := R)) = fst from rfl]
  tens_ring [fun i j => congrArg fst (n.pair.symm_inv i j)]

omit [Algebra ℚ R] in
theorem lie_snd (D : Diff i4 R) {v : V4 R[ε]} (vz : ∀ i, (v i).fst = 0) (g : M4 R[ε]) :
    mmap snd (D.onDual.lie v g) = D.lie (vmap snd v) (mmap fst g) := by
  funext i j
  simp [Diff.lie, snd_sum, vz]

variable {n} {w : M4 R[ε]}

/-- Exchange perturbation with dark linearization. -/
theorem Sol.switch (h : Sol D.onDual n w) :
    Sol D.onDual ((n.map db).dual (h.map (hom_db D)).sym)
      (fun i j => ⟨(n.g i j).snd, (w i j).snd⟩) := by
  let m : GPair R[ε][ε] := (n.dual h.sym).map (Jet.swing (R := R))
  have hm : Vacuum D.onDual.onDual m := ((vacuum_dual (hs := h.sym)).mpr h).map (fun _ _ => rfl)
  have eq : m.map db = (n.map db).dual (h.map (hom_db D)).sym := GPair.ext rfl
  rw [← eq]
  exact hm.sol _

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
