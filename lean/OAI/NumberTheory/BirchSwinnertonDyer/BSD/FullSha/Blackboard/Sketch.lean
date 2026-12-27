module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Blackboard fixed geometry

Our good model is an abelian scheme with coordinates and quartic duplication
laws. Arithmetic Surface-bridge in a separate API. Test rings in Type 0.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD.Common

namespace BSD.FullSha.Blackboard


open MvPolynomial

structure Sketch (O : Type) [CommRing O] (n : ℕ) where
  G : GS O
  proper : IsProper G.scheme.hom
  smooth : G.IsSmooth
  conn : G.GeomConnected
  un : IsUnit (2 : O)
  σ : G.space ⟶ PS O (Fin n)
  sep {R : Type} [CommRing R] [IsLocalRing R] (i : O →+* R) :
    Function.Injective (σ.app i)
  D : Fin n → MvPolynomial (Fin n) O
  quartic (k) : (D k).IsHomogeneous 4
  dup {R : Type} [CommRing R] [IsLocalRing R] (i : O →+* R) (x : G.pt i)
    (a : Fin n → R) (ha : PS.Point.Coords (σ.app i x) a) :
    PS.Point.Coords (σ.app i ((2 : ℕ) • x)) (fun k => eval₂ i a (D k))

namespace Sketch

attribute [instance] proper smooth conn

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
variable {n g : ℕ} (M : Sketch O n)
variable {i : O →+* R} {i' : O →+* S}

def bc (i : O →+* R) : Sketch R n where
  G := M.G.bc i
  proper :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (M.G.space.isPullback_bc i) M.proper
  smooth := by infer_instance
  conn := by infer_instance
  un := by simpa only [map_ofNat] using M.un.map i
  σ := M.σ.bc i
  sep j := M.sep (j.comp i)
  D k := (M.D k).map i
  quartic k := (M.quartic k).map i
  dup j x a ha := by
    simp only [eval₂_map]
    exact M.dup (j.comp i) x a ha

def ps (x : M.G.pt i) : PS.Point (Fin n) R := M.σ.app i x

lemma ps_map (f : R →+* S) (h : f.comp i = i') (x : M.G.pt i) :
    M.ps (M.G.map f h x) = (M.ps x).map f :=
  M.σ.naturality f h x

def Coords (x : M.G.pt i) (a : Fin n → R) : Prop := (M.ps x).Coords a

theorem exists_coords [IsLocalRing R] (x : M.G.pt i) :
    ∃ a, M.Coords x a := by
  obtain ⟨t, ht⟩ := (M.ps x).exists_inChart
  exact ⟨_,ht.coords⟩

def coords [IsLocalRing R] (x : M.G.pt i) : Fin n → R := (M.exists_coords x).choose

lemma coords_coords [IsLocalRing R] (x : M.G.pt i) : M.Coords x (M.coords x) :=
  (M.exists_coords x).choose_spec

variable {M} {x y : M.G.pt i} {a a' b : Fin n → R}

namespace Coords

variable (ha : M.Coords x a)
include ha

lemma ps : (M.ps x).Coords a := ha

lemma map (f : R →+* S) (h : f.comp i = i') :
    M.Coords (M.G.map f h x) (f ∘ a) := by
  rw [Coords, ps_map]
  exact ha.ps.map f

lemma unique [IsLocalRing R] (hy : M.Coords y a) : x = y := M.sep i (ha.ps.unique hy.ps)

lemma exists_unit [IsLocalRing R] : ∃ k, IsUnit (a k) := by
  obtain ⟨k,h⟩ := (M.ps x).exists_inChart
  exact ⟨_, (ha.ps.inChart_iff k).mp h⟩

lemma smul {c : R} (hc : IsUnit c) : M.Coords x (c • a) := by
  simpa [LineMod.Frame.coord_smul, ha.ps.frame_coord] using!
    (M.ps x).coords_frame (hc.unit⁻¹ • ha.ps.frame)

lemma assoc (ha' : M.Coords x a') : ∃ c : R, IsUnit c ∧ a' = c • a := by
  let u : Rˣ := ha'.ps.frame.ratio ha.ps.frame
  have h : u • ha.ps.frame = _ := ha'.ps.frame.ratio_smul _
  refine ⟨(↑u⁻¹ : R),Units.isUnit _, funext fun k => ?_⟩
  rw [← ha'.ps.frame_coord k, ← h, LineMod.Frame.coord_smul, ha.ps.frame_coord]
  rfl

end Coords

/-- A linear form trivializes the line at this point (with coordinates assumed available). -/
def Frame (M : Sketch O n) (b : Fin n → R) (x : M.G.pt i) : Prop :=
  ∃ a, M.Coords x a ∧ IsUnit (b ⬝ᵥ a)

lemma Coords.frame_iff (ha : M.Coords x a) : M.Frame b x ↔ IsUnit (b ⬝ᵥ a) := by
  refine ⟨?_,fun h => ⟨a,ha,h⟩⟩
  rintro ⟨a',ha', hb⟩
  obtain ⟨c,_,rfl⟩ := ha.assoc ha'
  rw [dotProduct_smul, smul_eq_mul, IsUnit.mul_iff] at hb
  exact hb.2

lemma Frame.unit (hb : M.Frame b x) (ha : M.Coords x a) : IsUnit (b ⬝ᵥ a) :=
  ha.frame_iff.mp hb

lemma Frame.map (hb : M.Frame b x) (f : R →+* S) (h : f.comp i = i') :
    M.Frame (f ∘ b) (M.G.map f h x) := by
  obtain ⟨a,ha,hba⟩ := hb
  refine ⟨_, ha.map f h,?_⟩
  rw [← f.map_dotProduct]
  exact hba.map f

lemma frame_map_iff [IsLocalRing R] (f : R →+* S) [IsLocalHom f] (h : f.comp i = i') :
    M.Frame (f ∘ b) (M.G.map f h x) ↔ M.Frame b x := by
  obtain ⟨a,ha⟩ := M.exists_coords x
  rw [(ha.map f h).frame_iff, ha.frame_iff, ← f.map_dotProduct, isUnit_map_iff]

/-- Projective ratio of two linear forms (junk unless denominator frames). -/
def ratio (M : Sketch O n) [IsLocalRing R] (L b : Fin n → R) (x : M.G.pt i) : R :=
  (L ⬝ᵥ M.coords x) * Ring.inverse (b ⬝ᵥ M.coords x)

lemma ratio_mul [IsLocalRing R] (hb : M.Frame b x) (ha : M.Coords x a)
    (L : Fin n → R) : M.ratio L b x * (b ⬝ᵥ a) = L ⬝ᵥ a := by
  obtain ⟨c,_,rfl⟩ := (M.coords_coords x).assoc ha
  rw [ratio,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_left_comm,mul_assoc,Ring.inverse_mul_cancel _ (hb.unit (M.coords_coords x)),mul_one]

lemma map_ratio [IsLocalRing R] [IsLocalRing S] (hb : M.Frame b x)
    (f : R →+* S) (h : f.comp i = i') (L : Fin n → R) :
    f (M.ratio L b x) = M.ratio (f ∘ L) (f ∘ b) (M.G.map f h x) := by
  obtain ⟨a,ha⟩ := M.exists_coords x
  apply ((hb.map f h).unit (ha.map f h)).mul_right_cancel
  rw [ratio_mul (hb.map f h) (ha.map f h), ← f.map_dotProduct, ← map_mul, ratio_mul hb ha,
    f.map_dotProduct]

variable (M)

/-- A linear system and split fibre. -/
structure Pins (g : ℕ) where
  dim {K : Type} [Field K] (i : O →+* K) : (M.G.bc i).dim = g
  r : ℕ
  pos : 0 < r
  W : Fin r → M.G.pt (RingHom.id O)
  f : Option (Fin g) → Fin n → O
  sep {R : Type} [CommRing R] [IsLocalRing R] (i : O →+* R) :
    Function.Injective (fun j => M.G.map (g := i) i rfl (W j))
  free {R : Type} [CommRing R] [IsLocalRing R] (i : O →+* R)
      (x : M.G.pt i) (a) (ha : M.Coords x a) :
    ∃ t, IsUnit ((i ∘ f t) ⬝ᵥ a)
  cut {R : Type} [CommRing R] [IsLocalRing R] (i : O →+* R)
      (x : M.G.pt i) (a) (ha : M.Coords x a) :
    (IsUnit ((i ∘ f none) ⬝ᵥ a) ∧ ∀ t, (i ∘ f (some t)) ⬝ᵥ a = 0) ↔
      ∃ j, x = M.G.map i rfl (W j)

namespace Pins

variable {M} (P : M.Pins g)

def atPt (i : O →+* R) (j : Fin P.r) : M.G.pt i :=
  M.G.map i rfl (P.W j)

@[simp] lemma map_atPt (f : R →+* S) (h : f.comp i = i') (j : Fin P.r) :
    M.G.map f h (P.atPt i j) = P.atPt i' j := by
  subst i'
  exact M.G.map_map i rfl f rfl (P.W j)

def bc (i : O →+* R) : (M.bc i).Pins g where
  dim j := P.dim (j.comp i)
  r := P.r
  pos := P.pos
  W := P.atPt i
  f t := i ∘ P.f t
  sep j := by
    change Function.Injective (fun t => M.G.map (g := j.comp i) j rfl (P.atPt i t))
    simp_rw [map_atPt]
    exact P.sep (j.comp i)
  free j := P.free (j.comp i)
  cut j x a ha := by
    change _ ↔ ∃ t, x = M.G.map (g := j.comp i) j rfl (P.atPt i t)
    simp_rw [map_atPt]
    exact P.cut (j.comp i) x a ha

end Pins

/-- At the level i all homogeneous polynomials of degree m are linear
combinations of a list, as functions on points with coordinates
in arbitrary local algebras over the level. -/
def Bounds (i : O →+* R) (g r c : ℕ) : Prop :=
  ∀ m : ℕ, ∃ L : Fin (r * (m+c+g).choose g) → MvPolynomial (Fin n) R,
    (∀ t, (L t).IsHomogeneous m) ∧
    ∀ p : MvPolynomial (Fin n) R, p.IsHomogeneous m →
    ∃ b : Fin (r * (m+c+g).choose g) → R,
      ∀ {S : Type} [CommRing S] [IsLocalRing S] (f : R →+* S)
        (x : M.G.pt (f.comp i)) (a), M.Coords x a →
      eval₂ f a p = ∑ t, f (b t) * eval₂ f a (L t)

end Sketch

/-- d as function of its log base two. -/
def stride (s : ℕ) : ℕ := 2 ^ s

/-- Columns are indexed by words of a given low and high length. -/
abbrev Word (n s k j : ℕ) :=
  (Fin (stride s ^ 2 * k) → Fin n) × (Fin j → Fin n)

namespace Sketch
variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
variable {n s k j : ℕ} (M : Sketch O n)
variable {i : O →+* R} {i' : O →+* S}

lemma eval₂_scale {ι : Type} {q : ℕ} {p : MvPolynomial ι O} (hp : p.IsHomogeneous q)
    (i : O →+* R) (a : ι → R) (c : R) :
    eval₂ i (c • a) p = c ^ q * eval₂ i a p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ t ∈ m.support, m t = q := by
    simpa [Finsupp.weight,Finsupp.linearCombination_apply, Finsupp.sum] using hp (mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hm',mul_left_comm]

def iter : ℕ → Fin n → MvPolynomial (Fin n) O
  | 0 => X
  | s+1 => fun t => bind₁ (iter s) (M.D t)

lemma iter_homog (s : ℕ) (t) : (M.iter s t).IsHomogeneous (stride s ^ 2) := by
  induction s generalizing t with
  | zero => exact isHomogeneous_X O t
  | succ s ih =>
    rw [iter, show stride (s+1) ^ 2 = stride s ^ 2 * 4 by unfold stride; ring]
    exact (M.quartic t).eval₂ _ _ (fun c => isHomogeneous_C _ c) ih

def jump (s : ℕ) (i : O →+* R) (a : Fin n → R) (t : Fin n) : R :=
  eval₂ i a (M.iter s t)

@[simp] lemma jump_zero (a : Fin n → R) : M.jump 0 i a = a := by
  ext; simp [jump, iter]

lemma jump_succ (s) (a : Fin n → R) (t) :
    M.jump (s+1) i a t = eval₂ i (M.jump s i a) (M.D t) :=
  eval₂Hom_bind₁ i a _ _

lemma jump_smul (a : Fin n → R) (c : R) :
    M.jump s i (c • a) = c ^ (stride s ^ 2) • M.jump s i a :=
  funext fun t => eval₂_scale (M.iter_homog s t) i a c

lemma Coords.jump [IsLocalRing R] {M : Sketch O n} {x : M.G.pt i} {a}
    (ha : M.Coords x a) (s) : M.Coords (stride s • x) (M.jump s i a) := by
  induction s with
  | zero => simpa [stride] using ha
  | succ s ih =>
    rw [show stride (s+1) = 2 * stride s by simp [stride,pow_succ'],mul_smul]
    rw [show _ = _ from funext (M.jump_succ (i := i) s a)]
    exact M.dup i _ _ ih

/-- Numerator column as polynomial. -/
def num (w : Word n s k j) : MvPolynomial (Fin n) O :=
  (∏ t, X (w.1 t)) * ∏ t, M.iter s (w.2 t)

lemma num_homog (w : Word n s k j) :
    (M.num w).IsHomogeneous (stride s ^ 2 * (j+k)) := by
  have hlo := IsHomogeneous.prod Finset.univ _ _ (fun t _ => isHomogeneous_X O (w.1 t))
  have hhi := IsHomogeneous.prod Finset.univ _ _ (fun t _ => M.iter_homog s (w.2 t))
  rw [num,mul_add,add_comm,mul_comm _ j]
  simpa using hlo.mul hhi

lemma eval₂_num (w : Word n s k j) (a : Fin n → R) :
    eval₂ i a (M.num w) = (∏ t, a (w.1 t)) * ∏ t, M.jump s i a (w.2 t) := by
  simp [num, eval₂_prod, jump]

variable [IsLocalRing R] [IsLocalRing S]

/-- Blackboard column at a point; junk unless b frames at the d-multiple. -/
def column (b : Fin n → R) (w : Word n s k j) (x : M.G.pt i) : R :=
  eval₂ i (M.coords x) (M.num w) *
    Ring.inverse ((b ⬝ᵥ M.jump s i (M.coords x)) ^ (j+k))

variable {M} {x : M.G.pt i} {a b : Fin n → R}

lemma column_mul (hb : M.Frame b (stride s • x)) (ha : M.Coords x a)
    (w : Word n s k j) :
    M.column b w x * (b ⬝ᵥ M.jump s i a) ^ (j+k) = eval₂ i a (M.num w) := by
  obtain ⟨c,_,rfl⟩ := (M.coords_coords x).assoc ha
  have hu := hb.unit ((M.coords_coords x).jump s)
  rw [column,jump_smul,dotProduct_smul,smul_eq_mul,mul_pow, ← pow_mul,
    eval₂_scale (M.num_homog w), mul_left_comm, mul_assoc,
    Ring.inverse_mul_cancel _ (hu.pow _), mul_one]

lemma map_column (hb : M.Frame b (stride s • x)) (f : R →+* S)
    (h : f.comp i = i') (w : Word n s k j) :
    f (M.column b w x) = M.column (f ∘ b) w (M.G.map f h x) := by
  obtain ⟨a,ha⟩ := M.exists_coords x
  apply (((hb.unit (ha.jump s)).pow (j+k)).map f).mul_right_cancel
  have hb' := hb.map f h
  rw [map_nsmul] at hb'
  subst i'
  rw [← map_mul, column_mul hb ha, eval₂_comp_left, map_pow, f.map_dotProduct,
      show f ∘ M.jump s i a = M.jump s (f.comp i) (f ∘ a)
        from funext (fun _ => eval₂_comp_left _ _ _ _),
      column_mul hb' (ha.map f rfl)]

end Sketch

namespace Sketch
variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
variable {n s k j : ℕ} (M : Sketch O n)

lemma bc_iter (i : O →+* R) (s : ℕ) (t : Fin n) :
    (M.bc i).iter s t = (M.iter s t).map i := by
  induction s generalizing t with
  | zero => simp [iter]
  | succ s ih =>
    rw [iter,iter,map_bind₁,funext ih]
    rfl

lemma bc_jump (i : O →+* R) (f : R →+* S) (a : Fin n → S) :
    (M.bc i).jump s f a = M.jump s (f.comp i) a := by
  ext; rw [jump,jump,bc_iter,eval₂_map]

lemma bc_num (i : O →+* R) (w : Word n s k j) :
    (M.bc i).num w = (M.num w).map i := by
  simp [num,bc_iter]

lemma bc_column (i : O →+* R) [IsLocalRing S] {f : R →+* S}
    (b : Fin n → S) (w : Word n s k j) (x : (M.bc i).G.pt f) :
    (M.bc i).column b w x = M.column (i := f.comp i) b w x := by
  rw [column,column,bc_jump,bc_num,eval₂_map]
  rfl

end Sketch
end BSD.FullSha.Blackboard

end OAI.NumberTheory.BirchSwinnertonDyer
