module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Time
public import OAI.NumberTheory.HeckeWeil.T.Generator

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT
open OAI.NumberTheory.HeckeWeil.G
open OAI.NumberTheory.HeckeWeil.T (Gen)
open scoped Kronecker
open scoped Classical

structure Spin (A : frame) (K : Type) where
  mat : ∀ y, Matrix (A y) (A y) K
  inv : ∀ y, Matrix (A y) (A y) K
  score : ∀ y, A y → ℝ

abbrev Blend (A : frame) := Spin A ℚ

namespace Spin

variable {A B : frame} {K L : Type} [Field K] [Field L]

structure Valid (x : Spin A K) : Prop where
  mi (y : Y) [DecidableEq (A y)] : x.mat y * x.inv y = 1
  im (y : Y) [DecidableEq (A y)] : x.inv y * x.mat y = 1
  bound : ∃ b, ∀ y i, |x.score y i| ≤ b

structure Light (x : Spin A K) : Prop extends x.Valid where
  entries : ∃ s : Finset K, ∀ y i j, x.mat y i j ∈ s ∧ x.inv y i j ∈ s

def tensor (x : Spin A K) (z : Spin B K) : Spin (A ▣ B) K where
  mat y := x.mat y ⊗ₖ z.mat y
  inv y := x.inv y ⊗ₖ z.inv y
  score y p := x.score y p.1 + z.score y p.2

def map (x : Spin A K) (f : K →+* L) : Spin A L where
  mat y := (x.mat y).map f
  inv y := (x.inv y).map f
  score := x.score

def dilate (x : Spin A K) (c : ℝ) : Spin A K :=
  { x with score := fun y i => c * x.score y i }

def trivial (A : frame) (K : Type) [Field K] : Spin A K where
  mat _ := 1
  inv _ := 1
  score _ _ := 0

def lane (x : Spin A K) (f : K →+* L) (i : Coord) : Gen L (input A i) where
  X := input A i
  view := .atom 0 _
  sep := fun _ _ h => h _ rfl
  s := x.score i.toY
  hs := .site 0 fun _ _ h => congrArg _ (h rfl)
  T := (x.mat i.toY).map f

def act (x : Spin A K) (f : K →+* L) (t : ℝ) (i : Coord) : Gen L (input A i) :=
  (x.dilate t).lane f i

theorem Valid.mk_mi (x : Spin A K) [dec : ∀ y : Y, DecidableEq (A y)]
    (hmi : ∀ y, x.mat y * x.inv y = 1) (bound : ∃ b, ∀ y i, |x.score y i| ≤ b) :
    x.Valid := by
  have mi (y) [d : DecidableEq (A y)] : x.mat y * x.inv y = 1 := by
    obtain rfl : d = dec y := Subsingleton.elim _ _
    exact hmi y
  exact ⟨mi, fun y _ => mul_eq_one_comm.mp (mi y), bound⟩

theorem Valid.tensor {x : Spin A K} {z : Spin B K} (hx : x.Valid) (hz : z.Valid) :
    (x.tensor z).Valid := by
  let : ∀ y, DecidableEq ((A ▣ B) y) := fun y =>
    inferInstanceAs (DecidableEq (A y × B y))
  apply mk_mi
  · intro y
    dsimp [Spin.tensor]
    rw [← Matrix.mul_kronecker_mul, hx.mi, hz.mi, Matrix.one_kronecker_one]
  · obtain ⟨a, ha⟩ := hx.bound
    obtain ⟨b, hb⟩ := hz.bound
    exact ⟨a + b, fun y p => (abs_add_le _ _).trans (add_le_add (ha y p.1) (hb y p.2))⟩

theorem Light.tensor {x : Spin A K} {z : Spin B K} (hx : x.Light) (hz : z.Light) :
    (x.tensor z).Light := by
  obtain ⟨s, hs⟩ := hx.entries
  obtain ⟨t, ht⟩ := hz.entries
  refine ⟨hx.toValid.tensor hz.toValid, Finset.image₂ (· * ·) s t, fun y i j => ?_⟩
  obtain ⟨a,b⟩ := hs y i.1 j.1
  obtain ⟨c,d⟩ := ht y i.2 j.2
  exact ⟨Finset.mem_image₂_of_mem a c, Finset.mem_image₂_of_mem b d⟩

theorem Valid.map {x : Spin A K} (hx : x.Valid) (f : K →+* L) :
    (x.map f).Valid := by
  refine mk_mi _ (fun y => ?_) hx.bound
  dsimp [Spin.map]
  rw [← Matrix.map_mul, hx.mi]
  exact Matrix.map_one _ f.map_zero f.map_one

theorem Light.map {x : Spin A K} (hx : x.Light) (f : K →+* L) :
    (x.map f).Light := by
  obtain ⟨s,hs⟩ := hx.entries
  refine ⟨hx.toValid.map f, s.image f, fun y i j => ?_⟩
  exact ⟨Finset.mem_image_of_mem _ (hs y i j).1, Finset.mem_image_of_mem _ (hs y i j).2⟩

theorem Valid.dilate {x : Spin A K} (hx : x.Valid) (c : ℝ) :
    (x.dilate c).Valid := by
  obtain ⟨a,ha⟩ := hx.bound
  refine ⟨hx.mi, hx.im, |c| * a, fun y i => ?_⟩
  dsimp [Spin.dilate]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ha _ _) (abs_nonneg _)

theorem Light.dilate {x : Spin A K} (hx : x.Light) (c : ℝ) :
    (x.dilate c).Light :=
  ⟨hx.toValid.dilate _, hx.entries⟩

theorem light_trivial (A : frame) (K : Type) [Field K] : (trivial A K).Light := by
  refine ⟨.mk_mi _ (fun y => one_mul _) ⟨0,fun _ _ => le_of_eq (abs_zero)⟩,
          {0,1}, fun y i j => ?_⟩
  dsimp [Spin.trivial, Matrix.one_apply]
  split <;> simp

end Spin
end OAI.NumberTheory.BSD.RADCOM.CT
