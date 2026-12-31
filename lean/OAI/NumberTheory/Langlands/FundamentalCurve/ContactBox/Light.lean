module

public import OAI.NumberTheory.Langlands.Profile.Trim
public import OAI.NumberTheory.Langlands.Profile.Interaction
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-! Light profiles are our continuous tests. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory Filter TimeGroup Topology

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K]

def lights (K : Type) [TopologicalSpace K] [MeasurableSpace K] :
    AddSubmonoid (Profile K) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' {_ _} := Continuous.add

def Light (K : Type) [TopologicalSpace K] [MeasurableSpace K] := ↥(lights K)

namespace Light

instance : AddCommMonoid (Light K) := inferInstanceAs (AddCommMonoid ↥(lights K))
instance : PartialOrder (Light K) := inferInstanceAs (PartialOrder ↥(lights K))

def pr (F : Light K) : Profile K := F.1

instance : CoeFun (Light K) (fun _ => TimeGroup K → ℝ) := ⟨fun F => F.pr⟩

variable (F G : Light K)

@[ext] theorem ext {F G : Light K} (h : ∀ z, F z = G z) : F = G :=
  Subtype.ext (Profile.ext h)

@[fun_prop] theorem continuous : Continuous F := F.2

theorem compact : IsCompact (tsupport F) := F.pr.hasCompactSupport

theorem nonneg (z) : 0 ≤ F z := F.pr.nonneg z

@[simp] lemma zero_apply (z) : (0 : Light K) z = 0 := rfl
@[simp] lemma add_apply (z) : (F + G) z = F z + G z := rfl

@[simp] lemma nsmul_apply (n : ℕ) (z) : (n • F) z = n * F z := by
  induction n <;> simp [add_smul,add_mul, *]

lemma le_iff : F ≤ G ↔ ∀ z, F z ≤ G z := Iff.rfl

lemma support_mono {F G : Light K} (h : F ≤ G) : support F ⊆ support G :=
  fun z hz => (((F.nonneg z).lt_of_ne hz.symm).trans_le (h z)).ne'

def trim (ε : ℝ) : Light K :=
  ⟨F.pr.trim ε, F.pr.continuous_trim F.continuous ε⟩

lemma trim_le (ε) : F.trim ε ≤ F := F.pr.trim_le ε

/-- Strictly underneath. -/
def Under : Prop := ∀ z ∈ tsupport F, F z < G z

lemma trim_under {ε} (h : 0 < ε) : (F.trim ε).Under F := by
  have incl : support (F.trim ε) ⊆ {z | (F.trim ε) z + ε ≤ F z} :=
    fun z hz => F.pr.trim_pos (((F.trim ε).nonneg _).lt_of_ne hz.symm)
  intro z hz
  have : (F.trim ε) z + ε ≤ F z :=
    closure_minimal incl (isClosed_le (by fun_prop) (by fun_prop)) hz
  exact (lt_add_of_pos_right _ h).trans_le this

section Away
variable [Group K]

/-- Support misses 1. -/
def Away : Prop := 1 ∉ tsupport F

lemma away_zero : (0 : Light K).Away := by change (1 : TimeGroup K) ∉ tsupport (0 : TimeGroup K → ℝ); simp

lemma Away.add {F G : Light K} (h : F.Away) (k : G.Away) : (F+G).Away :=
  fun z => (tsupport_add F G z).elim h k

lemma Away.nsmul {F : Light K} (h : F.Away) (n : ℕ) : (n • F).Away := by
  induction n with
  | zero => simpa using (away_zero (K := K))
  | succ n ih => rw [succ_nsmul]; exact ih.add h
end Away

variable [Group K] [IsTopologicalGroup K] [BorelSpace K]

def right (z : TimeGroup K) : Light K :=
  ⟨F.pr.right z, F.continuous.comp (continuous_id.mul continuous_const)⟩

def turned (z : TimeGroup K) : Light K :=
  ⟨(NNReal.mk (scale z) (scale_pos _).le) • F.pr.left z⁻¹,
    continuous_const.mul (F.continuous.comp (continuous_const.mul continuous_id))⟩

def back : Light K := by
  refine ⟨F.pr.adjoint, show Continuous (fun z => F.pr.adjoint z) from ?_⟩
  simp_rw [Profile.adjoint_apply]
  fun_prop

@[simp] lemma right_apply (z a) : F.right z a = F (a * z⁻¹) := rfl
@[simp] lemma turned_apply (z a) : F.turned z a = scale z * F (z*a) := by
  change scale z * F (z⁻¹⁻¹ * a) = _
  rw [inv_inv]

lemma back_apply (z) : F.back z = scale z⁻¹ * F z⁻¹ := F.pr.adjoint_apply z

@[simp] lemma back_back : F.back.back = F := Subtype.ext F.pr.adjoint_adjoint
@[simp] lemma turned_one : F.turned 1 = F := by ext; simp

lemma Away.back {F : Light K} (h : F.Away) : F.back.Away := by
  have hsub : support F.back ⊆ (·⁻¹) ⁻¹' tsupport F := by
    intro z hz
    apply subset_closure
    exact right_ne_zero_of_mul (by rwa [← back_apply])
  intro hh
  apply h
  have : 1⁻¹ ∈ tsupport F :=
    closure_minimal hsub ((isClosed_tsupport F).preimage continuous_inv) hh
  simpa

/-- Triangle transfer (`Y` is edge increment). -/
def Clears (Y : Light K) : Prop :=
  ∀ a ∈ tsupport F, ∀ d ∈ tsupport Y, F a + Y d / scale a < G (a*d)

end Light

/-- Choice of entry center and exit profile. -/
structure Ray (K : Type) [TopologicalSpace K] [MeasurableSpace K] where
  foot : TimeGroup K
  tip : Light K

def Light.ray [Group K] (F : Light K) : Ray K := ⟨1,F⟩

variable [Group K] [IsTopologicalGroup K] [BorelSpace K]

/-- Profile of an edge test. -/
def Ray.val (r : Ray K) := r.tip.turned r.foot

@[simp] lemma Light.ray_val (F : Light K) : F.ray.val = F := F.turned_one

def Ray.turn (r : Ray K) (a b : TimeGroup K) : Ray K :=
  ⟨r.foot * a, r.tip.right b⟩

lemma Ray.turn_val (r : Ray K) (a b z) :
    (r.turn a b).val z = scale a * r.val (a * z * b⁻¹) := by
  simp [turn,val,scale_mul,mul_assoc]; ring

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
