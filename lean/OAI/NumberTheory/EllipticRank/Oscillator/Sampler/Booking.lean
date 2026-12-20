module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Sensitivity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Booking

variable {P R T B : Type}
variable [Finite R] [Nonempty R] [Finite T] [Nonempty T]

def ink (f : R → T) (K : Channel P) (z : P × R) := (K.k z.1).sample (f z.2)

theorem cost {f : R → T} (h : Uniform f) (K : Channel P) (x : P) :
    (conditional (ink f K) x).tv (K.k x) ≤ Nat.card K.Out / (Nat.card T : ℝ) := by
  unfold conditional ink
  rw [h.map ((K.k x).sample),Prob.tv_comm]
  exact Prob.tv_sample _

variable [Finite P] [Nonempty P]

theorem fee {f : R → T} (h : Uniform f) (K : Channel P) :
    TV (conditional (ink f K)) K.k ≤ Nat.card K.Out / (Nat.card T : ℝ) :=
  (unif P).avg_le (cost h K)

def Models (s : P × R → B) (K : Channel P) (r : ℝ) :=
  ∃ t, Same s t ∧ TV (conditional t) K.k ≤ r

def Paired (K L : Channel P) (r : ℝ) :=
  ∃ e : K.Out ≃ L.Out, TV (fun x => (K.k x).map e) L.k ≤ r

theorem Paired.nonneg {K L : Channel P} {r} (h : Paired K L r) : 0 ≤ r := by
  obtain ⟨_,a⟩ := h; exact (TV_nonneg ..).trans a

theorem Paired.models {K L : Channel P} {r} (p : Paired K L r) {f : R → T} (h : Uniform f) :
    Models (ink f L) K (r + Nat.card L.Out / (Nat.card T : ℝ)) := by
  obtain ⟨e,a⟩ := p
  refine ⟨fun z => e.symm (ink f L z),
    ⟨fun _ _ w => e.symm.injective w,fun _ _ => congrArg _⟩,?_⟩
  have b := TV_map (conditional (ink f L)) (fun x => (K.k x).map e) (fun _ => e.symm)
  change TV (fun x => (conditional (ink f L) x).map (e.symm)) K.k ≤ _
  simpa using b.trans ((TV_triangle _ L.k _).trans (by
    rw [add_comm, TV_comm L.k]; exact add_le_add a (fee h L)))

theorem Models.best {s : P × R → B} {K : Channel P} {r} (p : Models s K r)
    {f : R → T} (h : Uniform f) :
    ∃ t : P × R → K.Out, Same s t ∧ ∀ a, Models s K a → 0 ≤ a ∧
      TV (conditional t) (conditional (ink f K)) ≤ a + Nat.card K.Out / (Nat.card T : ℝ) := by
  have : Nonempty {t : P × R → K.Out // Same s t} := ⟨⟨_,p.choose_spec.1⟩⟩
  obtain ⟨t,m⟩ := Finite.exists_min (fun t : {t // Same s t} => TV (conditional t.val) K.k)
  refine ⟨t.val,t.property,?_⟩
  rintro a ⟨u,e,v⟩
  exact ⟨(TV_nonneg ..).trans v,(TV_triangle ..).trans
    (add_le_add ((m ⟨u,e⟩).trans v) (by rw [TV_comm]; exact fee h K))⟩
