module

public import OAI.NumberTheory.Langlands.Bose.Measure
public import OAI.NumberTheory.Langlands.Bose.Delta

/-! # Paying for new coverage by profile excess -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology

/-- The excess integral. -/
def excess (b : ℝ) (f g : Space → ℝ) := ∫ z, delta f g z ∂beta b

structure Gap (f g : Space → ℝ) : Prop where
  fst : IsPL f
  snd : IsPL g
  lt : f 0 < g 0

variable {f g f' g' : Space → ℝ}

theorem excess_nonneg (b f g) : 0 ≤ excess b f g :=
  integral_nonneg (delta_nonneg f g)

theorem excess_zero (b) (h : f ≤ g) : excess b f g = 0 := by
  simp [excess, delta, max_eq_right (h _)]

theorem Gap.int (h : Gap f g) (b) : Integrable (delta f g) (beta b) := by
  apply (nu_calls b).integrable_pl ((h.fst.max h.snd).sub h.snd)
  filter_upwards [(isOpen_lt h.fst.continuous h.snd.continuous).mem_nhds h.lt] with z hz
  exact sub_eq_zero.mpr (max_eq_right hz.le)

theorem excess_le (b) (h : Gap f g) (h' : Gap f' g') (hfg : delta f g ≤ delta f' g') :
    excess b f g ≤ excess b f' g' :=
  integral_mono (h.int _) (h'.int _) hfg

theorem Gap.join (h : Gap f g) (k : Gap f g') :
    Gap f (g ⊔ g') :=
  ⟨h.fst, h.snd.max k.snd, h.lt.trans_le (le_max_left ..)⟩

theorem Gap.meet (h : Gap f g) (k : Gap f g') :
    Gap f (g ⊓ g') :=
  ⟨h.fst, h.snd.min k.snd, lt_min h.lt k.lt⟩

theorem Gap.join_left (h : Gap f g) (k : Gap f' g) :
    Gap (f ⊔ f') g :=
  ⟨h.fst.max k.fst, h.snd, max_lt h.lt k.lt⟩

theorem Gap.relax (h : Gap f g) {ε : ℝ} (hε : ε < g 0 - f 0) :
    Gap f (fun z => g z - ε) :=
  ⟨h.fst, h.snd.sub (.const _), by linarith⟩

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {p : Price Space K} {s : Back Space K A} {x y : Sheet Space A}

theorem Gap.pays (h : Gap f g) {b}
    (approx : ∀ ε, 0 < ε → ε < g 0 - f 0 →
      Pays p s x y (excess b f (fun z => g z - ε))) :
    Pays p s x y (excess b f g) := by
  apply Pays.delta_limit
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h.lt)] with ε he
  exact ⟨(h.relax he.2).int _, approx _ he.1 he.2⟩

namespace Fan.Peak
open Single

variable {F G : Fan Space} {o : AffineEnd Space}

theorem int (h : G.Peak o) (b) : Integrable (delta G.prof (aff o)) (beta b) := by
  rw [h.delta_eq]
  apply (nu_calls b).integrable_pl (G.pl.sub (.aff o))
  filter_upwards [h.near] with z hz using sub_eq_zero.mpr hz

theorem excess_max (h : G.Peak o) (l : Gap F.prof G.prof) (b) :
    excess b (G ⊔ F).prof (aff o) =
      excess b G.prof (aff o) + excess b F.prof G.prof :=
  h.delta_max (h.int b) (l.int b)

theorem price {σ : Stage Space K} (hd : σ.Euclidean) (h : G.Peak o) :
    Single.price σ 0 o G = ↑(excess σ.b G.prof (aff o)) := by
  rw [formula σ 0 o (.zero _) hd h, cutNu_zero, excess, h.delta_eq]; rfl

end Fan.Peak

end OAI.NumberTheory.Langlands.Bose
