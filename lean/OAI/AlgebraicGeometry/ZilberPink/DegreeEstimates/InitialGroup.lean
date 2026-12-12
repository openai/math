module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Individual
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Amplitude
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ShortInvariant
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Tile
import OAI.AlgebraicGeometry.ZilberPink.Transfer.AlgebraicOptima
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixesTensor

/-!
# The first areaGroup

For an individual question, find an area modeling the optimum,
reaching the desired open, of cost the optimum complexity.
Also choose a tensorDetector for its generic MT.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Set AG MumfordTate

namespace OptimizationInput
variable (q : OptimizationInput)

/-- Indices with exists_legendre coordinates. -/
abbrev a := q.T.iext q.r q.J

/-- Indices in the expression. -/
abbrev d := FI.of (q.e.idx q.X.n)

abbrev Col := q.d → ℤ

abbrev π : q.T.ipow q.r → q.a := Sum.inl

abbrev G := sym q.X q.π q.j

abbrev Zq := area q.X q.π q.j

abbrev price := complexity q.Z

structure InitialEstimate (σ : Root q.a) (x : q.Space) (v : q.Col) : Prop where
  area : InArea q.X q.π q.j σ x
  models : σ.hull x = q.Z
  tensorDetector : TensorDetector (q.G σ x) q.e v

structure First (σ : Root q.a) (x : q.Space) (v : q.Col) : Prop
    extends q.InitialEstimate σ x v where
  size : σ.Size q.price q.price
  reaches : x ∈ q.O
  min (w : q.Col) : TensorDetector (q.G σ x) q.e w → ‖v‖ ≤ ‖w‖ + 1

variable {q} {σ : Root q.a} {x : q.Space} {v : q.Col}

lemma InitialEstimate.mem (a : q.InitialEstimate σ x v) : x ∈ q.Z :=
  a.models ▸ σ.mem_hull a.area.mem

lemma InitialEstimate.repoint (a : q.InitialEstimate σ x v) {y} (hy : y ∈ q.Zq σ x) :
    q.InitialEstimate σ y v :=
  ⟨a.area.repoint hy, (area_hull_eq hy).trans a.models,
   by rw [G, sym_repoint hy]; exact a.tensorDetector⟩

lemma InitialEstimate.le (a : q.InitialEstimate σ x v) :
    (q.X.V.fiber (q.mark x)).mt ≤ q.G σ x :=
  le_sym a.area.self

lemma InitialEstimate.keeps (a : q.InitialEstimate σ x v) :
    FixesTensor (q.X.V.fiber (q.mark x)).mt q.e v :=
  fun g hg => a.tensorDetector.keeps g (a.le hg)

namespace Request

variable {b : ℕ} (h : q.Request b)
include h

lemma sub : q.Z ⊆ q.T.space q.r q.J := h.opt.subset.trans h.input.subset

lemma closed : ZC q.Z := h.opt.zc (h.input.zc h.spec)

lemma defined : Defined q.Z := h.opt.defined h.spec h.sub (h.input.defined h.spec)

theorem first : ∃ σ x v, q.First σ x v := by
  obtain ⟨σ,hz,hs⟩ := exists_represents h.closed h.opt.irr h.defined
  have freq := hz.inArea h.good (π := q.π) Sum.inl_injective
    (by rw [h.tuned.base]; exact h.sub) h.point.1 (j := q.j) h.point.2
  obtain ⟨x,⟨a,e⟩,hx⟩ := (freq.and_eventually (h.isOpen.eventually_mem h.mem)).exists
  let S := norm '' {v | TensorDetector (q.G σ x) q.e v}
  have ne : S.Nonempty := by
    obtain ⟨_,_,hy⟩ := attains_sym h.good a
    unfold S G; rw [← hy]; exact Set.Nonempty.image _ (h.sweep.exists_detector _)
  have bb : BddBelow S := ⟨0, by rintro _ ⟨w,-,rfl⟩; exact norm_nonneg _⟩
  obtain ⟨_,⟨v,hv,rfl⟩,k⟩ := exists_lt_of_csInf_lt ne (lt_add_one _)
  exact ⟨σ,x,v,⟨a,e,hv⟩,hs,hx,fun w hw =>
    k.le.trans (add_le_add_left (csInf_le bb ⟨w,hw,rfl⟩) _)⟩

lemma attack_rank (a : q.InitialEstimate σ x v) :
    orbitRank (tangent (q.G σ x)) (q.X.V.fiber (q.mark x)).F = q.T.amp q.Z := by
  rw [← a.models]
  exact rank_sym h.spec h.good h.tuned a.area

lemma finite (a : q.InitialEstimate σ x v) (hf : q.Z.Finite) : x = q.z := by
  have e : {q.z} = q.Z :=
    h.opt.irr.eq_of_dimZ (singleton_nonempty _) zc_singleton (singleton_subset_iff.mpr h.point.1)
      (by rw [dimZ_eq_zero.mpr hf]; exact Nat.zero_le _)
  exact mem_singleton_iff.mp (e.symm ▸ a.mem)

theorem answer (a : q.First σ x v) {m : ℕ} (price : 3 ^ q.price ≤ m) (small : ‖v‖ ≤ m)
    (away : q.Z.Finite → q.Away m (q.mark x)) : q.Answer m where
  output := intOutput h.sub h.closed h.opt.irr h.defined price
  detects := ⟨x,a.reaches,⟨a.mem,a.area.sector⟩,v,small,
    ⟨int_column _, keeps_iff_pan.mp a.keeps⟩,
    _, a.tensorDetector.toCuts, (h.attack_rank a.toInitialEstimate).le⟩
  away hf := by
    rw [← h.finite a.toInitialEstimate hf]
    exact away hf

end Request
end OptimizationInput
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
