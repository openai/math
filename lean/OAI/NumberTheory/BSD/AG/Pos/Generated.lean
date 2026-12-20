module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.VB.Triv
public import Mathlib.RingTheory.LocalRing.Basic
import OAI.NumberTheory.BSD.AG.VB.Pi
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Global generation of bundles

We require generation by finitely many global sections. Equivalently
we have a surjection from a trivial bundle. For lines we simply ask
that for each point at least one of the sections be a unit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}

namespace VB

variable {E F : VB X} {p : Point X} {ι κ : Type*}

/-- A family of sections spanning at a point. -/
def Spans (s : ι → E.Γ) (p : Point X) : Prop :=
  Submodule.span p.R (Set.range (fun i => E.eval p (s i))) = ⊤

variable {s : ι → E.Γ}

theorem Spans.le {U : Submodule p.R (E.Fiber p)} (hs : Spans s p)
    (h : ∀ i, E.eval p (s i) ∈ U) : ⊤ ≤ U := by
  rw [← hs, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact h i

theorem spans_iff : Spans s p ↔
    ∀ U : Submodule p.R (E.Fiber p), (∀ i, E.eval p (s i) ∈ U) → ⊤ ≤ U :=
  ⟨fun h _ => h.le, fun h => top_unique (h _ fun i => Submodule.subset_span ⟨i,rfl⟩)⟩

theorem Spans.mono (hs : Spans s p) {t : κ → E.Γ}
    (h : ∀ i, ∃ j, s i = t j) : Spans t p :=
  spans_iff.mpr fun _ ht => hs.le fun i => by
    obtain ⟨j,hj⟩ := h i
    rw [hj]
    exact ht j

theorem Spans.pull {f : AG.Hom Y X} {q : Point Y} (hs : Spans s (f.point q)) :
    Spans (fun i => E.Γpull f (s i)) q := hs

theorem Spans.map (hs : Spans s p) {f : E ⟶ᵥ F} (hf : Function.Surjective (f.fiber p)) :
    Spans (fun i => f.Γ (s i)) p := by
  refine spans_iff.mpr fun U h => ?_
  have hu : ⊤ ≤ U.comap (f.fiber p) := hs.le fun i => by
    rw [Submodule.mem_comap, ← f.eval_Γ]
    exact h i
  rintro v -
  obtain ⟨w,rfl⟩ := hf v
  exact hu (Submodule.mem_top (x := w))

variable {I : Type} [Fintype I] [DecidableEq I]

theorem spans_col_iff (f : triv X I ⟶ᵥ E) :
    Spans f.col p ↔ Function.Surjective (f.fiber p) := by
  constructor
  · intro h
    rw [← LinearMap.range_eq_top]
    exact top_unique (h.le fun i => ⟨_, f.fiber_single_one i⟩)
  · intro h
    refine spans_iff.mpr fun U hu v _ => ?_
    obtain ⟨w,rfl⟩ := h v
    rw [f.fiber_eq_sum]
    exact U.sum_mem fun i _ => U.smul_mem _ (hu i)

theorem spans_iff_ofCols (s : I → E.Γ) :
    Spans s p ↔ Function.Surjective ((ofCols s).fiber p) := by
  rw [← spans_col_iff, funext (ofCols_col s)]

theorem generated_iff : E.Generated ↔ ∃ n : ℕ, ∃ s : Fin n → E.Γ, ∀ p, Spans s p := by
  constructor
  · rintro ⟨n,f,hf⟩
    exact ⟨n, f.col, fun p => (spans_col_iff f).mpr (hf p)⟩
  · rintro ⟨n,s,hs⟩
    exact ⟨n, ofCols s, fun p => (spans_iff_ofCols s).mp (hs p)⟩

namespace Generated

theorem sections (h : E.Generated) : ∃ n : ℕ, ∃ s : Fin n → E.Γ, ∀ p, Spans s p :=
  generated_iff.mp h

theorem of_sections [Finite ι] (s : ι → E.Γ) (h : ∀ p, Spans s p) : E.Generated := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact generated_iff.mpr ⟨n, fun i => s (e.symm i), fun p =>
    (h p).mono fun i => ⟨e i, by simp⟩⟩

theorem of_triv {f : triv X I ⟶ᵥ E} (hf : f.Surj) : E.Generated :=
  of_sections f.col (fun p => (spans_col_iff f).mpr (hf p))

theorem triv : (triv X I).Generated :=
  of_triv (f := (VB.triv X I).id) fun _ v => ⟨v,rfl⟩

theorem surj (h : E.Generated) {f : E ⟶ᵥ F} (hf : f.Surj) : F.Generated :=
  let ⟨n,g,hg⟩ := h
  ⟨n, f.comp g, fun p => (hf p).comp (hg p)⟩

theorem iso (h : E.Generated) (e : E ≃ᵥ F) : F.Generated :=
  h.surj (f := e.hom) (fun p => (e.fiber p).surjective)

theorem pull (h : E.Generated) (f : AG.Hom Y X) : (E.pull f).Generated :=
  let ⟨_,s,hs⟩ := h.sections
  of_sections (fun i => E.Γpull f (s i)) (fun _ => (hs _).pull)

end Generated

theorem Iso.generated_iff (e : E ≃ᵥ F) : E.Generated ↔ F.Generated :=
  ⟨(·.iso e), (·.iso e.symm)⟩

/-- Joining finitely many local collections of generators. -/
theorem Generated.join [Finite ι] {J : ι → Type*} [∀ i, Finite (J i)]
    (s : ∀ i, J i → E.Γ) (h : ∀ p, ∃ i, Spans (s i) p) : E.Generated :=
  .of_sections (fun a : Sigma J => s a.1 a.2) fun p =>
    let ⟨i,hi⟩ := h p
    hi.mono fun j => ⟨⟨i,j⟩,rfl⟩

theorem Generated.of_good_open_family [Finite ι] (C : ι → Point X → Prop)
    (cov : ∀ p, ∃ i, C i p) (h : ∀ i, ∃ n : ℕ, ∃ s : Fin n → E.Γ,
      ∀ p, C i p → Spans s p) : E.Generated := by
  choose n s hs using h
  exact .join s (fun p => (cov p).imp fun i => hs i p)

end VB

namespace Line

variable {L M : Line X} {ι : Type*}

theorem spans_vb_iff (s : ι → L.vb.Γ) (p : Point X) :
    VB.Spans s p ↔ ∃ i, IsUnit (L.vb.eval p (s i) ()) := by
  constructor
  · intro h
    by_contra! hi
    let f : L.vb.Fiber p →ₗ[p.R] p.R := LinearMap.proj ()
    have hm : ⊤ ≤ Submodule.comap f (IsLocalRing.maximalIdeal p.R) :=
      h.le fun i => hi i
    have hn : ¬IsUnit (1 : p.R) := hm (Submodule.mem_top (x := fun _ => 1))
    exact hn isUnit_one
  · rintro ⟨i,hi⟩
    refine VB.spans_iff.mpr fun U hu v _ => ?_
    obtain ⟨r,hr⟩ : ∃ r : p.R, r * L.vb.eval p (s i) () = v () :=
      ⟨v () * Ring.inverse _, by rw [mul_assoc, Ring.inverse_mul_cancel _ hi, mul_one]⟩
    have h : r • L.vb.eval p (s i) = v := funext fun _ => hr
    rw [← h]
    exact U.smul_mem _ (hu i)

theorem spans_iff (s : ι → L.Γ) (p : Point X) :
    VB.Spans (fun i => L.ΓEquiv.symm (s i)) p ↔ ∃ i, IsUnit (L.eval p (s i)) :=
  spans_vb_iff _ p

theorem Generated.of_sectionsΓ [Finite ι] (s : ι → L.Γ)
    (h : ∀ p, ∃ i, IsUnit (L.eval p (s i))) : L.Generated :=
  VB.Generated.of_sections _ (fun p => (spans_iff s p).mpr (h p))

theorem Generated.sectionsΓ (h : L.Generated) :
    ∃ n : ℕ, ∃ s : Fin n → L.Γ, ∀ p, ∃ i, IsUnit (L.eval p (s i)) :=
  let ⟨n,s,hs⟩ := VB.Generated.sections h
  ⟨n,fun i => L.ΓEquiv (s i),fun p => (spans_vb_iff s p).mp (hs p)⟩

theorem Generated.of_sections [Finite ι] (s : ι → Val X)
    (hs : ∀ i, L.Section (s i)) (h : ∀ p : Point X, ∃ i, IsUnit (s i p.x)) : L.Generated :=
  .of_sectionsΓ (fun i => ⟨s i, hs i⟩) h

theorem Generated.sections (h : L.Generated) :
    ∃ n : ℕ, ∃ s : Fin n → Val X, (∀ i, L.Section (s i)) ∧
      ∀ p : Point X, ∃ i, IsUnit (s i p.x) :=
  let ⟨n,s,hs⟩ := h.sectionsΓ
  ⟨n, _, fun i => (s i).isSection, hs⟩

theorem generated_iff :
    L.Generated ↔ ∃ n : ℕ, ∃ s : Fin n → Val X, (∀ i, L.Section (s i)) ∧
      ∀ p : Point X, ∃ i, IsUnit (s i p.x) :=
  ⟨Generated.sections, fun ⟨_,s,hs,h⟩ => .of_sections s hs h⟩

open IsLocalRing in
theorem cover_of_field (s : ι → Val X) (hs : ∀ i, L.Section (s i))
    (h : ∀ (K : Type) [Field K] (x : X (LR.of K)), ∃ i, s i x ≠ 0)
    (p : Point X) : ∃ i, IsUnit (s i p.x) := by
  let a : Point (Spec p.R) := ⟨LR.of (ResidueField p.R), residue p.R⟩
  let f := test p.x
  obtain ⟨i,hi⟩ := h (ResidueField p.R) (f a.x)
  have hu : f.point a ∈ (hs i).basic :=
    show IsUnit (s i (f a.x) : ResidueField p.R) from isUnit_iff_ne_zero.mpr hi
  obtain ⟨r,hr,H⟩ := isOpen_point_iff.mp (hs i).basic.2 f a hu
  have hv : IsUnit r := (residue_ne_zero_iff_isUnit r).mp hr.ne_zero
  have hp := H ⟨p.R,RingHom.id p.R⟩ hv
  exact ⟨i,by simpa [f, Hom.point] using hp⟩

theorem Generated.of_sections_field [Finite ι] (s : ι → Val X) (hs : ∀ i, L.Section (s i))
    (h : ∀ (K : Type) [Field K] (x : X (LR.of K)), ∃ i, s i x ≠ 0) :
    L.Generated :=
  .of_sections s hs (cover_of_field s hs h)

theorem Iso.generated_iff (e : L.Iso M) : L.Generated ↔ M.Generated := e.vb.generated_iff

namespace Generated

theorem vb (h : L.Generated) : L.vb.Generated := h

theorem iso (h : L.Generated) (e : L.Iso M) : M.Generated := e.generated_iff.mp h

theorem pull (h : L.Generated) (f : Hom Y X) : (L.pull f).Generated := by
  obtain ⟨n,s,hs,h⟩ := h.sections
  exact .of_sections (fun i => f.val (s i)) (fun i => (hs i).pull f) fun p => h (f.point p)

theorem zero : (0 : Line X).Generated :=
  .of_sections (fun _ : Unit => 1) (fun _ => Section.one) fun _ => ⟨(),isUnit_one⟩

theorem add (h : L.Generated) (k : M.Generated) : (L+M).Generated := by
  obtain ⟨n,s,hs,h⟩ := h.sections
  obtain ⟨m,t,ht,k⟩ := k.sections
  refine .of_sections (fun a : Fin n × Fin m => s a.1 * t a.2)
    (fun a => (hs a.1).mul (ht a.2)) fun p => ?_
  obtain ⟨i,hi⟩ := h p
  obtain ⟨j,hj⟩ := k p
  exact ⟨⟨i,j⟩,hi.mul hj⟩

theorem nsmul (h : L.Generated) (n : ℕ) : (n • L).Generated := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem sum {L : ι → Line X} {s : Finset ι} (h : ∀ i ∈ s, (L i).Generated) :
    (∑ i ∈ s, L i).Generated :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem exists_unit (h : L.Generated) (p : Point X) :
    ∃ s, L.Section s ∧ IsUnit (s p.x) :=
  let ⟨_,s,hs,g⟩ := h.sections
  let ⟨i,hi⟩ := g p
  ⟨s i,hs i,hi⟩

end Generated

theorem Pencil.generated (P : Pencil L) : L.Generated := by
  refine .of_sections (fun b : Bool => if b then P.t else P.s)
    (by rintro (_|_); exact P.hs; exact P.ht) fun p => ?_
  rcases P.gen p.x with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- Fiberwise joint injectivity means no base points. -/
theorem cover_of_jointInj (f : ι → L.vb ⟶ᵥ M.vb)
    (h : ∀ p v, (∀ i, (f i).fiber p v = 0) → v = 0) :
    ∀ p : Point X, ∃ i, IsUnit ((f i).scalar p.x) := by
  refine cover_of_field _ (fun i => (f i).section_scalar) ?_
  intro K _ x
  by_contra! hf
  have hv : (fun _ => 1) = (0 : L.vb.Fiber ⟨_,x⟩) := by
    refine h _ _ fun i => funext fun _ => ?_
    refine ((f i).fiber_scalar _ _).trans ?_
    change (f i).scalar x * 1 = 0
    rw [hf i, zero_mul]
  exact one_ne_zero (congrFun hv ())

theorem Generated.sub_of_jointInj [Finite ι] (f : ι → L.vb ⟶ᵥ M.vb)
    (h : ∀ p v, (∀ i, (f i).fiber p v = 0) → v = 0) : (M-L).Generated :=
  .of_sections _ (fun i => (f i).section_scalar) (cover_of_jointInj f h)


/-- A bundle injection to copies of a line gives generators. -/
theorem Generated.sub_of_inj {I : Type} [Fintype I] [DecidableEq I]
    {f : L.vb ⟶ᵥ VB.pi (fun _ : I => M.vb)}
    (h : f.Inj) : (M-L).Generated := by
  apply sub_of_jointInj (fun i : I => (VB.proj _ i).comp f)
  intro p v hv
  apply h p
  rw [map_zero]
  apply (VB.piFiber _ p).injective
  rw [map_zero]
  exact funext hv

end Line
end OAI.NumberTheory.BSD.AG
