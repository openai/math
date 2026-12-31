module

public import OAI.NumberTheory.Langlands.AG.BComplex.TensorExact
public import OAI.NumberTheory.Langlands.Fresh

/-!
# Cohomology descending induction: pd-1 and base change
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace BComplex
namespace Sleep

open Function LinearMap

variable {R S : Type} [CommRing R] [CommRing S]
variable (P : BComplex R) (n : ℤ)

def dz : P.term n →ₗ[R] P.cycles (n+1) :=
  (P.d.comp (P.piece n).subtype).codRestrict _ fun x => ⟨Deg.d x.2,P.d_d _⟩

def db : P.term n →ₗ[R] P.boundaries (n+1) :=
  (dz P n).codRestrict _ fun x => show ∃ _, _ from ⟨x.1,rfl⟩

def z : P.cycles n →ₗ[R] P.term n :=
  (P.cycles n).subtype.codRestrict _ fun x => x.2.1

lemma bh : ShortSeq (P.boundaries n).subtype (P.cls n) :=
  ⟨Subtype.val_injective,fun x => (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩,
    (P.boundaries n).mkQ_surjective⟩

lemma exact_dz : Exact (dz P n) (P.cls (n+1)) := by
  rintro ⟨x,h⟩
  constructor
  · intro g
    obtain ⟨z,hz,e⟩ := cl_eq_zero' (h := h) g n rfl
    exact ⟨⟨z,hz⟩,Subtype.ext e⟩
  · rintro ⟨y,e⟩
    rw [← e]; exact ((bh _ _).exact _).mpr ⟨db _ _ y,rfl⟩

lemma zb : ShortSeq (z P n) (db P n) := by
  refine ⟨fun _ _ e => Subtype.ext (congrArg (fun x : P.term n => x.1) e), fun x => ⟨?_,?_⟩, ?_⟩
  · intro e
    exact ⟨⟨x.1,x.2,congrArg (fun v => v.1.1) e⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext (Subtype.ext y.2.2)
  · intro y
    obtain ⟨x,h⟩ := (exact_dz P n y.1).mp (((bh _ _).exact _).mpr ⟨y,rfl⟩)
    exact ⟨x,Subtype.ext h⟩

variable {P n}

lemma bounded (P : BComplex R) :
    ∃ m : ℤ, ∀ i, m ≤ i → Subsingleton (P.cycles i) := by
  obtain ⟨_,u,h⟩ := P.bound
  refine ⟨u+1,fun i hi => ⟨fun x y => Subtype.ext ?_⟩⟩
  rw [← Deg.eq x.2.1, ← Deg.eq y.2.1, h i (by omega), h i (by omega)]

lemma boundary_ok
    (h : FiniteProjective R (P.cycles n)) (a : PerfLength R 1 (P.H n)) :
    FiniteProjective R (P.boundaries n) :=
  PerfLength.zero_iff.mp (PerfLength.syzygy (bh P n) h a)

lemma cycle_ok (p : P.IsPerf) (a : ∀ i, n < i → PerfLength R 1 (P.H i)) :
    FiniteProjective R (P.cycles n) := by
  obtain ⟨m,b⟩ := bounded P
  have hn : n ≤ max n m := le_max_left ..
  generalize he : max n m = u at hn
  have mu : m ≤ u := by omega
  clear he
  induction n, hn using Int.leInductionDown with
  | base => have := b _ mu; exact .of_instances ..
  | pred n _ ih =>
    have b := boundary_ok (ih fun i h => a _ (by omega)) (a _ (by omega))
    exact PerfLength.zero_iff.mp ((PerfLength.iff_of_exact (zb P (n-1)) (by
      rw [sub_add_cancel]; exact b)).mp
      (PerfLength.zero_iff.mpr (term_perf p _)))

lemma coho_fp (p : P.IsPerf) (a : ∀ i, n < i → PerfLength R 1 (P.H i)) :
    Module.FinitePresentation R (P.H n) := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
  have := (PerfLength.zero_iff.mpr (cycle_ok p a)).finitePresentation
  apply Module.finitePresentation_of_surjective _ (bh P _).surj
  rw [(exact_dz P i).linearMap_ker_eq, ← Submodule.map_top]
  have := (term_perf p i).finite
  exact Module.Finite.fg_top.map _

variable {σ : R →+* S} {Q : BComplex S} (f : Map σ P Q) (n : ℤ)

def tM : P.term n →ₛₗ[σ] Q.term n :=
  f.m.restrict fun _ h => Deg.map h f

def zM : P.cycles n →ₛₗ[σ] Q.cycles n :=
  f.m.restrict fun _ h => Cy.map h f

def bM : P.boundaries n →ₛₗ[σ] Q.boundaries n :=
  (zM f n).restrict fun y ⟨x,e⟩ => ⟨f.m x, by
    change P.d x = y.1 at e
    change Q.d (f.m x) = f.m y.1
    rw [← e]
    simp⟩

lemma eq_cls (x) : Q.cls n (zM f n x) = f.H n (P.cls n x) :=
  (f.H_cl x.2).symm

variable {f n}

lemma tBC (h : IsBC f.m) (n) : IsBC (tM f n) := by
  refine h.of_retract (P.piece n).subtype (Q.piece n).subtype (fun _ => rfl)
    ⟨P.proj n,proj_incl⟩ ?_
  have aux (x) : Q.proj n x ∈ spanMap (tM f n) ⊤ := by
    induction x using h.inductionOn with
    | mem x =>
      have e : Q.proj n (f.m x) = tM f n (P.proj n x) := Subtype.ext (by
        change Q.p n (f.m x) = f.m (P.p n x); simp)
      rw [e]
      exact mem_spanMap Submodule.mem_top
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | smul _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
  exact top_unique fun x _ => (proj_incl x) ▸ aux _

lemma hBC (h : IsBC f.m) (z : IsBC (zM f n)) : IsBC (f.H n) := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
  refine (tBC h i).of_right_exact z (exact_dz _ i) (bh P _).surj
    (exact_dz _ i) (bh Q _).surj (fun x => Subtype.ext ?_) (fun x => (eq_cls f _ x).symm)
  change f.m (P.d x) = Q.d (f.m x)
  simp

lemma zStep (p : P.IsPerf) (h : IsBC f.m) (a : ∀ i, n < i → PerfLength R 1 (P.H i))
    (z : IsBC (zM f (n+1))) (g : Fresh σ (P.H (n+1))) : IsBC (zM f n) := by
  have b : IsBC (bM f (n+1)) :=
    g.ker (bh P _) (bh Q _) z (hBC h z) (fun _ => rfl) (eq_cls f _)
  have hb := boundary_ok (cycle_ok (n := n+1) p (fun i _ => a _ (by omega))) (a _ (by omega))
  refine (Fresh.proj σ hb).ker (zb P n) (zb Q n) (tBC h _) b
    (fun _ => rfl) (fun x => Subtype.ext (Subtype.ext ?_))
  change Q.d (f.m x) = f.m (P.d x)
  simp

lemma weakstep (p : P.IsPerf) (h : IsBC f.m)
    (a : ∀ i, n < i → PerfLength R 1 (P.H i)) (g : ∀ i, n < i → Fresh σ (P.H i)) :
    IsBC (f.H n) := by
  apply hBC h
  obtain ⟨m,b⟩ := bounded P
  obtain ⟨l,c⟩ := bounded Q
  obtain ⟨u,hn,b,c⟩ : ∃ u, n ≤ u ∧ Subsingleton (P.cycles u) ∧
      Subsingleton (Q.cycles u) :=
    ⟨max n (max m l), le_max_left .., b _ (by omega), c _ (by omega)⟩
  induction n, hn using Int.leInductionDown with
  | base =>
    intro _ _ _ k
    exact ⟨0,by intro x; rw [Subsingleton.elim x 0]; simp,
      fun _ _ => LinearMap.ext fun x => by rw [Subsingleton.elim x 0]; simp⟩
  | pred n _ ih =>
    apply zStep p h a _ (g _ (by omega))
    rw [sub_add_cancel]
    exact ih (fun i _ => a _ (by omega)) (fun i _ => g _ (by omega))

lemma step (p : P.IsPerf) (h : f.IsCart)
    (a : ∀ i, n < i → PerfLength R 1 (P.H i)) (g : ∀ i, n < i → Fresh σ (P.H i)) :
    IsBC (f.H n) := by
  obtain ⟨Z,i,j,b,m,e⟩ := h
  have ef : f.H n = (j.H n).comp (i.H n) := LinearMap.ext fun x =>
    (e.H x).symm.trans (comp_H ..)
  rw [ef]
  exact (IsBC.bijective_iff.mpr (m.qi n)).comp (weakstep p b a g)

end Sleep
end BComplex
end OAI.NumberTheory.Langlands.AG
