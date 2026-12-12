module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Arc.Uniformity
public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
import OAI.AlgebraicGeometry.ZilberPink.AG.QPt
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Generic leading term of Laurent families
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic AG Set Filter _root_.Topology

variable {X : Type} [Var X] [QForm X]
variable {D : Type} [TopologicalSpace D]

/-- A generic point of an irreducible variety with rational structure. -/
def Wide (x : X) : Prop :=
  ∀ s : Set X, ZC s → Defined s → x ∈ s → ∀ y, y ∈ s

/-- Leading term at the rim. -/
def Crown (u : D → X) (x : X) (f : D × ℂ → ℂ) (a : X → ℂ) (n : ℤ) : Prop :=
  QMorphAt a x ∧ a x ≠ 0 ∧
  ∀ᶠ d in comap u (qnhds x), a (u d) ≠ 0 ∧
    Tendsto (fun z => f z / z.2 ^ n) (tip d) (𝓝 (a (u d)))

variable {u : D → X} {x : X} {f g : D × ℂ → ℂ}

def LeadingFamily (u : D → X) (x : X) (f : D × ℂ → ℂ) : Prop :=
  f =ᶠ[rim u x] 0 ∨ ∃ a n, Crown u x f a n

lemma exists_wide (h : ZI (univ : Set X)) : ∃ x : X, Wide x := by
  rw [defined_univ.zi_iff,qsch_univ] at h
  obtain ⟨x,hx⟩ := qsupp_surjective (X:=X) h.genericPoint
  refine ⟨x, fun s c d m y => d.mem_qsch.mp ?_⟩
  exact ((h.isGenericPoint_genericPoint isClosed_univ).specializes (mem_univ _)).mem_closed
    (c.qsch_closed d) (hx ▸ d.mem_qsch.mpr m)

lemma Crown.ne {a n} (h : Crown u x f a n) :
    ∀ᶠ z in rim u x, f z ≠ 0 := by
  apply rim_iff.mpr
  filter_upwards [h.2.2] with d ⟨ne,t⟩
  filter_upwards [t.eventually_ne ne] with z h
  exact fun e => h (by rw [e,zero_div])

lemma LeadingFamily.dichotomy (h : LeadingFamily u x f) :
    (∀ᶠ z in rim u x, f z = 0) ∨ ∀ᶠ z in rim u x, f z ≠ 0 :=
  h.imp id (by rintro ⟨_,_,c⟩; exact c.ne)

lemma LeadingFamily.congr (h : LeadingFamily u x f) (e : f =ᶠ[rim u x] g) : LeadingFamily u x g := by
  rcases h with h | ⟨a,n,A,N,T⟩
  · exact .inl (e.symm.trans h)
  exact .inr ⟨a,n,A,N,(T.and (rim_iff.mp e)).mono fun _ hd => ⟨hd.1.1,
    hd.1.2.congr' (hd.2.mono fun _ e => by rw [e])⟩⟩

lemma LeadingFamily.div (h : LeadingFamily u x f) (k : LeadingFamily u x g) :
    LeadingFamily u x (f/g) := by
  rcases h with h | ⟨a,n,A,N,T⟩
  · left
    exact h.mono fun z e => show f z / g z = 0 by rw [e,Pi.zero_apply,zero_div]
  rcases k with h | ⟨b,m,B,M,S⟩
  · left
    exact h.mono fun z e => show f z / g z = 0 by rw [e,Pi.zero_apply,div_zero]
  right
  refine ⟨_,n-m,A.div B M,div_ne_zero N M,?_⟩
  filter_upwards [T,S] with d ⟨an,t⟩ ⟨bn,s⟩
  refine ⟨div_ne_zero an bn,(t.div s bn).congr' ?_⟩
  filter_upwards [tip_ne d] with z ne
  rw [Pi.div_apply,zpow_sub₀ ne,div_div_div_comm]
  rfl

variable [Plots D]
open PowerSeries in
lemma RegularSeries.leadingFamily [CManifold D] (hf : RegularSeries u f) (hx : Wide x) : LeadingFamily u x f := by
  classical
  choose a qa ea using hf.reg
  have z i (h : a i x = 0) d : coeff i (taylorSeries 0 (Function.curry f d)) = 0 := by
    rw [ea]
    by_contra! k
    exact hx _ (qa i).morph.zo_nz.compl (qa i).defined_nz.compl
      (fun m => m h) _ k
  by_cases ne : ∃ i, a i x ≠ 0
  · let n := Nat.find ne
    have nn : a n x ≠ 0 := Nat.find_spec ne
    right
    refine ⟨a n,n,(qa n).qmorphAt _,nn,?_⟩
    filter_upwards [tendsto_comap.eventually (show ∀ᶠ y in qnhds x, a n y ≠ 0 from
      (qa n).morph.zo_nz.mem_qnhds (qa n).defined_nz nn)] with d nd
    refine ⟨nd,?_⟩
    simp only [zpow_natCast]
    rw [← ea]
    exact hf.leading _ (fun d i h => z i (not_ne_iff.mp (Nat.find_min ne h)) d) d
  · left
    exact rim_iff.mpr (.of_forall (hf.zero_of_vertical
      (fun d => PowerSeries.ext fun n => (z n (not_ne_iff.mp (not_exists.mp ne n)) d).trans
        (map_zero _).symm)))

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
