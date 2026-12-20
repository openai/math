module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Chart
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Sigma
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBundle
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Localization
import Mathlib.Order.Filter.Finite

/-!
# Generation by high twists

If a line `L` defines an affine cover by positive powers, then `V(nL)` is generated
by finitely many sections for large `n`, and `V` embeds as a subbundle of a sum of
`nL`'s. Uses extension of sections by clearing denominators.
-/


@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


open Bundle Filter
variable {L : Line X}

/-- A local bundle map on a nonvanishing locus extends after twisting, eventually. -/
lemma Bundle.eventually_extend (b : X.Bounded) {s : X.Fn} (hs : s ∈ L.sects)
    (V : Bundle X m) (W : Bundle X p) {f : Matrix p m (L.D hs).space.Fn}
    (hf : f ∈ (V.pull (L.D hs).ι).hom (W.pull (L.D hs).ι)) :
    ∀ᶠ n : ℕ in atTop, ∃ g ∈ V.hom (W.twist (n • L)),
      g.map (L.D hs).ι.comap = (L.D hs).ι.comap (s ^ n) • f := by
  obtain ⟨N, g, hg, eq⟩ := exists_extend b hs V W hf
  refine (eventually_ge_atTop N).mono fun n hn => ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨s ^ k • g, ?_, ?_⟩
  · rw [add_smul, ← twist_twist]
    exact smul_mem (Line.pow_mem hs k) hg
  · rw [Mat.map_smul, eq, smul_smul, mul_comm, ← map_mul, ← pow_add]

/-- Generation on one chart, first for multiples. -/
private lemma gen_one [X.Admissible] {s : X.Fn} (hs : s ∈ L.sects)
    (ha : (L.D hs).space.IsAffine) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ (free X (Fin d)).hom (V.twist (n • L)),
      Mat.SplitEpi (f.map (L.D hs).ι.comap) := by
  obtain ⟨d, f, hf, r, -, e⟩ := (V.pull (L.D hs).ι).retract ha
  refine (eventually_extend (Admissible.bounded X) hs (free X (Fin d)) V (f := f)
    (by rw [pull_free]; exact hf)).mono fun n hn => ?_
  obtain ⟨g,hg,eq⟩ := hn
  refine ⟨d,g,hg,?_⟩
  rw [eq, map_pow]
  have h : IsUnit ((L.D hs).ι.comap s) := (Fn.isUnit_iff _).mpr fun x => x.property
  obtain ⟨u, hu⟩ := h.pow n
  rw [← hu]
  refine ⟨(↑u⁻¹ : (L.D hs).space.Fn) • r, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, e]

private lemma eventually_mod {P : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (h : ∀ i, ∀ᶠ n in atTop, P (i + n*d)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i : Fin d => h i.val)
  refine (eventually_ge_atTop (N*d)).mono fun n hn => ?_
  simpa only [Nat.mul_comm (n/d) d, Nat.mod_add_div] using
    hN (n/d) ((Nat.le_div_iff_mul_le hd).mpr hn) ⟨n%d,Nat.mod_lt n hd⟩

private lemma gen_open [X.Admissible] {U : X.Sub} (ho : L.Opens U)
    (ha : U.space.IsAffine) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ (free X (Fin d)).hom (V.twist (n • L)),
      Mat.SplitEpi (f.map U.ι.comap) := by
  obtain ⟨d,hd,s,hs,rfl⟩ := ho
  apply eventually_mod hd
  intro i
  simpa only [add_smul, mul_smul, twist_twist] using gen_one hs ha (V.twist (i • L))

private lemma gen_fin {V : Bundle X m} {f : Matrix m p X.Fn}
    (hf : f ∈ (free X p).hom V) (he : Mat.SplitEpi f) :
    ∃ d : ℕ, ∃ g ∈ (free X (Fin d)).hom V, Mat.SplitEpi g := by
  let e := Fintype.equivFin p
  refine ⟨_, f * Mat.perm X.Fn e.symm, Bundle.mul_mem hf ?_, he.mul ⟨_, Mat.perm_symm_mul e⟩⟩
  simpa only [reindex_free] using perm_symm_mem (free X p) e

private lemma gen_cover {T : ι → X.Sub} [Finite ι] (hc : Covers T) (V : Bundle X m)
    (h : ∀ i, ∃ d : ℕ, ∃ f ∈ (free X (Fin d)).hom V, Mat.SplitEpi (f.map (T i).ι.comap)) :
    ∃ d : ℕ, ∃ g ∈ (free X (Fin d)).hom V, Mat.SplitEpi g := by
  classical
  cases nonempty_fintype ι
  choose d f hf he using h
  refine gen_fin (f := Mat.scols f) ?_ (Mat.splitEpi_fn.mpr ?_)
  · rw [← sigma_free]
    exact scols_mem hf
  · intro R x
    obtain ⟨i,hx⟩ := hc x
    let y : (T i).space R := ⟨x,hx⟩
    apply Mat.SplitEpi.of_mul (f := Mat.scol (m := fun j => Fin (d j)) 1 i)
    rw [← Mat.scol_mul, Matrix.mul_one]
    exact (he i).map (Fn.eval y)

namespace Line.AmpleCover

lemma eventually_generated (h : L.AmpleCover) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ (free X (Fin d)).hom (V.twist (n • L)), Mat.SplitEpi f := by
  have := h.admissible
  obtain ⟨ι,T,a,hT⟩ := h
  have := a.finite
  exact (eventually_all.mpr fun i => gen_open (hT i) (a.affine i) V).mono
    fun _ => gen_cover a.covers _

lemma eventually_epi (h : L.AmpleCover) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ ((free X (Fin d)).twist (-(n • L))).hom V, Mat.SplitEpi f := by
  simpa only [twist_left, neg_neg] using h.eventually_generated V

lemma eventually_mono (h : L.AmpleCover) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ V.hom ((free X (Fin d)).twist (n • L)), Mat.SplitMono f := by
  refine (h.eventually_epi V.dual).mono fun n hn => ?_
  obtain ⟨d,f,hf,he⟩ := hn
  refine ⟨d,_,mem_dual.mp ?_,he.transpose⟩
  rw [dual_twist, dual_free]
  exact hf

end Line.AmpleCover
end OAI.NumberTheory.BSD.RADCOM.AG
