module

public import OAI.NumberTheory.Langlands.AG.Projection.Compare
import OAI.NumberTheory.Langlands.AG.Projection.Exact
public import OAI.NumberTheory.Langlands.AG.HigherAPI
import OAI.NumberTheory.Langlands.AG.QC.Vanish
import OAI.NumberTheory.Langlands.AG.LES.DimensionShift
import OAI.NumberTheory.Langlands.AG.MorphismsAtlas
import OAI.NumberTheory.Langlands.AG.ChartHom
import OAI.NumberTheory.Langlands.AG.Cocycle

/-!
# The acyclic coefficient lemma

Suppose M and all Torᵢ(M) are f-acyclic. Then

  Torᵢ(f_* M) → f_* Torᵢ(M)

(with f_* here denoting ordinary push, and Tor on the right for the
pulled perfect object) is an isomorphism.

Proof by simultaneous effacement. Above M put J obtained by restricting
to a flat affine atlas then pushing forward again. This effaces M AND
all its Tor's (by affine comparison), moreover comparison is an iso
on J (again by affine comparison). Hence the cokernel inherits
acyclicity. Compare on a fixed affine chart of the target; get
injectivity by ascending induction on i, then surjectivity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


namespace Projection
open Space Function

variable {k : Type} [Field k] {X Y : Space k}
variable {A B : CommAlgCat.{0} k} {x : X A}

open QC hiding Surjective

variable [FTSep X] [FTSep Y] [CapAPI k] (f : X ⟶ Y) (P : WPerf Y)

abbrev src (i : ℤ) (M : QC X) := sheet P ((push f).obj M) i

abbrev dst (i : ℤ) (M : QC X) := sheet (P.pull f) M i

abbrev comparison (i : ℤ) (M : QC X) := cmp (dst f P i M) (src f P i M)

structure Good (M : QC X) : Prop where
  base : M.AcyclicOver f
  more (i : ℤ) : (dst f P i M).obj.AcyclicOver f

variable {M N : QC X}


abbrev sm (i : ℤ) (a : M ⟶ N) :=
  (src f P i M).go (src f P i N) ((push f).map a)

abbrev dm (i : ℤ) (a : M ⟶ N) :=
  (push f).map ((dst f P i M).go (dst f P i N) a)

private lemma sq (i : ℤ) (a : M ⟶ N) (y : Y A) (v) :
    (comparison f P i N).app y ((sm f P i a).app y v) =
      (dm f P i a).app y ((comparison f P i M).app y v) :=
  congrArg (fun g => Hom.app g y v)
    (cmp_nat (dst f P i M) (src f P i M) (dst f P i N) (src f P i N) a)

variable [HigherAPI] {f P}

private lemma efface (h : Good f P M) :
    ∃ (J L : QC X) (a : M ⟶ J) (b : J ⟶ L),
      Good f P L ∧ SEPair ((push f).map a) ((push f).map b) ∧
      (∀ i, SEPair (dm f P i a) (dm f P i b)) ∧
      ∀ i, IsIso (comparison f P i J) := by
  obtain ⟨U, p, hu, flat, hp⟩ := affine_flat_atlas X
  have := hu.qcSepScheme
  have := hp.pull_faithful
  let K := (pull p).obj M
  let J := (push p).obj K
  let a : M ⟶ J := (pullPushAdj p).unit.app M
  have : Mono a := (pullPushAdj p).unit_mono_of_L_faithful M
  let L := cokernel a
  let b := cokernel.π a
  have s : SEPair a b := SEPair.cokernel a
  have zs (i : ℤ) := Sheet.exact_of_split
    (dst f P i M) (dst f P i J) (dst f P i L) s flat hp
    ((pullPushAdj p).left_triangle_components M)
  have pa := hu.affine_to p
  have pf := hu.affine_to (p ≫ f)
  let W (i) := (dst f P i M).pull flat
  have vanish (V : QC U) : ((push p).obj V).AcyclicOver f :=
    (acyclicOver_push_affine pa f V).mpr (HigherAPI.acyclicOver_affine pf V)
  have sj : Good f P J := by
    refine ⟨vanish K, fun i => ?_⟩
    have := cmp_affine (W i) (dst f P i J) pa
    exact (vanish _).of_iso (asIso (cmp (W i) (dst f P i J)))
  have les := HigherAPI.les f
  exact ⟨J, L, a, b, ⟨les.acyclic_right s h.base sj.base,
      fun i => les.acyclic_right (zs i) (h.more i) (sj.more i)⟩,
    les.sePair_zero s (h.base 0),
    fun i => les.sePair_zero (zs i) (h.more i 0),
    fun i => cmp_both (W i) _ _ flat pa pf⟩

private lemma inj (f : X ⟶ Y) (P : WPerf Y) {y : Y A} (hy : IsChart y) (i : ℤ) :
    ∀ M, Good f P M → Injective ((comparison f P i M).app y) := by
  obtain ⟨l, hl⟩ := tor_bound (P.obj y)
  have low (j) (hj : j < l) (M) (_ : Good f P M) :
      Injective ((comparison f P j M).app y) :=
    fun _ _ _ => ((src f P j M).bij hy.flat).1 ((hl j hj _).allEq _ _)
  induction i using Int.inductionOn' (b := l - 1) with
  | zero => exact low (l - 1) (by omega)
  | pred => exact low _ (by omega)
  | succ j _ ih =>
    intro M h
    obtain ⟨J, L, a, b, hl, s, z, e⟩ := efface h
    have ej i := (comparison f P i J).app_bijective y
    have surj : Surjective ((sm f P j b).app y) := by
      intro v
      obtain ⟨w, hw⟩ := (ses_here (z j) hy).2.2 ((comparison f P j L).app y v)
      obtain ⟨u, rfl⟩ := (ej j).2 w
      exact ⟨u, ih L hl ((sq f P j b y u).trans hw)⟩
    have inject : Injective ((sm f P (j+1) a).app y) :=
      Sheet.inject _ _ s hy (src f P _ J) (src f P _ L) (by rw [show j+1-1=j by omega]; exact surj)
    intro u v huv
    exact inject ((ej _).1 (by rw [sq, sq, huv]))

lemma compare_good (h : Good f P M) (i : ℤ) : IsIso (comparison f P i M) := by
  apply isIso_of_chart
  intro A y hy
  refine ⟨inj f P hy i M h, ?_⟩
  obtain ⟨J, L, a, b, hl, s, z, e⟩ := efface h
  obtain ⟨mono, exact, -⟩ := ses_here (z i) hy
  have ex : Exact ((sm f P i a).app y) ((sm f P i b).app y) :=
    Sheet.here _ _ _ s hy
  intro v
  obtain ⟨w, hw⟩ := ((comparison f P i J).app_bijective y).2 ((dm f P i a).app y v)
  have : (sm f P i b).app y w = 0 := by
    apply inj f P hy i L hl
    rw [sq, hw, exact.apply_apply_eq_zero]
    exact (map_zero ((comparison f P i L).appL y)).symm
  obtain ⟨u, rfl⟩ := (ex w).mp this
  exact ⟨u, mono ((sq f P i a y u).symm.trans hw)⟩

end Projection
end OAI.NumberTheory.Langlands.AG
