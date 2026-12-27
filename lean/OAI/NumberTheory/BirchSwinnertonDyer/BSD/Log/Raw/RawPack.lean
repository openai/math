module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RankRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.SupportSys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀


namespace BSD.Log.Raw

/-! # Explicit packs on raw projectives

Uses the sigma-coordinate sums of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum`, and
splits idempotents simply by retaining the raw shape.
We choose Fintype and DecidableEq structures once for each finite
type (`Fintype.ofFinite`, `Classical.typeDecidableEq`).
-/

open scoped Classical

variable {R : Type v} [Ring R]

theorem idem_matrix {X : Raw R} (e : X ⟶ X) (h : e ≫ e = e) :
    e.matrix * e.matrix = e.matrix :=
  congrArg Proj.Hom.matrix h

/-- Concrete finite sums and image objects. -/
@[instance_reducible]
def pack (R : Type v) [Ring R] : Pack (Raw R) where
  sum {I} _ := letI := Fintype.ofFinite I; sum
  ι {I} _ := letI := Fintype.ofFinite I; sumIncl
  π {I} _ := letI := Fintype.ofFinite I; sumProj
  ι_π_self {I} _ X i := letI := Fintype.ofFinite I; sumIncl_proj (X:=X) i
  ι_π_ne {I} _ X _ _ h := letI := Fintype.ofFinite I; sumIncl_proj_ne (X:=X) h
  total {I} inst X := by
    let d := Fintype.ofFinite I
    rw [show (@Finset.univ I inst) = @Finset.univ I d by rw [Subsingleton.elim inst d]]
    let := d; exact sum_total X
  im {X} e h := mk X.shape e.matrix (idem_matrix e h)
  incl e h := hom e.matrix (idem_matrix e h) e.left_matrix
  proj e h := hom e.matrix e.right_matrix (idem_matrix e h)
  incl_proj e h := Proj.Hom.ext_matrix (idem_matrix e h)
  proj_incl e h := Proj.Hom.ext_matrix (idem_matrix e h)

variable {I : Type} {J : I → Type} {P : Plot R} {b : Budget I}
  {X Y : ∀ i, J i → Raw R}

section
variable [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

theorem goodMaps_sumMap {f : ∀ i j, X i j ⟶ Y i j}
    (hc : ScaledModerate b.v b.T (fun i => Fintype.card (J i)))
    (h : GoodMaps P (b.comp Sigma.fst) (fun p : Sigma J => f p.1 p.2)) :
    GoodMaps P b (fun i => sumMap (f i)) :=
  h.diag hc

theorem goodObjs_sum (hc : ScaledModerate b.v b.T (fun i => Fintype.card (J i)))
    (h : GoodObjs P (b.comp Sigma.fst) (fun p : Sigma J => X p.1 p.2)) :
    GoodObjs P b (fun i => sum (X i)) :=
  h.diag hc

theorem goodMaps_sumIncl (hc : ScaledModerate b.v b.T (fun i => Fintype.card (J i)))
    (h : GoodObjs P (b.comp Sigma.fst) (fun p : Sigma J => X p.1 p.2)) :
    GoodMaps P (b.comp Sigma.fst) (fun p : Sigma J => sumIncl (X p.1) p.2) :=
  (h.diag hc).cols

theorem goodMaps_sumProj (hc : ScaledModerate b.v b.T (fun i => Fintype.card (J i)))
    (h : GoodObjs P (b.comp Sigma.fst) (fun p : Sigma J => X p.1 p.2)) :
    GoodMaps P (b.comp Sigma.fst) (fun p : Sigma J => sumProj (X p.1) p.2) :=
  (h.diag hc).rows

end

instance (P : Plot R) : (tameSys P).Packs (pack R) where
  sum {I u J} _ X hc h := by
    let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card] at hc
    exact goodObjs_sum (b:=.basic u) (X:=X) (hc.scaled _) h
  ι {I u J} _ X hc h := by
    let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card] at hc
    apply goodMap
    exact goodMaps_sumIncl (b:=.basic u) (X:=X) (hc.scaled _) h
  π {I u J} _ X hc h := by
    let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card] at hc
    apply goodMap
    exact goodMaps_sumProj (b:=.basic u) (X:=X) (hc.scaled _) h
  im _ h he := (goodMap_iff h h).mp he
  incl _ h he := by apply goodMap; exact (goodMap_iff h h).mp he
  proj _ h he := by apply goodMap; exact (goodMap_iff h h).mp he

instance (S : Subring R) : (supportSys S).Packs (pack R) where
  sum {I u J} _ X _ h i := by
    let := Fintype.ofFinite (J i)
    exact sum_over (X:=X i) (fun j => h ⟨i,j⟩)
  ι {I u J} _ X _ h p := by
    let := Fintype.ofFinite (J p.1)
    exact sumIncl_over (X:=X p.1) (fun j => h ⟨p.1,j⟩) p.2
  π {I u J} _ X _ h p := by
    let := Fintype.ofFinite (J p.1)
    exact sumProj_over (X:=X p.1) (fun j => h ⟨p.1,j⟩) p.2
  im _ _ h := h
  incl _ _ h := h
  proj _ _ h := h

end BSD.Log.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
