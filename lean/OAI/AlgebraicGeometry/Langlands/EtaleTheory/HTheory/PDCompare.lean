module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ResidueCompare
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PDMap

/-! # Filtered comparison from the diagonal -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space
open scoped TensorProduct

variable {K R : Type} [Field K] [Field R]
variable {D : HTheory K K} {E : HTheory K R}
variable {B : Type} [Field B] [Algebra K B] [Algebra R B]
variable {F : D.Filtration} {U : ℤ → AddSubgroup B} {cmp : PeriodMap D E B}
variable {X Y : Over (spec K)} {d i n : ℕ} {S : Square X d}

variable {z : D.H S.Y (2*d)} {w : E.H S.Y (2*d)}

section
omit [Algebra K B]

/-- Weight on scalars alone. -/
def scalarFil (E : HTheory K R) (U : ℤ → AddSubgroup B)
    (X : Over (spec K)) (n : ℕ) (r : ℤ) : AddSubgroup (E.HB B X n) :=
  filScalar R U _ r

/-- Total weight with module filtration. -/
def totalFil (E : HTheory K R) (U : ℤ → AddSubgroup B) (G : E.Filtration)
    (X : Over (spec K)) (n : ℕ) (r : ℤ) : AddSubgroup (E.HB B X n) :=
  filTensor U (G X n) r

lemma mem_totalFil {G : E.Filtration} {a : ℕ} {r : ℤ} {b : B} {x : E.H X n}
    (hb : b ∈ U (r - a)) (hx : x ∈ G X n a) :
    b • (E.H _).inc B x ∈ E.totalFil U G X n r := by
  rw [GAlg.smul_inc]
  exact tmul_filTensor hb hx
end

namespace PeriodLaws

variable (hp : PeriodLaws D E F U cmp)

lemma hom_filtered (hx : SP X) {a} {x} (h : x ∈ F X n a) :
    hp.hom hx n ((D.H _).inc B x) ∈ E.scalarFil U X n a := by
  rw [hp.hom_inc]
  exact hp.filtered hx h

include hp in
lemma orientation_fil (hw : E.PD S w) {r : ℤ} {x} (hx : x ∈ E.scalarFil U X (2*d) r) :
    (hw.baseChange B).orientation x ∈ U r := by
  have hφ (y) : (hw.baseChange B).orientation ((E.H X).inc B y) ∈ U 0 := by
    rw [hw.baseChange_orientation B]
    exact hp.constR _
  exact hp.coeff.form _ hφ hx

namespace Scales

variable {hp} {τ : B} (h : hp.Scales τ) (hw : E.PD S w)
variable (hs : hp.hom S.spY _ ((D.H _).inc B z) = τ^d • (E.H _).inc B w)
include h hw hs

lemma pd (hd : D.Basic) (hz : D.Central S z) : D.PD S z := by
  apply hd.pd S hz
  intro h0
  have hn := smul_ne_zero (pow_ne_zero d h.ne) (hw.baseChange B).nonzero
  rw [← map_smul, ← hs, ← hp.hom_pull S.spX S.spY, GAlg.Hom.baseChange_inc,
    show D.pull _ _ _ = _ from h0, map_zero, map_zero] at hn
  exact hn rfl

lemma pdMap (hz : D.PD S z) :
    GAlg.PDMap (hz.baseChange B) (hw.baseChange B)
      (hp.hom S.spX) (hp.hom S.spY) (τ^d) where
  cross_map := hp.hom_cross S.spX S.spX S.spY _ _
  point_map := hp.hom_pull S.spX S.spY _
  scale := hs
  ne := pow_ne_zero _ h.ne

lemma pairing_fil (hz : D.PD S z) {r : ℤ} {v}
    (hv : hp.hom S.spX i v ∈ E.scalarFil U X i r)
    {j b : ℕ} (e : j+i=2*d) {y} (hy : y ∈ F X j b) :
    (hz.baseChange B).orientation ((D.HB B X).cup e ((D.H X).inc B y) v) ∈
      U (-(d : ℤ) + (b + r)) := by
  rw [(h.pdMap hw hs hz).pairing]
  refine hp.coeff.mul ?_ (hp.orientation_fil hw ?_)
  · simpa using hp.coeff.pow h.inv d
  · exact hp.coeff.bilin _ (hp.hom_filtered S.spX hy) hv

lemma reflect (hz : D.PD S z) (hf : D.Filtered F) (hzf : z ∈ F S.Y (2*d) d)
    {r : ℤ} {v} (hv : hp.hom S.spX i v ∈ E.scalarFil U X i r) :
    v ∈ D.totalFil U F X i r := by
  rw [← (hz.baseChange B).act_self v]
  change z ∈ ((D.totalFil U F X i r).comap (((hz.baseChange B).act i).flip v)).comap
    ((D.H S.Y).inc B)
  apply hf.kunneth S.spX S.spX S.spY S.sq hzf
  intro i' j a b e hab x y hx hy
  change (hz.baseChange B).act i ((D.H _).inc B (D.cross S.l S.r e x y)) v ∈ D.totalFil U F X i r
  rw [← GAlg.baseChange_cross]
  by_cases hi : i = i'
  · subst i'
    rw [(hz.baseChange B).act_cross]
    apply mem_totalFil _ hx
    rw [show r - (a : ℤ) = -d + (b+r) by omega]
    exact h.pairing_fil hw hs hz hv _ hy
  rw [(hz.baseChange B).act_cross_of_ne _ hi]
  exact zero_mem _

lemma compared (hz : D.PD S z) (hf : D.Filtered F) (hzf : z ∈ F S.Y (2*d) d) :
    Compared D E F U cmp S.spX where
  finite := hz.finite
  bijective := (h.pdMap hw hs hz).bijective
  filtered_iff _ _ := ⟨h.reflect hw hs hz hf hzf, hp.extend_filtered _⟩

end Scales

lemma compared_sq (S : Square X d) (hd : D.DRLaws F) (he : E.Basic)
    (hepos : 0 < d → ∀ ρ : Resolution d S.diag, ∃ h : E.Residue ρ, E.PD S h.z)
    {τ : B} (h : hp.Scales τ) :
    Compared D E F U cmp S.spX := by
  rcases d.eq_zero_or_pos with rfl | pos
  · refine h.compared (he.pd_zero S) ?_ (hd.basic.pd_zero S) hd.filtered ?_
    · simp
    · rw [hd.filtered.zero S.spY]; trivial
  obtain ⟨ρ, hz, hzf⟩ := hd.residue S pos
  obtain ⟨hw, hpw⟩ := hepos pos ρ
  have hs := h.diagonal hz hw
  exact h.compared hpw hs (h.pd hpw hs hd.basic hz.central) hd.filtered hzf


lemma hom_bijective (hx : SP X) (hc : Compared D E F U cmp hx) (n : ℕ) :
    Function.Bijective (hp.hom hx n) := hc.bijective n

lemma hom_reflect (hx : SP X) (hc : Compared D E F U cmp hx)
    {r : ℤ} {x : D.HB B X n} (h : hp.hom hx n x ∈ E.scalarFil U X n r) :
    x ∈ D.totalFil U F X n r := (hc.filtered_iff r x).mp h

variable (C : Components X) (hd : D.DRLaws F) (he : E.Basic)
variable (hc : ∀ a, Compared D E F U cmp (C.sp a))
include hd hc

include he in
lemma bijective_components (n : ℕ) : Function.Bijective (hp.hom C.spX n) := by
  constructor
  · intro x y hxy
    refine hd.basic.components_extB B C fun a =>
      (hp.hom_bijective _ (hc a) n).1 ?_
    rw [hp.hom_pull _ C.spX, hp.hom_pull _ C.spX, hxy]
  intro y
  choose x hx using fun a =>
    (hp.hom_bijective _ (hc a) n).2 (E.pullB B (C.inc a) n y)
  refine ⟨∑ a, hd.basic.insertB B C a (x a), he.components_extB B C fun a => ?_⟩
  rw [← hp.hom_pull (C.sp a), Basic.pull_insertB_sum]
  exact hx _

lemma reflect_components {r : ℤ} {x : D.HB B X n}
    (h : hp.hom C.spX n x ∈ E.scalarFil U X n r) :
    x ∈ D.totalFil U F X n r := by
  rw [← hd.basic.insertB_sum B C x]
  apply AddSubgroup.sum_mem
  intro a _
  have hx : D.pullB B (C.inc a) n x ∈ D.totalFil U F _ n r := by
    apply hp.hom_reflect _ (hc a)
    rw [hp.hom_pull _ C.spX]
    exact baseChange_filScalar _ h
  exact baseChange_filTensor (hd.basic.insert C a)
    (fun _ _ => hd.basic.insert_filtered C hd.filtered) hx

include he hp in
lemma compared_components : Compared D E F U cmp C.spX where
  finite n := hd.basic.components_finite C (fun a => (hc a).finite n)
  bijective := hp.bijective_components C hd he hc
  filtered_iff _ _ := ⟨hp.reflect_components C hd hc, hp.extend_filtered C.spX⟩

end PeriodLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
