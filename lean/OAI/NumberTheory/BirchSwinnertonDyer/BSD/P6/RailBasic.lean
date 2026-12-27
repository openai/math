module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Zones
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Functors

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd

/-!
# Precision rails

At parameter u, a Rail chooses a precision range and positive/bilateral.
The geometry uses Phase fees proportional to ε times precision.
Rail controls PM categories on each zone.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}

namespace P6

structure Rail (u : I → ℝ) where
  N : I → ℝ
  roof : I → ℝ
  bi : Bool
  one_le_roof : ∀ i, 1 ≤ roof i
  nonneg : ∀ i, 0 ≤ N i
  roof_bound : Lin u roof
  bound : ExpLin u N

namespace Rail
variable {u : I → ℝ} {v : J → ℝ} {w : K → ℝ}
variable (P : Rail u)

lemma roof_pos (i) : 0 < P.roof i := zero_lt_one.trans_le (P.one_le_roof i)

abbrev unit {N : I → ℝ} (hu : ∀ i, 0 ≤ N i) (h : ExpLin u N) (bi : Bool := false) :
    Rail u where
  N := N
  roof _ := 1
  bi := bi
  one_le_roof _ := le_rfl
  nonneg := hu
  roof_bound := Lin.const _ _
  bound := h

/-- Permission to pull, lowering precision and relaxing support conditions. -/
structure Pass (P : Rail u) (Q : Rail v) (r : J → I) : Prop where
  param : Lin v (u ∘ r)
  roof : ∃ c, 0 < c ∧ ∀ j, P.roof (r j) ≤ c * Q.roof j
  fee : ∃ c, 0 < c ∧ ∀ j, c * (Q.N j + 1) ≤ P.N (r j) + 1
  bi : P.bi = true → Q.bi = true

abbrev pullTo (r : J → I) (h : Lin v (u ∘ r)) : Rail v where
  N := P.N ∘ r
  roof := P.roof ∘ r
  bi := P.bi
  one_le_roof _ := P.one_le_roof _
  nonneg _ := P.nonneg _
  roof_bound := (P.roof_bound.comp r).mono h
  bound := (P.bound.comp r).mono h

lemma pass_pullTo (r : J → I) (h : Lin v (u ∘ r)) : P.Pass (P.pullTo r h) r :=
  ⟨h, ⟨1,zero_lt_one,fun _ => (one_mul _).ge⟩, ⟨1,zero_lt_one,fun _ => (one_mul _).le⟩, id⟩

lemma pass_id : P.Pass P id :=
  P.pass_pullTo id (Lin.refl u)

abbrev both : Rail u := {P with bi := true}

lemma pass_both : P.Pass P.both id :=
  ⟨P.pass_id.param,P.pass_id.roof,P.pass_id.fee,fun _ => rfl⟩

variable {P} {Q : Rail v} {R : Rail w} {r : J → I}

lemma Pass.trans {s : K → J} (h : P.Pass Q r) (k : Q.Pass R s) :
    P.Pass R (r ∘ s) := by
  refine ⟨k.param.trans (h.param.comp s),?_,?_,fun b => k.bi (h.bi b)⟩
  · obtain ⟨a,ha,h₁⟩ := h.roof
    obtain ⟨b,hb,h₂⟩ := k.roof
    exact ⟨_,mul_pos ha hb,fun i =>
      (h₁ _).trans ((mul_le_mul_of_nonneg_left (h₂ _) ha.le).trans (mul_assoc ..).ge)⟩
  · obtain ⟨a,ha,h₁⟩ := h.fee
    obtain ⟨b,hb,h₂⟩ := k.fee
    exact ⟨_,mul_pos ha hb,fun i =>
      (mul_assoc ..).le.trans ((mul_le_mul_of_nonneg_left (h₂ _) ha.le).trans (h₁ _))⟩


variable (P)

/-- Soft parameters at a context and zone. -/
abbrev pm (C : Context) (s : Finset ℝ) : PMBase C.R.W.arch I where
  u := u
  S _ := C.RS s
  prec := P.N
  prec_nonneg := P.nonneg
  pos := P.roof
  pos_nonneg i := (P.roof_pos _).le
  neg i := if P.bi then P.roof i else 0
  neg_nonneg i := by split; exact (P.roof_pos _).le; exact le_rfl

abbrev Cat (C : Context) (s : Finset ℝ) :=
  (P.pm C s).Cat

variable {P}

lemma Pass.re_le (h : P.Pass Q r) (C : Context) {s t : Finset ℝ} (hst : s ⊆ t) :
    Reindex (P.pm C s).ctrl r (Q.pm C t).ctrl := by
  obtain ⟨a,ha,h₁⟩ := h.roof
  obtain ⟨b,hb,h₂⟩ := h.fee
  refine ((P.pm C s).rePull r).trans (((P.pm C s).pull r).weaken_soft (Q.pm C t)
    h.param.poly (fun _ => C.RS_mono hst)
    ha ?_ h₁ hb (Poly.const _ 1) (fun j => (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) hb.le).trans (h₂ _)))
  intro j
  by_cases e : P.bi = true
  · simpa [pm,PMBase.pull,e,h.bi e] using h₁ j
  · change (if P.bi then _ else (0 : ℝ)) ≤ _
    rw [ite_eq_right e]
    exact mul_nonneg ha.le ((Q.pm C t).neg_nonneg j)

lemma Pass.re (h : P.Pass Q r) (C : Context) (s) :
    Reindex (P.pm C s).ctrl r (Q.pm C s).ctrl :=
  h.re_le C le_rfl

abbrev Pass.pull (h : P.Pass Q r) (C : Context) (s : Finset ℝ) :
    P.Cat C s ⥤ Q.Cat C s :=
  (h.re C s).functor

variable (P)
lemma kron {C : Context} {s t z : Finset ℝ} (hz : C.Zone z) (d : SplitZone s t z) :
    Kronecker (P.pm C s).ctrl (P.pm C t).ctrl (P.pm C z).ctrl :=
  PMBase.kronecker _ _ _ (P.pass_id.re_le C d.sub_left) (P.pass_id.re_le C d.sub_right)
    (fun _ _ hx _ hy =>
      (hz.mono d.sub_left).RS_comm (hz.mono d.sub_right) d.disjoint hx hy)

abbrev tensor {C : Context} {s t z : Finset ℝ} (hz : C.Zone z) (d : SplitZone s t z) :
    BiAdd (P.Cat C s) (P.Cat C t) (P.Cat C z) :=
  (P.kron hz d).biAdd


/-! ### Phase allowance

A convenient payment condition.  The arch pole fee is
`reserve` dollars per unit of thickness at the receiving axis.
This formula is only for seams of time span at most 1/2.
-/

/-- Phase allowance. -/
def Reserve (thick fee : I → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ i, thick i * (1000000 + ε * (P.N i + 1)) ≤ fee i
variable {P}
variable {thick fee : I → ℝ}

lemma reserve_by (ε : ℝ) (hε : 0 < ε) :
    P.Reserve thick (fun i => thick i * (1000000 + ε * (P.N i + 1))) :=
  ⟨_, hε, fun _ => le_rfl⟩

lemma Reserve.mono {thick' fee' : I → ℝ} (h : P.Reserve thick fee)
    (ht : thick' ≤ thick) (hf : fee ≤ fee') :
    P.Reserve thick' fee' := by
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε,hε,fun i => le_trans ?_ ((h i).trans (hf i))⟩
  exact mul_le_mul_of_nonneg_right (ht i) (by have := P.nonneg i; positivity)

lemma Reserve.nonneg (h : P.Reserve thick fee) (i) (ht : 0 ≤ thick i) : 0 ≤ fee i := by
  obtain ⟨ε,hε,h⟩ := h
  have := P.nonneg i
  exact le_trans (by positivity) (h i)

lemma Reserve.mul_left (h : P.Reserve thick fee) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    P.Reserve (fun i => a i * thick i) (fun i => a i * fee i) := by
  obtain ⟨ε,hε,h⟩ := h
  exact ⟨ε,hε,fun i => (mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left (h i) (ha i))⟩
lemma Reserve.pass (h : P.Reserve thick fee) (ht : ∀ i, 0 ≤ thick i)
    (hr : P.Pass Q r) :
    Q.Reserve (thick ∘ r) (fee ∘ r) := by
  obtain ⟨ε,hε,h⟩ := h
  obtain ⟨c,hc,g⟩ := hr.fee
  refine ⟨_,mul_pos hε hc,fun j => le_trans ?_ (h (r j))⟩
  apply mul_le_mul_of_nonneg_left _ (ht _)
  exact add_le_add_right ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left (g j) hε.le)) _

end Rail
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
