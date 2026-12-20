module
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.RankCircuits.EC.Weierstrass

/-!
# Theta monomial sections

* `mon`, `monOver`: raw sections.
* `MonomialAPI.expansion`: expansion with coefficients in sections of a
  base line.
* `monBasis`: basis on the relative curve over a ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo Weight weights mem_weights weight_eq xpow ypow)

variable {E : Geo} {S : Space} {n i : ℕ}

@[implicit_reducible]
def mon (E : Geo) (n i : ℕ) : Val (Curve E) :=
  Z E ^ (n-i) * X E ^ xpow i * Y E ^ ypow i

theorem mon_apply (n i : ℕ) {R : LR} (p : Curve E R) :
    mon E n i p = Z E p ^ (n-i) * X E p ^ xpow i * Y E p ^ ypow i :=
  rfl

@[implicit_reducible]
def monOver (E : Geo) (S : Space) (n i : ℕ) : Val (Curve.over E S) :=
  (Hom.snd _ _).val (mon E n i)

@[simp] theorem monOver_apply (n i : ℕ) {R : LR} (p : Curve.over E S R) :
    monOver E S n i p = mon E n i p.2 := rfl

theorem section_mon [ThetaAPI] (E : Geo) (h : i ∈ weights n) :
    (n • θ E).Section (mon E n i) := by
  have hs := (((section_Z E).pow (n-i)).mul ((section_X E).pow (xpow i))).mul
    ((section_Y E).pow (ypow i))
  obtain ⟨le,ne⟩ := mem_weights.mp h
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul,
    add_assoc, mul_comm _ 2, mul_comm _ 3, weight_eq ne, Nat.sub_add_cancel le] at hs
  exact hs

theorem section_monOver [ThetaAPI] (E : Geo) (S : Space) (h : i ∈ weights n) :
    (n • θOver E S).Section (monOver E S n i) := by
  rw [θOver, ← Line.nsmul_pull]
  exact (section_mon E h).pull _

/-- Expansion in monomials with raw sections on the base as coefficients. -/
def monSum (E : Geo) (c : Weight n → Val S) : Val (Curve.over E S) :=
  ∑ i, (Hom.fst _ _).val (c i) * monOver E S n i

theorem monSum_apply (c : Weight n → Val S) {R : LR} (p : Curve.over E S R) :
    monSum E c p = ∑ i, c i p.1 * mon E n i p.2 :=
  map_sum (Val.eval p) _ _

theorem section_monSum [ThetaAPI] (E : Geo) {L : Line S} {c : Weight n → Val S}
    (hc : ∀ i, L.Section (c i)) :
    (L.pull (Hom.fst _ _) + n • θOver E S).Section (monSum E c) := by
  rw [monSum, ← Line.mem_sections]
  exact Submodule.sum_mem _ fun i _ =>
    ((hc i).pull _).mul (section_monOver E S i.property)

class MonomialAPI : Prop where
  expansion {E : Geo} {S : Space} (h : GoodOn E S)
      {L : Line S} {n : ℕ} {t : Val (Curve.over E S)}
      (ht : (L.pull (Hom.fst _ _) + n • θOver E S).Section t) :
    ∃! c : Weight n → Val S, (∀ i, L.Section (c i)) ∧ t = monSum E c
  exists_basis (E : Geo) (A : Type) [CommRing A] [Smooth E A] (n : ℕ) :
    ∃ b : Module.Basis (Weight n) A (n • θOver E (Spec A)).Γ,
      ∀ i, (b i).val = monOver E (Spec A) n i

variable [MonomialAPI]

/-- Monomial basis of sections. -/
def monBasis (E : Geo) (A : Type) [CommRing A] [Smooth E A] (n : ℕ) :
    Module.Basis (Weight n) A (n • θOver E (Spec A)).Γ :=
  (MonomialAPI.exists_basis E A n).choose

@[simp] theorem monBasis_val (E : Geo) (A : Type) [CommRing A] [Smooth E A]
    (i : Weight n) :
    (monBasis E A n i).val = monOver E (Spec A) n i :=
  (MonomialAPI.exists_basis E A n).choose_spec i

variable {A : Type} [CommRing A] [Smooth E A]

theorem monBasis_sum (c : Weight n → A) :
    (∑ i, c i • monBasis E A n i).val = ∑ i, c i • monOver E (Spec A) n i := by
  simp

theorem mon_expansion {t : Val (Curve.over E (Spec A))}
    (ht : (n • θOver E (Spec A)).Section t) :
    ∃! c : Weight n → A, t = ∑ i, c i • monOver E (Spec A) n i := by
  let s : (n • θOver E (Spec A)).Γ := ⟨t,ht⟩
  let b := monBasis E A n
  have key (c : Weight n → A) :
      t = ∑ i, c i • monOver E (Spec A) n i ↔ c = b.equivFun s := by
    rw [← monBasis_sum]
    change s.val = (∑ i, c i • b i).val ↔ _
    rw [← Subtype.ext_iff,
      ← Module.Basis.equivFun_symm_apply]
    exact eq_comm.trans (b.equivFun.symm_apply_eq)
  exact ⟨_,(key _).mpr rfl, fun c => (key c).mp⟩

end OAI.NumberTheory.BSD.AG.Curve
