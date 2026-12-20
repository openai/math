module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Square

/-!
# Classical shadow of readouts and predictor guarantee
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

variable {R : Type*} [Ring R]

section
variable {M N : Type*} {p : M → R} {q : N → R} {i : M} {j : N}

def both (p : M → R) (q : N → R) (k : M × N) := p k.1 * q k.2

lemma Readout.Separator.both (hp : Readout.Separator p) (hq : Readout.Separator q) :
    Readout.Separator (both p q) :=
  fun v h ↦ hq _ fun j ↦ hp _ fun i ↦ by rw [← mul_assoc]; exact h (i,j)

/-- Local reading on a cut. -/
structure Pick (U : Cut R) (p : M → R) (i : M) : Prop where
  fix : U.Fixed (p i)
  kill {k v} : k ≠ i → v ∈ U → p k * v = 0

variable {U : Cut R}

lemma Pick.of_meas (hp : OrthogonalIdempotents p) (hu : U.Fixed (p i)) :
    Pick U p i :=
  ⟨hu, fun h hv ↦ by rw [← hu hv]; exact tail_zero (hp.ortho h) _⟩

lemma Pick.both (hp : Pick U p i) (hq : Pick U q j) : Pick U (both p q) (i,j) where
  fix := hp.fix.mul hq.fix
  kill := by
    rintro ⟨k,l⟩ v h hv
    change p k * q l * v = 0
    rw [mul_assoc]
    rcases eq_or_ne l j with rfl|hne
    · rw [hq.fix hv]
      exact hp.kill (fun he ↦ h (Prod.ext he rfl)) hv
    · rw [hq.kill hne hv,mul_zero]

end

variable [Lab R]

namespace Cut

variable {U : Cut R} {p : R}

lemma Fixed.move (h : U.Fixed p) (σ : Equiv.Perm ℕ) : (U.move σ).Fixed (ren σ p) := by
  intro x hx
  have a := congrArg (ren σ) (h (mem_move.mp hx))
  rwa [map_mul, Lab.ren_symm] at a

lemma Direct.move {J : Type*} {V : J → Cut R} (h : Direct V) (σ : Equiv.Perm ℕ) :
    Direct (fun i ↦ (V i).move σ) := by
  intro i
  obtain ⟨p,hp,kill⟩ := h i
  refine ⟨ren σ p,hp.move _,fun j hne x hx ↦ mem_ker.mpr ?_⟩
  have a := congrArg (ren σ) (mem_ker.mp (kill j hne (mem_move.mp hx)))
  rwa [map_mul, Lab.ren_symm, map_zero] at a

end Cut

/-- Normalized shadow, testing abstract events. -/
private lemma shadow_law {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    (probe : I → L → R) (sep : ∀ i, Readout.Separator (probe i))
    (comm : ∀ ⦃i j⦄, i ≠ j → ∀ a b, Commute (probe i a) (probe j b))
    (A : Corner R) :
    ∃ P : Law (I → L),
      ∀ {J : Type} (e : (I → L) → Prop) (s : Finset J) (V : J → Cut R),
        Cut.Direct V → (∀ k ∈ s, V k ≤ A.cut) →
        (∀ k ∈ s, ∀ x, ¬e x → ∃ i, V k ≤ ker (probe i (x i))) →
        ∑ k ∈ s, mass (V k) ≤ (P.avg fun x ↦ mark (e x)) * mass A.cut := by
  classical
  obtain ⟨w,nn,total,h⟩ := Readout.shadow probe sep comm A.cut
  refine ⟨⟨fun x ↦ w x / mass A.cut, fun x ↦ div_nonneg (nn x) A.mass_pos.le,
    by simp only [div_eq_mul_inv, ← Finset.sum_mul, total]; exact mul_inv_cancel₀ A.mass_pos.ne'⟩,
    fun e s V dir le test ↦ ?_⟩
  rw [Law.event_sum]
  change _ ≤ (∑ x ∈ _, w x / mass A.cut) * mass A.cut
  simp only [div_eq_mul_inv, ← Finset.sum_mul, inv_mul_cancel_right₀ A.mass_pos.ne']
  exact h _ s V dir le fun k hk x hx ↦ test k hk x fun he ↦
    hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

open Set Tag
open scoped BigOperators

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {E : Input t R} {G : Web I t.d}

variable [LinearOrder I] {W : Arena E G} {good : I → Prop}

namespace Square

lemma pick (S : Square W good) (i j l a) :
    Pick (S.joint i j l) (S.p i j a) (l a) :=
  Pick.of_meas (S.meas ..).toOrthogonalIdempotents (S.fix ..)

/-- Fresh pin pair per site, with two placement ranges disjoint. -/
structure Labelling (S : Square W good) where
  sep : ∀ i j, S.s i ≠ S.s' j
  pt : I × Bool → ℕ
  inj : Function.Injective pt
  away : ∀ i, pt i ∉ S.A.zone

namespace Labelling
variable {S : Square W good} (D : Labelling S)

def probe (i : I) : Obs L → R :=
  let x := D.pt (i,false)
  let y := D.pt (i,true)
  both (E.p (S.s i) x) (both (E.p (S.s' i) y) (E.p x y))

lemma separator (i) : Readout.Separator (D.probe i) :=
  let h x y := Readout.separator_of_meas (E.meas x y)
  (h _ _).both ((h _ _).both (h _ _))

lemma on (i l) : On ({S.s i, S.s' i} ∪ range (fun b ↦ D.pt (i,b))) (D.probe i l) :=
  (E.on (.inl (.inl rfl)) (.inr ⟨false,rfl⟩) _).mul
    ((E.on (.inl (.inr rfl)) (.inr ⟨true,rfl⟩) _).mul
      (E.on (.inr ⟨false,rfl⟩) (.inr ⟨true,rfl⟩) _))

lemma comm : ∀ ⦃i j⦄, i ≠ j → ∀ a b, Commute (D.probe i a) (D.probe j b) := by
  have cross i j : Disjoint ({S.s i, S.s' i} : Set ℕ) (range (fun b ↦ D.pt (j,b))) := by
    refine disjoint_left.mpr ?_
    rintro _ hx ⟨b,rfl⟩
    exact D.away _ (insert_subset (S.n₁.mem i)
      (singleton_subset_iff.mpr (S.n₂.mem i)) hx)
  intro i j h a b
  apply (D.on i a).comm (D.on j b)
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨?_,cross i j⟩,(cross j i).symm,?_⟩
  · simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨⟨S.n₁.inj.ne h,D.sep i j⟩,(D.sep j i).symm,S.n₂.inj.ne h⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    exact h (congrArg Prod.fst (D.inj hb.symm))

private def idx (i j : I) : Pin → I × Bool
  | .x => (i,false)
  | .r => (i,true)
  | .y => (j,false)
  | .s => (j,true)

lemma rename {i j} (h : i ≠ j) :
    ∃ σ : Equiv.Perm ℕ, S.A.cut.move σ = S.A.cut ∧
      ∀ l, Pick ((S.joint i j l).move σ) (D.probe i) (obs₁ l) ∧
           Pick ((S.joint i j l).move σ) (D.probe j) (obs₂ l) := by
  have inj : Function.Injective (idx i j) := by
    intro a b
    cases a <;> cases b <;> simp [idx,h,h.symm]
  obtain ⟨σ,hσ,pt⟩ := Colors.extend S.A.fin S.inj (D.inj.comp inj) S.away
    (fun _ ↦ D.away _)
  refine ⟨σ,S.A.loc.fixed hσ, fun l ↦ ?_⟩
  have link_fix (a) (mem : S.site i j a ∈ S.A.zone) :
      Pick ((S.joint i j l).move σ) (E.p (S.site i j a) ((D.pt ∘ idx i j) a)) (l (link a)) := by
    have f := (S.fix i j l (link a)).move σ
    rw [Square.p,E.rename,hσ mem,pt] at f
    exact Pick.of_meas (E.meas ..).toOrthogonalIdempotents f
  have side_fix (e : Side) :
      Pick ((S.joint i j l).move σ) (E.p ((D.pt ∘ idx i j) e.start)
        ((D.pt ∘ idx i j) e.stop)) (l (side e)) := by
    have f := (S.fix i j l (side e)).move σ
    rw [Square.p,extP,E.rename,pt,pt] at f
    exact Pick.of_meas (E.meas ..).toOrthogonalIdempotents f
  exact ⟨(link_fix .x (S.n₁.mem i)).both ((link_fix .r (S.n₂.mem i)).both (side_fix .u)),
    (link_fix .y (S.n₁.mem j)).both ((link_fix .s (S.n₂.mem j)).both (side_fix .v))⟩

end Labelling

variable [Fintype I] [Nonempty L] (S : Square W good)

/-- Joint classical law dominates readout event masses. -/
lemma shadow (sep : ∀ i j, S.s i ≠ S.s' j) :
    ∃ P : Law (I → Obs L),
    ∀ i j, i ≠ j → ∀ (e : Obs L → Obs L → Prop) (s : Finset (Tag → L)),
      (∀ l ∈ s, e (obs₁ l) (obs₂ l)) →
      ∑ l ∈ s, mass (S.joint i j l) ≤
        (P.avg fun x ↦ mark (e (x i) (x j))) * mass S.A.cut := by
  obtain ⟨pt, inj, away⟩ := Colors.fresh S.A.fin (I × Bool)
  let D : Labelling S := ⟨sep,pt,inj,away⟩
  obtain ⟨P,h⟩ := shadow_law D.probe D.separator D.comm S.A
  refine ⟨P, fun i j hne e s he ↦ ?_⟩
  obtain ⟨σ,hσ,pick⟩ := D.rename hne
  refine le_trans ?_ (h (fun x ↦ e (x i) (x j)) s _ ((S.direct i j).move σ)
    (fun l _ ↦ (Cut.move_mono σ (S.sub i j l)).trans_eq hσ) ?_)
  · simp
  · intro l hl x hx
    by_cases hi : x i = obs₁ l
    · have hj : x j ≠ obs₂ l := fun hj ↦ hx (by rw [hi,hj]; exact he l hl)
      exact ⟨j,fun _ hv ↦ mem_ker.mpr ((pick l).2.kill hj hv)⟩
    · exact ⟨i,fun _ hv ↦ mem_ker.mpr ((pick l).1.kill hi hv)⟩

theorem predict [Nonempty I] [Bi K] (sep : ∀ i j, S.s i ≠ S.s' j)
    (hits : G.Hits t.τ) (most : 𝔼 i, mark (¬good i) ≤ t.ξ) :
    ∃ D : Rule g L I, good D.j ∧
      ∃ r : I → ℝ, (∀ i, 0 ≤ r i) ∧ (𝔼 i, r i ≤ 2*g.ρ) ∧
        ∀ i, good i → i ≠ D.j → ∀ s : Finset (Tag → L),
          (∀ l ∈ s, D.error E.k i (obs₁ l) (obs₂ l)) →
          ∑ l ∈ s, mass (S.joint i D.j l) ≤ r i * mass S.A.cut := by
  obtain ⟨P,h⟩ := S.shadow sep
  obtain ⟨D,hj,herr⟩ := t.rule hits good most P E.k (by
    intro i j hi hj hlt hn
    refine ⟨W.label i j, le_of_mul_le_mul_right ?_ S.A.mass_pos⟩
    exact (S.heavy_bound hi hj).trans (h i j hlt.ne _ _ fun l hl ↦
      S.heavy_sync hi ⟨hlt.le,hn⟩ hl))
  exact ⟨D,hj,_,fun i ↦ P.nonneg fun _ ↦ mark.nn, herr,
    fun i hi ne s he ↦ h i _ ne (fun x y ↦ good i ∧ D.error E.k i x y) s
      (fun l hl ↦ ⟨hi,he l hl⟩)⟩

end Square
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
