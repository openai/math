module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Box

/-! Feeding an operator array by a rational array with endpoint multipliers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Analysis.Langlands

open Tensor Classical

variable {X I J A : Type} [Ring A] [Algebra ℚ A]

/-- A rational array on an auxiliary table, a local map of its indices,
and a choice of operator multipliers at each endpoint. -/
structure Feed (x y : X) (F : Table X I) (f : I → A) where
  K : Type
  [fin : Fintype K]
  H : Table X K
  u : K → I
  b : K → A
  a : K → A
  c : K → ℚ
  loc : ∀ z i j, H.fmt.eqAt z i j → F.fmt.eqAt z (u i) (u j)
  left : ∀ i j, H.fmt.eqAt x i j → b i = b j
  right : ∀ i j, H.fmt.eqAt y i j → a i = a j
  fair : ∀ k, c k ≠ 0 → F.s (u k) ≤ H.s k
  emit : ∀ i, f i = ∑ k, if u k = i then c k • (b k * a k) else 0

attribute [instance] Feed.fin

def Fed (x y : X) (p : Price X ℚ) (F : Table X I) (f : I → A) (d : EReal) : Prop :=
  ∃ l : Feed x y F f, wExtend (l.H.quote p l.c) ≤ d

variable {x y : X} {p : Price X ℚ} {F : Table X I} {f : I → A} {d : EReal}

namespace Fed

theorem mono (h : Fed x y p F f d) {e} (le : d ≤ e) : Fed x y p F f e :=
  h.imp fun _ hl => hl.trans le

theorem of_scalar [Finite I] (t : I → ℚ) :
    Fed x y p F (scalar A t) (wExtend (F.quote p t)) := by
  let := Fintype.ofFinite I
  exact ⟨{
    K := I
    H := F
    u := id
    b := 1
    a := 1
    c := t
    loc _ _ _ h := h
    left _ _ _ := rfl
    right _ _ _ := rfl
    fair _ _ := le_rfl
    emit := by simp [scalar]
  }, le_rfl⟩

variable [ScoreAPI] (hp : p.Law .trivial)
include hp

theorem tensor [Finite J] (h : Fed x y p F f d) (G : Table X J) (t : J → ℚ) :
    Fed x y p (F.prod G) (times f t) (d + wExtend (G.quote p t)) := by
  obtain ⟨l,hl⟩ := h
  let := Fintype.ofFinite J
  let n : Feed x y (F.prod G) (times f t) := {
    K := l.K × J
    H := l.H.prod G
    u z := (l.u z.1,z.2)
    b z := l.b z.1
    a z := l.a z.1
    c z := l.c z.1 * t z.2
    loc _ _ _ he := ⟨l.loc _ _ _ he.1,he.2⟩
    left _ _ he := l.left _ _ he.1
    right _ _ he := l.right _ _ he.1
    fair _ hz := add_le_add (l.fair _ (left_ne_zero_of_mul hz)) le_rfl
    emit := by
      rintro ⟨i,j⟩
      simp only [times,l.emit, Finset.smul_sum, Fintype.sum_prod_type, Prod.mk.injEq]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases he : l.u k = i
      · rw [ite_eq_left he, ← mul_smul, mul_comm]
        simp [he]
      · simp [he]
  }
  refine ⟨n, ?_⟩
  have e : n.H.quote p n.c = l.H.quote p l.c + G.quote p t :=
    hp.score.prod _ _ l.H.valid G.valid
  rw [e,wExtend_add]
  exact add_le_add hl le_rfl

omit [ScoreAPI] hp in
private theorem fiber {K J : Type} [Fintype K] (u : K → J) (c : K → ℚ) (j : J) :
    (∑ᶠ k : {k // u k = j}, c k) = ∑ k, if u k = j then c k else 0 := by
  rw [finsum_eq_sum_of_fintype]
  exact Fintype.sum_of_injective _ Subtype.val_injective _ _
    (fun k hk => ite_eq_right (fun h => hk ⟨⟨k,h⟩,rfl⟩)) (fun k => (ite_eq_left k.2).symm)

theorem scalar_le [Finite I] {D : Club} (hD : D.Stable)
    (ha : Activates D p x y) (ok : D.ok A) (t : I → ℚ)
    (h : Fed x y p F (scalar A t) d) :
    wExtend (F.quote p t) ≤ d := by
  obtain ⟨l,hl⟩ := h
  let U := Set.range l.b
  let V := Set.range l.a
  let : Fintype U := Fintype.ofFinite _
  let : Fintype V := Fintype.ofFinite _
  let b : l.K → U := Set.rangeFactorization l.b
  let a : l.K → V := Set.rangeFactorization l.a
  let v (k) := (l.u k,b k,a k)
  let r (z) := ∑ᶠ k : {k // v k = z}, l.c k
  have play : Plays Subtype.val Subtype.val r (scalar A t) := by
    intro i
    rw [l.emit, ← Fintype.sum_prod_type']
    simp only [r, fiber, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [v, Prod.mk.injEq]
    by_cases hi : l.u k = i
    · simp only [hi, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (b k,a k), ite_eq_left ⟨rfl,rfl⟩]
      · rfl
      · intro z _ hn
        exact ite_eq_right fun h => hn (Prod.ext h.1.symm h.2.symm)
      · simp
    · simp [hi]
  refine (wExtend_mono ((active_score hD hp ha ok F.fmt F.s play).trans ?_)).trans hl
  refine hp.score.push_le rfl _ _ _ _ l.H.valid ?_ l.fair
  intro z i j _ _ he
  refine ⟨l.loc z i j he, (Format.single_eqAt ..).mpr ?_, (Format.single_eqAt ..).mpr ?_⟩
  · rintro rfl
    exact Subtype.ext (l.left _ _ he)
  · rintro rfl
    exact Subtype.ext (l.right _ _ he)

end Fed
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
