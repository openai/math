module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Laws

/-!
# Polynomial formulas on reference caps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

namespace Construction

open ED.Code

variable {ι : Type} {R : Type} [CommRing R] [Algebra K0 R]

def Degree (p : Poly ι) (d : ℕ) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K0 R] (Q : ι → Mat R) {s : Set R},
    (∀ i, entries (Q i) ⊆ s) → Built s d (subst Q p)

def pair (i : ι) {d} (u v : Word d) : Poly ι :=
  ∏ k, MvPolynomial.X (i,u k,v k)

lemma pair_eval (Q : ι → Mat R) (i : ι) {d} (u v : Word d) :
    subst Q (pair i u v) = ∏ k, Q i (u k) (v k) := by
  simp [pair,subst]

lemma pair_degree (i : ι) {d} (u v : Word d) : Degree (pair i u v) d := by
  intro R _ _ Q s hs
  rw [pair_eval]
  suffices ∀ t : Finset (Fin d), Built s t.card (∏ k ∈ t, Q i (u k) (v k)) by simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using Built.one
  | @insert k t h ih =>
    rw [Finset.card_insert_of_notMem h,Finset.prod_insert h,add_comm]
    exact (Built.var (hs i ⟨_,_,rfl⟩)).mul ih

def pair₂ (u v : Word₂) : Poly Bool :=
  pair false u.1 v.1 * pair true u.2 v.2

lemma pair₂_degree (u v : Word₂) : Degree (pair₂ u v) 10 := by
  intro R _ _ Q s hs
  rw [pair₂,map_mul]
  exact ((pair_degree _ _ _ Q hs).mul (pair_degree _ _ _ Q hs)).mono (by decide)

variable [Quartic]

lemma frame (Q : ι → Mat K0) (i : ι) {x} (h : IsRef x (Q i)) (d : ℕ) :
    ∃ r : Word d → K0, (∑ v, mon v x * r v) = 1 ∧
      ∀ u v, subst Q (pair i u v) = mon u x * r v := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨fun v => ∏ k, a (v k), ?_, fun u v => ?_⟩
  · simp_rw [mon_apply, ← Finset.prod_mul_distrib]
    have h := (Fintype.prod_sum (fun _ : Fin d => fun j => coords x j * a j)).symm
    rw [h]
    simp [show (∑ j, coords x j * a j) = 1 from ha]
  · rw [pair_eval,e,mon_apply, ← Finset.prod_mul_distrib]
    rfl

lemma frame₂ (Q : Bool → Mat K0) {x y}
    (h : IsRef x (Q false)) (h' : IsRef y (Q true)) :
    ∃ r : Word₂ → K0, (∑ v, mon₂ v x y * r v) = 1 ∧
      ∀ u v, subst Q (pair₂ u v) = mon₂ u x y * r v := by
  obtain ⟨a,ha,ea⟩ := frame Q _ h 4
  obtain ⟨b,hb,eb⟩ := frame Q _ h' 4
  refine ⟨fun v => a v.1 * b v.2, ?_, fun u v => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [mon₂]
    simp_rw [mul_mul_mul_comm (mon _ x) (mon _ y)]
    simp_rw [← Finset.mul_sum, hb,mul_one]
    exact ha
  · rw [pair₂,map_mul,ea,eb,mon₂,mul_mul_mul_comm]

variable {I : Type} [Fintype I] (p : I → I → Poly ι)

def poly (c : I → I → K0) : Poly ι :=
  ∑ v, ∑ u, c v u • p u v

omit [Quartic] in
lemma poly_degree {d} (h : ∀ u v, Degree (p u v) d) (c) : Degree (poly p c) d := by
  intro R _ _ Q s hs
  simp only [poly,map_sum,map_smul]
  exact Built.sum (fun _ _ => Built.sum (fun _ _ => (h _ _ _ hs).smul _))

omit [Quartic] in
lemma poly_read (Q : ι → Mat K0) {m r : I → K0}
    (h : ∀ u v, subst Q (p u v) = m u * r v) (c) :
    subst Q (poly p c) = ∑ v, (∑ u, c v u * m u) * r v := by
  simp [poly,h, Finset.sum_mul,mul_assoc]

def polMat (c : Vec → Vec → I → I → K0) : Mat (Poly ι) :=
  Matrix.of fun i j => poly p (c i j)

omit [Quartic] in
lemma polMat_degree {d} (h : ∀ u v, Degree (p u v) d) (c) (i j : Vec) :
    Degree (polMat p c i j) d := poly_degree p h (c i j)

lemma polMat_ref (Q : ι → Mat K0) (x : P)
    {m : I → K0} {c : Vec → Vec → I → I → K0}
    (frame : ∃ r : I → K0, (∑ v, m v * r v) = 1 ∧ ∀ u v, subst Q (p u v) = m u * r v)
    (g : I → Vec → K0) (hg : ∀ v, m v = ∑ i, coords x i * g v i)
    (hc : ∀ i j v, (∑ u, c i j v u * m u) = coords x i * g v j) :
    IsRef x (op (polMat p c) Q) := by
  obtain ⟨r,hm,h⟩ := frame
  refine ⟨fun j => ∑ v, g v j * r v, ?_, ?_⟩
  · simp only [dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← hg]
    exact hm
  · ext i j
    change subst Q (poly p _) = coords x i * _
    rw [poly_read p Q h,Finset.mul_sum]
    simp_rw [hc,mul_assoc]

variable [Division] [TorsionData] [Phases]
    [UnaryLaws] [QuarticLaws]

lemma plus [PhaseLaws] :
    ∃ a : Mat (Poly Bool), (∀ i j, Degree (a i j) 10) ∧
      ∀ (Q : Bool → Mat K0) {x y}, IsRef x (Q false) → IsRef y (Q true) → IsRef (x+y) (op a Q) := by
  choose g hg mg using fun v => plus_split (mon₂_mem v)
  choose c hc using fun i j v => normal₂ (mg v i j)
  refine ⟨polMat pair₂ c, polMat_degree pair₂ pair₂_degree c, fun Q x y h h' => ?_⟩
  refine polMat_ref pair₂ Q (x+y) (c := c) (m := fun v => mon₂ v x y) (frame₂ Q h h')
    (fun v i => g v i x y) (fun v => hg v x y) ?_
  intro i j v
  simpa using congrFun (congrFun (hc i j v) x) y

lemma times (n : ℤ) :
    ∃ a : Mat (Poly Unit), (∀ i j, Degree (a i j) (2*n.natAbs^2)) ∧
      ∀ (Q : Unit → Mat K0) {x}, IsRef x (Q ()) → IsRef (n • x) (op a Q) := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨q,h⟩ := exists_ref 0
    refine ⟨q.map MvPolynomial.C, ?_, ?_⟩
    · intro i j R _ _ Q s _
      simp [subst]
      exact Built.const ..
    intro Q x _
    rw [zero_smul, show op _ Q = q by ext; simp [op, subst]]
    exact h
  let d := 2*n.natAbs^2
  have hd : 0 < d := by unfold d; positivity
  have e : (n^2*(4+4)) = 4*d := by
    simp [d]
    ring
  choose g hg mg using fun v : Word d => times_split hn (f := mon v)
    (by rw [e]; exact mon_mem v)
  rw [e] at mg
  choose c hc using fun i j v => normal hd (mg v i j)
  refine ⟨polMat (pair ()) c, polMat_degree _ (pair_degree _) c, fun Q x h => ?_⟩
  rw [zsmul_eq_mul]
  refine polMat_ref _ _ _ (c := c) (m := fun v => mon v x) (frame Q _ h d)
    (fun v i => g v i x) (fun v => hg v x) ?_
  intro i j v
  simpa using congrFun (hc i j v) x

open scoped Classical

lemma test (n : ℕ) (y : DeckMod) :
    ∃ a : Poly Unit, Degree a (n^2) ∧
      ∀ (Q : Unit → Mat K0) {x}, 0 < n → n • red x = 0 → IsRef x (Q ()) →
        subst Q a = if red x = y then 1 else 0 := by
  by_cases hn : 0 < n
  swap
  · refine ⟨0, ?_, fun _ _ h => (hn h).elim⟩
    intro R _ _ Q s _
    rw [map_zero]
    exact Built.zero
  let d := n^2
  have hd : 0 < d := by unfold d; positivity
  let b (x) : K0 := if x = y then 1 else 0
  choose g mg hg using fun v : Word d => torsion_split hn b (f := mon v) (by
    simpa [d] using mon_mem v)
  choose c hc using fun v => normal hd (f := g v) (by simpa [d] using mg v)
  refine ⟨poly (pair ()) c, poly_degree _ (pair_degree _) c, fun Q x _ hx h => ?_⟩
  obtain ⟨r,e,hr⟩ := frame Q _ h d
  have he v : ∑ u, c v u * mon u x = b (red x) * mon v x := by
    simpa [hg v x hx] using congrFun (hc v) x
  rw [poly_read _ _ (m := fun v => mon v x) hr]
  simp_rw [he, mul_assoc, ← Finset.mul_sum, e, mul_one]
  rfl

lemma formulas [PhaseLaws] : Nonempty Formulas := by
  obtain ⟨a,ha,xa⟩ := plus
  choose z hz xz using times
  choose t ht xt using test
  exact ⟨{
    addP := a
    zP := z
    testP := t
    add h h' := xa _ h h'
    add_deg Q i j := ha i j Q (Bool.rec Set.subset_union_left Set.subset_union_right)
    z h n := xz n _ h
    z_deg Q n i j := (hz n i j (fun _ => Q) (fun _ => Set.Subset.rfl)).mono (Nat.le_succ _)
    test hn _ hx h y := xt _ y _ hn hx h
    test_deg Q n y := ht n y (fun _ => Q) (fun _ => Set.Subset.rfl)
  }⟩

end Construction

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
