module
public import OAI.NumberTheory.EllipticRank.Dense.Torsion
public import OAI.NumberTheory.EllipticRank.Down.Pencil
public import OAI.NumberTheory.EllipticRank.Dense.Path

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Dense.Polar
open NSA Growth Obj Runner
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

/-- One pencil step. -/
def Fork {m : ℕˢ} (hm : G.Mod m) (U : X.Sub) (f : X ⟶ₕ X)
    (child : HFin m → (X ⟶ₕ X)) : Prop :=
  ∃ a b z : X ⟶ₕ X, z.image U ≤ U ∧ f = a + z.comp b ∧
    ∀ i, child i = a + num (hval i) (mod_val i hm) • b ∧
      z.comp (child i) = (child i).comp z

/-- Leakage from a cut into the quotient. -/
def loss (U : X.Sub) (f : X ⟶ₕ X) := (f.image U).leak U

@[legal] lemma legal_loss : Legal (@loss G κ C) := by unfold loss; legal

/-- Some child retains almost all the leakage. -/
lemma pick [Flat X] {m : ℕˢ} {hm : G.Mod m} (mp : 0 < m)
    {U : X.Sub} {f : X ⟶ₕ X} {child : HFin m → (X ⟶ₕ X)}
    (h : Fork hm U f child) (lc : Legal child := by legal) :
    ∃ i, (G.res m - 1) * loss U f ≤ G.res m * loss U (child i) := by
  have := Scale.small_hFin hm
  have : Nonempty (HFin m) := by standardize with mp; exact ⟨⟨0,mp⟩⟩
  obtain ⟨a,b,z,hz,rfl,hc⟩ := h
  let t i := Hom.scalar X (num (hval i) (mod_val i hm))
  have stable : ∀ i W, (t i).image W ≤ W := fun _ _ =>
    Hom.image_le_iff.mpr fun _ => smul_mem _
  have inj : ∀ i j, i ≠ j → (t i - t j).Injective := by
    intro i j h
    unfold t; rw [← Hom.scalar_sub]
    apply Flat.inj; rw [sub_ne_zero]
    intro e
    have eq : hval i = hval j := hnatCast_inj.mp (congrArg Subtype.val e)
    apply h
    standardize with eq
    exact Fin.ext eq
  have q := Pencil.eval U U a b t stable inj child (fun i => (hc i).1) z 0 (by
    intro s _
    apply (Pencil.roughNoise U U child z z (fun i => (hc i).2) s).trans
    rw [Sub.leak_eq_zero.mpr hz, add_zero, mul_zero])
  rw [hcard_hFin, sub_zero] at q
  obtain ⟨i,hi⟩ := Legal.exists_max (f := fun i => loss U (child i)) (by legal)
  refine ⟨i, q.trans ?_⟩
  simpa only [Scale.sum_const,loss,hcard_hFin] using Scale.sum_mono (by legal) (by legal) hi

private lemma faster {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y m M j j' : R} (hj' : 0 ≤ j') (hj : j' + 1 ≤ j) (hM : j < M) (hm : M < m)
    (hx : 0 < (M-j)*x) (h : (m-1)*x ≤ m*y) :
    (M-j)*x < (M-j')*y := by
  have xp : 0 < x := pos_of_mul_pos_right hx (by linarith)
  have s : (M-j)*m < (M-j')*(m-1) := by
    linarith only [hm,hj',mul_le_mul_of_nonneg_right hj (show 0 ≤ m by linarith)]
  rw [← mul_lt_mul_iff_right₀ (show 0 < m by linarith)]
  linarith only [mul_lt_mul_of_pos_right s xp,
    mul_le_mul_of_nonneg_left h (show 0 ≤ M-j' by linarith)]

@[internal] def samples (k : ℕˢ) := 4 * k + 4

/-- Budget to walk the pencil tree of depth `k`. -/
structure Ready (G : Scale) (k : ℕˢ) : Prop where
  mod : G.Mod k
  cost : Testable (HFin k ⟶ᵢ HFin (samples k))

lemma Ready.samples_mod {k} (r : Ready G k) : G.Mod (samples k) := by
  unfold samples; push_cast; trop [r.mod]

/-- Pencil descent: stability propagates from leaves to root. No external induction: scaled
leakage merit forces this via `descend`. -/
lemma stable [Flat X] {k} (r : Ready G k) (U : X.Sub) {S : NSA.Obj.{0}}
    (ok : ℕˢ → S → Prop) (op : S → (X ⟶ₕ X))
    (next : Arr ℕˢ (Arr S (Arr (HFin (samples k)) S)))
    (base : ∀ x, ok 0 x → (op x).image U ≤ U)
    (step : ∀ j x, j < k → ok (j+1) x →
      (∀ i, ok j (next j x i)) ∧
      Fork r.samples_mod U (op x) (fun i => op (next j x i)))
    (x) (hx : ok k x) (lok : Legal ok := by legal) (lop : Legal op := by legal) :
    (op x).image U ≤ U := by
  have smp : 0 < samples k := by standardize; push_cast; omega
  have := Scale.small_hFin (G := G) (n := k+1) (by push_cast; trop [r.mod])
  have : Nonempty (HFin (samples k)) := by standardize with smp; exact ⟨⟨0,smp⟩⟩
  have := r.cost
  let pull : Arr (ℕˢ ×ᵢ S) (Arr (HFin (samples k)) (ℕˢ ×ᵢ S)) :=
    ★(fun y i => (y.1-1,next (y.1-1) y.2 i))
  let live (y : ℕˢ ×ᵢ S) := ifst y ≤ k ∧ ok (ifst y) (isnd y)
  let M := G.res k + 1
  have mg {j : ℕˢ} (h : j ≤ k) : G.Mod j := by
    have : (j : ℝˢ) ≤ k := hnatCast_le.mpr h
    trop [r.mod]
  let merit (y : ℕˢ ×ᵢ S) (_ : live y) :=
    (M - G.res (ifst y : ℕˢ))*loss U (op (isnd y))
  suffices h : merit (ipair k x) (by simpa [live]) ≤ 0 by
    apply Sub.leak_eq_zero.mp
    have : loss U (op x) ≤ 0 := by simpa [merit,M] using h
    exact le_antisymm this (Sub.leak_nonneg _ _)
  refine NSA.Dense.descend k pull ifst live merit ?_ (ipair k x) (by simpa [live]) (by simp)
    (by legal) (by unfold live; legal) ?_
  · intro y
    obtain ⟨j,z,rfl⟩ : ∃ j z, y = ipair j z := by standardize; exact ⟨_,_,rfl⟩
    intro hy pos
    obtain ⟨jk,oz⟩ : j ≤ k ∧ ok j z := by simpa [live] using hy
    simp only [merit,ifst_ipair,isnd_ipair] at pos
    rcases (show j = 0 ∨ ∃ l, j = l+1 from by
      standardize; exact Nat.eq_zero_or_pos j |>.imp_right fun h => ⟨j-1,by omega⟩) with
      rfl | ⟨l,rfl⟩
    · rw [loss, Sub.leak_eq_zero.mpr (base z oz), mul_zero] at pos
      exact False.elim (lt_irrefl _ pos)
    have lk := hnat_lt.mpr jk
    obtain ⟨kids,fp⟩ := step l z lk oz
    obtain ⟨i,hi⟩ := pick smp fp
    refine ⟨i, ?_⟩
    have : pull (ipair (l+1) z) i = ipair l (next l z i) := by standardize; simp
    rw [this]
    refine ⟨by simpa [live,lk.le] using kids i, by simp, ?_⟩
    simp only [merit,ifst_ipair,isnd_ipair]
    refine faster (by rtrop [mg lk.le]) (by push_cast; rtrop [mg lk.le]) ?_ ?_ pos hi
    · have : G.res (↑(l+1 : ℕˢ)) ≤ G.res k := by
        have : ((l+1 : ℕˢ) : ℝˢ) ≤ k := hnatCast_le.mpr jk
        rtrop [r.mod]
      exact this.trans_lt (lt_add_one _)
    · have : G.res (samples k) = 4*G.res k + 4 := by
        unfold samples; push_cast; rtrop [r.mod]
      have : 0 ≤ G.res k := by rtrop [r.mod]
      unfold M
      linarith
  · change Legal (fun y (h : live y) =>
      (M - G.res' (ifst y : ℕˢ) (mg h.1))*loss U (op (isnd y)))
    legal

end OAI.NumberTheory.RankCircuits.HX.Dense.Polar
