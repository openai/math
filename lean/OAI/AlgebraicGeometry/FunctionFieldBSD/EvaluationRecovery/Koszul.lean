module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Algebra

/-!
# Gluing positive scalar obstructions

Consider obstructions for O(d) vanishing upon thinning (positive
obstructions). Assume scalar sections don't change upon thinning,
in a range of twists. We prove an exactness statement on positive
obstructions for the Koszul maps of powers of the three coordinates.

For detection and gluing it suffices to use y,z. In our jets z=1,
and y is divisible through the meromorphic spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


namespace Panel

variable (P : Panel k d) (h : n' ≤ n)

/-- Positive scalar classes. -/
def Positives (T : ℕ) : Submodule k (Jet k (Mark d) n) :=
  (P.srel n' T).comap (Jet.cut h).toLinearMap

/-- Scalar sections are rigid under thinning, in degree T. -/
def FixedOnCut (T : ℕ) : Prop :=
  Function.Bijective (P.secThin h (P.more T (1 : (P.D n).TB Unit)))

variable {a : Jet k (Mark d) n} {T U : ℕ}

lemma positive_iff : a ∈ P.Positives h T ↔ Jet.cut h a ∈ P.srel n' T := .rfl

variable [ExpansionLaw]

lemma positive_mu (ha : a ∈ P.Positives h T) (U i) :
    Jet.mu U i * a ∈ P.Positives h (T+U) := by
  rw [positive_iff, map_mul, Jet.cut_mu]
  exact P.srel_mu ha U i

private lemma cut_exp (E : (P.D n).TB ι) (s) :
    P.secExp _ (P.secThin h E s) = cutVec h (P.secExp E s) :=
  funext fun i => P.expn_cut h (s.val i)

variable [PrincipalLaw]

private lemma lift_iff (E : (P.D n).TB ι) (he : E.Neutral)
    (fix : Function.Bijective (P.secThin h E))
    {y} (hy : y ∈ P.mer (P.thin h E) ⊓ vertical) :
    ∃! x, x ∈ P.mer E ⊓ vertical ∧ cutVec h x = y := by
  have hne := P.neutral_thin h he
  rw [← P.range_secExp he]
  rw [← P.range_secExp hne] at hy
  obtain ⟨s',rfl⟩ := hy
  obtain ⟨s,rfl⟩ := fix.surjective s'
  refine ⟨_,⟨⟨s,rfl⟩,(P.cut_exp h E s).symm⟩,?_⟩
  rintro _ ⟨⟨t,rfl⟩,eq⟩
  rw [← cut_exp] at eq
  rw [fix.injective (P.injective_secExp hne eq)]

namespace FixedOnCut

variable {P h}

lemma lift (f : P.FixedOnCut h T) {y} (hy : y ∈ P.smer n' T) (hv : y.Vert 0) :
    ∃! x, x ∈ P.smer n T ∧ x.Vert 0 ∧ Jet.cut h x = y := by
  obtain ⟨x,⟨⟨hx,v⟩,e⟩,uniq⟩ := P.lift_iff h _ ((Scheme.TB.neutral_one).twist _) f
    (y := fun _ => y) (by
      rw [rec_thin_more, thin, Scheme.TB.pull_one]; exact ⟨P.mem_merLine.mp hy, fun _ => hv⟩)
  refine ⟨x (), ⟨P.mem_merLine.mpr hx, v (), congrFun e ()⟩,
    fun z hz => congrFun (uniq (fun _ => z) ⟨⟨P.mem_merLine.mp hz.1, fun _ => hz.2.1⟩,
      funext fun _ => hz.2.2⟩) ()⟩

lemma zero (f : P.FixedOnCut h T)
    (ha : a ∈ P.smer n T) (v : a.Vert 0) (e : Jet.cut h a = 0) : a = 0 :=
  (f.lift (zero_mem _) Jet.Bound.zero).unique ⟨ha,v,e⟩ ⟨zero_mem _, Jet.Bound.zero, map_zero _⟩

/-- For a relation, prescribe the meromorphic piece after thinning. -/
lemma prescribe (f : P.FixedOnCut h T) (ha : a ∈ P.srel n T)
    {r} (m : r ∈ P.smer n' T) (v : (Jet.cut h a - r).Vert 0) :
    ∃ x ∈ P.smer n T, (a - x).Vert 0 ∧ Jet.cut h x = r := by
  obtain ⟨x,mx,vx⟩ := P.srel_iff.mp ha
  have vert : (Jet.cut h x - r).Vert 0 := by
    convert v.sub (vx.cut h) using 1
    rw [map_sub]
    abel
  obtain ⟨l,ml,vl,e⟩ := (f.lift (sub_mem (P.smer_cut h mx) m) vert).exists
  exact ⟨x - l, sub_mem mx ml, by rw [← sub_add]; exact vx.add vl, by simp [e]⟩

end FixedOnCut

omit [PrincipalLaw] in
lemma smer_mu_y (a : Jet k (Mark d) n) (T U) :
    Jet.mu U 1 * a ∈ P.smer n (T+U) ↔ a ∈ P.smer n T := by
  rw [smer, pow_add]
  exact P.axis_pow_mul_merLine_iff .Y _

/-- Joint detection of positive scalar obstructions by y,z. -/
lemma detect_two (f : P.FixedOnCut h (T+U)) (g : P.FixedOnCut h (T+U+U))
    (ha : a ∈ P.Positives h T)
    (hy : Jet.mu U 1 * a ∈ P.srel n (T+U))
    (hz : Jet.mu U 2 * a ∈ P.srel n (T+U)) :
    a ∈ P.srel n T := by
  obtain ⟨r,m,v⟩ := P.srel_iff.mp ((P.positive_iff h).mp ha)
  have prescribe (i) (rel : Jet.mu U i * a ∈ P.srel n (T+U)) :=
    f.prescribe rel (P.smer_mu m U i) (by
      rw [map_mul, Jet.cut_mu, ← mul_sub]; exact v.mul_left (Jet.vert_mu ..))
  obtain ⟨y,my,vy,ey⟩ := prescribe _ hy
  obtain ⟨z,mz,vz,ez⟩ := prescribe _ hz
  have e : Jet.mu U 1 * z = Jet.mu U 2 * y := by
    refine sub_eq_zero.mp (g.zero (sub_mem (P.smer_mu mz U 1) (P.smer_mu my U 2)) ?_ ?_)
    · convert (vy.mul_left (Jet.vert_mu U 2)).sub (vz.mul_left (Jet.vert_mu U 1)) using 1
      ring
    · rw [map_sub, map_mul, map_mul, Jet.cut_mu, Jet.cut_mu, ez, ey]
      ring
  rw [Jet.mu_two, one_mul] at e vz
  exact P.srel_iff.mpr ⟨z,(P.smer_mu_y z T U).mp (e.symm ▸ my), vz⟩

lemma glue_two {y z} (hy : y ∈ P.Positives h (T+U)) (hz : z ∈ P.Positives h (T+U))
    (f : P.FixedOnCut h (T+U+U))
    (e : Jet.mu U 1 * z - Jet.mu U 2 * y ∈ P.srel n (T+U+U)) :
    ∃ a ∈ P.Positives h T, y - Jet.mu U 1 * a ∈ P.srel n (T+U) ∧
      z - Jet.mu U 2 * a ∈ P.srel n (T+U) := by
  obtain ⟨r,mr,vr⟩ := P.srel_iff.mp ((P.positive_iff h).mp hy)
  obtain ⟨s,ms,vs⟩ := P.srel_iff.mp ((P.positive_iff h).mp hz)
  obtain ⟨x,mx,vx,ex⟩ :=
    f.prescribe e (sub_mem (P.smer_mu ms U 1) (P.smer_mu mr U 2)) (by
      rw [map_sub, map_mul, map_mul, Jet.cut_mu, Jet.cut_mu]
      convert (vs.mul_left (Jet.vert_mu U 1)).sub (vr.mul_left (Jet.vert_mu U 2)) using 1
      ring)
  obtain ⟨b,rfl⟩ : Jet.mu U 1 ∣ x :=
    ((Jet.axis_isUnit .Y).pow U).dvd
  rw [Jet.mu_two, one_mul] at ex vx
  refine ⟨z - b, ?_, ?_, ?_⟩
  · rw [map_mul, Jet.cut_mu] at ex
    rw [positive_iff, map_sub, srel_iff]
    refine ⟨s - Jet.cut h b, (P.smer_mu_y _ _ U).mp ?_, ?_⟩
    · rwa [mul_sub, ex, sub_sub_cancel]
    · rwa [sub_sub_sub_cancel_right]
  · apply Submodule.mem_sup_right
    change Jet.Vert _ _
    convert vx.neg using 1
    ring
  · rw [Jet.mu_two, one_mul, sub_sub_cancel]
    exact Submodule.mem_sup_left ((P.smer_mu_y ..).mp mx)

/-- A two-family version of gluing; only the first family needs to be
positive. -/
lemma glue_cross {F G : Fin 3 → Jet k (Mark d) n}
    (hf : ∀ i, F i ∈ P.Positives h U)
    (cross : ∀ i j, Jet.mu U j * F i - Jet.mu U i * G j ∈ P.srel n (U+U))
    (h2 : P.FixedOnCut h (U+U))
    (h3 : P.FixedOnCut h (U+U+U))
    (h4 : P.FixedOnCut h (U+U+U+U)) :
    ∃ a ∈ P.Positives h 0, ∀ i, F i - Jet.mu U i * a ∈ P.srel n U := by
  have kos (i j) : Jet.mu U j * F i - Jet.mu U i * F j ∈ P.srel n (U+U) := by
    have kill l : Jet.mu U l * (Jet.mu U j * F i - Jet.mu U i * F j) ∈ P.srel n (U+U+U) := by
      convert sub_mem (P.srel_mu (cross i l) U j) (P.srel_mu (cross j l) U i) using 1
      ring
    exact P.detect_two h h3 h4
      (sub_mem (P.positive_mu h (hf i) U j) (P.positive_mu h (hf j) U i)) (kill _) (kill _)
  have tw := P.glue_two h (T := 0) (U := U) (y := F 1) (z := F 2)
  rw [zero_add] at tw
  obtain ⟨a,ha,y,z⟩ := tw (hf _) (hf _) h2 (kos _ _)
  refine ⟨a,ha,fun i => ?_⟩
  have kill j (hj : F j - Jet.mu U j * a ∈ P.srel n U) :
      Jet.mu U j * (F i - Jet.mu U i * a) ∈ P.srel n (U+U) := by
    convert add_mem (kos i j) (P.srel_mu hj U i) using 1
    ring
  exact P.detect_two h h2 h3
    (sub_mem (hf i) (by simpa using P.positive_mu h ha U i)) (kill 1 y) (kill 2 z)

end Panel

namespace Board.ScalarGood

variable {B : Board k d q} {A T : ℕ} [Panel.ExpansionLaw] [Panel.PrincipalLaw]

lemma detect (sc : B.ScalarGood A T) (h : A ≤ n) (hn : n ≤ q*A)
    {a} (pos : a ∈ B.Positives h 0)
    (test : ∀ i, Jet.mu (3*T) i * a ∈ B.srel n (3*T)) :
    a ∈ B.srel n 0 := by
  have e := B.detect_two h (T := 0) (U := 3*T) (a := a)
  rw [zero_add] at e
  exact e (by rw [← one_mul (3*T)]; exact sc h hn 1 (by decide))
    (by rw [← two_mul]; exact sc h hn _ (by decide)) pos (test _) (test _)

lemma glue (sc : B.ScalarGood A T) (s : B.Symbols A)
    {F G : Fin 3 → Jet k (Mark d) (q*A)}
    (pos : ∀ i, F i ∈ B.Positives (B.base_le A) (3*T))
    (cross : ∀ i j,
      Jet.mu (3*T) j * F i - Jet.mu (3*T) i * G j ∈ B.srel (q*A) (3*T+3*T)) :
    ∃ c : s.Z → k, ∀ i, F i - Jet.mu (3*T) i * (∑ z, c z • s.ζ z) ∈ B.srel (q*A) (3*T) := by
  have fix (m) (hm : m ≤ 4) (d) (e : d = m * (3*T)) :
      B.FixedOnCut (B.base_le A) d :=
    e.symm ▸ sc (B.base_le A) le_rfl m hm
  obtain ⟨a,ha,g⟩ := B.glue_cross (B.base_le A) pos cross
    (fix 2 (by decide) _ (by omega)) (fix 3 (by decide) _ (by omega))
    (fix 4 (by decide) _ (by omega))
  rw [B.positive_iff, B.srel_zero] at ha
  obtain ⟨c,hc⟩ := s.span a ha
  rw [← B.srel_zero] at hc
  refine ⟨c,fun i => ?_⟩
  have e := B.srel_mu hc (3*T) i
  rw [zero_add, mul_sub] at e
  rw [← sub_add_sub_cancel _ (Jet.mu (3*T) i * a) _]
  exact add_mem (g i) e

end Board.ScalarGood
end OAI.AlgebraicGeometry.FunctionFieldBSD
