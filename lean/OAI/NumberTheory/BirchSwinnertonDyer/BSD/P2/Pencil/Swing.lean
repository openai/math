module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Interpolation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Conjugate

/-!
# Galois action on point coordinates

For a pencil with the division property, we identify points with
normalized characters on sections. Hence conjugating by Galois fixing
the table permutes points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil} {F : Level}

private lemma IsFull.represent (h : P.IsFull)
    (e : P.USec →ₐ[Qbar] Qbar)
    (he : e P.uY = 1 ∨ (e P.uX = 1 ∧ e P.uY = 0)) :
    ∃ x, ∀ n s, P.At n s → P.uVal x s = 0 → e s = 0 := by
  have detect : ∃ a, P.At 1 a ∧ e a ≠ 0 := by
    rcases he with f|⟨f,_⟩
    · exact ⟨_,P.pure_uY, by rw [f]; exact one_ne_zero⟩
    · exact ⟨_,P.pure_uX, by rw [f]; exact one_ne_zero⟩
  have lin : ∃ b, P.At 1 b ∧ b ≠ 0 ∧ e b = 0 := by
    rcases he with f|⟨_,f⟩
    · exact ⟨_, P.pure_linearForm (e P.uX), P.linearForm_ne_zero _, by simp [linearForm,f]⟩
    · exact ⟨_, P.pure_uY, P.uY_ne_zero,f⟩
  have ne {t} (ht : e t ≠ 0) : t ≠ 0 := by rintro rfl; simp at ht
  by_contra! bad
  have many (D : P.Point →₀ ℕ) : ∃ n s, P.At (n+1) s ∧ e s ≠ 0 ∧ D ≤ s.zeros := by
    induction D using Reduce.divisor_induction with
    | zero =>
        obtain ⟨a,ha,ea⟩ := detect
        exact ⟨0,a,ha,ea,fun _ ↦ Nat.zero_le _⟩
    | step x D ih =>
        obtain ⟨n,s,hs,es,le⟩ := ih
        obtain ⟨m,t,ht,hx,et⟩ := bad x
        refine ⟨m+n,t*s,ht.mul hs,by rw [map_mul]; exact mul_ne_zero et es,?_⟩
        rw [ht.zeros_mul (ne et) hs (ne es)]
        refine add_le_add ?_ le
        rwa [Reduce.pt_le_iff,ht.mem_zeros (ne et),P.order_ne_zero_iff]
  obtain ⟨b,hb,b0,eb⟩ := lin
  obtain ⟨n,s,hs,es,le⟩ := many b.zeros
  have ord x : (P.uExpansion x b).order ≤ (P.uExpansion x s).order := by
    rw [← P.order_unit, ← P.order_unit, ← hb.zeros_eq b0, ← hs.zeros_eq (ne es)]
    exact_mod_cast le x
  obtain ⟨u,_,rfl⟩ := h n 1 b s hb hs b0 ord
  simp [eb] at es

lemma IsFull.character (h : P.IsFull)
    (e : P.USec →ₐ[Qbar] Qbar)
    (he : e P.uY = 1 ∨ (e P.uX = 1 ∧ e P.uY = 0)) :
    ∃ x, P.uVal x = e := by
  obtain ⟨x,hx⟩ := h.represent e he
  have chart : ∃ c, P.At 1 c ∧ P.uVal x c = 1 ∧ e c = 1 := by
    rcases P.y0_cases x with f|⟨g,f⟩
    · rcases he with ey|⟨ex,ey⟩
      · exact ⟨_, P.pure_uY,by simpa,ey⟩
      have := hx 1 _ (P.pure_linearForm (P.x0 x)) (by simp [linearForm,f])
      simp [linearForm,ex,ey] at this
    · have ey := hx 1 _ P.pure_uY (by simpa)
      rcases he with ey'|⟨ex,_⟩
      · simp [ey] at ey'
      exact ⟨_,P.pure_uX,by simpa,ex⟩
  obtain ⟨c,hc,xc,ec⟩ := chart
  have eq {n s} (hs : P.At n s) : P.uVal x s = e s := by
    have ht := hs.sub ((hc.power_one n).smul (P.uVal x s))
    have a := hx n _ ht (by simp [xc])
    symm; simpa [ec,sub_eq_zero] using a
  refine ⟨x,AlgHom.ext fun s ↦ ?_⟩
  rw [← s.sum_uMon,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ eq ((P.pure_uMon _).smul _)


variable {g : GQ} {x y : P.Point}

def Moves (P : Pencil) (g : GQ) (x y : P.Point) :=
  ∀ m, P.uVal y (P.uMon m) = g (P.uVal x (P.uMon m))

def swing (P : Pencil) (g : GQ) (x : P.Point) :=
  Classical.epsilon (P.Moves g x)

private lemma fixed (hg : F.res g = 1) {a : Qbar} (ha : a ∈ F.toIntermediateField) :
    g a = a := by
  have e := F.coe_res g ⟨a,ha⟩
  rw [hg] at e
  exact e.symm

private lemma turn_eval (hf : P.AtLevel F) (hg : F.res g = 1) (x : P.Point) :
    P.IsEval (fun m ↦ g (P.uVal x (P.uMon m))) where
  one := by
    change g (P.uVal x 1) = _
    simp
  mul m n := by
    have h := (P.uMon m * P.uMon n).sum_uMon
    rw [Sec.uni_uMon_mul_uMon] at h
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← map_mul, ← map_mul, ← h,
      map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul, map_mul, fixed hg (hf.times ..)]


lemma IsFull.moves (h : P.IsFull) (hf : P.AtLevel F) (hg : F.res g = 1) (x : P.Point) :
    P.Moves g x (P.swing g x) := by
  let e := P.uEval _ (turn_eval hf hg x)
  have ex : e P.uX = g (P.x0 x) := by rw [← P.uVal_uX]; exact P.uEval_uMon ..
  have ey : e P.uY = g (P.y0 x) := by rw [← P.uVal_uY]; exact P.uEval_uMon ..
  have he : e P.uY = 1 ∨ (e P.uX = 1 ∧ e P.uY = 0) := by
    rw [ex,ey]
    rcases P.y0_cases x with f|⟨d,f⟩
    · simp [f]
    · simp [f,d]
  obtain ⟨y,hy⟩ := h.character e he
  apply Classical.epsilon_spec (p := P.Moves g x)
  exact ⟨y,fun m ↦ by rw [hy]; exact P.uEval_uMon ..⟩

namespace Moves

lemma refl (x : P.Point) : P.Moves 1 x x := fun _ ↦ rfl

lemma symm (m : P.Moves g x y) : P.Moves g⁻¹ y x := by
  intro j
  rw [m]
  exact (g.symm_apply_apply _).symm

lemma trans (m : P.Moves g x y) {b : GQ} {z} (n : P.Moves b y z) :
    P.Moves (b*g) x z := by
  intro j
  rw [n,m]
  rfl

lemma unique (m : P.Moves g x y) (h : P.IsFull) {z} (n : P.Moves g x z) :
    y = z :=
  h.ext y z 1 fun i ↦ by rw [m,n,one_mul]


variable (m : P.Moves g x y)
include m

lemma x0 : P.x0 y = g (P.x0 x) := by simp only [← P.uVal_uX]; exact m _
lemma y0 : P.y0 y = g (P.y0 x) := by simp only [← P.uVal_uY]; exact m _
lemma g0 (i) : P.g0 y i = g (P.g0 x i) := by simp only [← P.uVal_uGen]; exact m _

lemma ht : P.ht y = P.ht x := by
  rw [Pencil.ht,m.x0,hgt_conjugate]
  rfl

lemma embedding (i) : P.embeddingVec y i = g (P.embeddingVec x i) := by
  rw [embeddingVec_eq,embeddingVec_eq,m.x0,m.y0,m.g0]
  simp



lemma val (hg : F.res g = 1) {s : P.USec} (hs : s.AtLevel F) :
    P.uVal y s = g (P.uVal x s) := by
  rw [← s.sum_uMon,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_mul,m]
  have hc : s.uni i ∈ F.toIntermediateField := by rw [Sec.uni_apply]; exact hs _
  rw [fixed hg hc]

end Moves

namespace IsFull

variable (h : P.IsFull) (hf : P.AtLevel F) (hg : F.res g = 1)
include h

lemma swing_one (x) : P.swing 1 x = x :=
  (Classical.epsilon_spec (p := P.Moves 1 x) ⟨x,Moves.refl x⟩).unique h (Moves.refl x)

include hf hg

lemma swing_inj : Function.Injective (P.swing g) := by
  intro a b e
  have m := (h.moves hf hg a).symm
  rw [e] at m
  exact m.unique h (h.moves hf hg b).symm

lemma swing_mul {b : GQ} (hb : F.res b = 1) (x) :
    P.swing (g*b) x = P.swing g (P.swing b x) :=
  (h.moves hf (by rw [map_mul,hg,hb,mul_one]) x).unique h
    ((h.moves hf hb x).trans (h.moves hf hg _))


end IsFull

lemma Moves.based (m : P.Moves g x y) (hx : P.Based x F) :
    P.Based y F := by
  have H {a : Qbar} (ha : a ∈ F.toIntermediateField) : g a ∈ F.toIntermediateField :=
    F.coe_res g ⟨a,ha⟩ ▸ (F.res g ⟨a,ha⟩).property
  exact ⟨m.x0.symm ▸ H hx.x0,m.y0.symm ▸ H hx.y0,fun i ↦ (m.g0 i).symm ▸ H (hx.g0 i)⟩

lemma Moves.res {b : GQ} {z} (m : P.Moves g x y) (n : P.Moves b x z)
    (h : P.IsFull) (hx : P.Based x F) (he : F.res g = F.res b) : y = z := by
  have E {a : Qbar} (ha : a ∈ F.toIntermediateField) : g a = b a :=
    (F.coe_res g ⟨a,ha⟩).symm.trans (by rw [he,F.coe_res])
  apply h.point_ext
  · rw [m.x0,n.x0,E hx.x0]
  · rw [m.y0,n.y0,E hx.y0]
  · intro i
    rw [m.g0,n.g0,E (hx.g0 _)]

lemma Moves.id (m : P.Moves g x y)
    (h : P.IsFull) (hx : P.Based x F) (hg : F.res g = 1) : y = x :=
  m.res (Moves.refl x) h hx (by rw [hg,map_one])

variable {x' y' : P.Point} {v : AbsPlace}

open Real

lemma Moves.coord (m : P.Moves g x y) (v : AbsPlace) (i) :
    P.coord (g • v) y i = g (P.coord v x i) := by
  have n : P.normalizer (g • v) y = g (P.normalizer v x) := by
    rw [normalizer,m.x0,AbsPlace.abs_smul_apply,normalizer]; split <;> simp
  rw [Pencil.coord,Pencil.coord,nVal_eq,nVal_eq,n,m,map_mul,map_inv₀,map_pow]


lemma Based.coord (hx : P.Based x F) (v : AbsPlace) (i) :
    P.coord v x i ∈ F.toIntermediateField := by
  rw [Pencil.coord,nVal_eq]
  refine mul_mem (F.toIntermediateField.inv_mem (pow_mem ?_ _)) ?_
  · rw [normalizer]; split; exact hx.x0; exact one_mem _
  rw [uVal_uMon]
  exact mul_mem (mul_mem (hx.g0 _) (pow_mem hx.x0 _)) (pow_mem hx.y0 _)

lemma neg_log_chord (x y) : -log (P.chord v x y) = P.contact v x y := by
  by_cases h : x=y
  · subst y; simp
  rw [chord,_root_.ite_eq_right h,log_exp,neg_neg]

lemma Moves.contact (m : P.Moves g x x') (n : P.Moves g y y')
    (h : P.IsFull) (hv : ¬ v.IsArch) :
    P.contact (g • v) x' y' = P.contact v x y := by
  rw [← neg_log_chord, ← neg_log_chord]
  have he (i j) :
      (g • v).abs (P.wedge (g • v) x' y' i j) = v.abs (P.wedge v x y i j) := by
    rw [wedge,m.coord,m.coord,n.coord,n.coord, ← map_mul, ← map_mul, ← map_sub,
      AbsPlace.abs_smul_apply]
    rfl
  obtain ⟨lo,i,j,a⟩ := h.chord_formula hv x y
  obtain ⟨hi,k,l,b⟩ := h.chord_formula (v:=g • v) (by simpa) x' y'
  have eq : P.chord (g • v) x' y' = P.chord v x y := by
    apply le_antisymm
    · rw [← b,he]; exact lo ..
    · rw [← a, ← he]; exact hi ..
  rw [eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
