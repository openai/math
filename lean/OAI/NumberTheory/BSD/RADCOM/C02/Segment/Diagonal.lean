module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Literal

/-!
# Diagonal literal ray

A shear that adds one row to another allows boosting the primary
block by a positive scalar shift of its meet with the auxiliary. We
prove lattice identities directly and give an explicit ray.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA
open scoped Classical

variable {H : Hall} {i k : Slots} {a b : k}

private def shear (h : a ≠ b) : k.GLQ where
  toFun x c := if c = a then x c + x b else x c
  invFun x c := if c = a then x c - x b else x c
  left_inv x := by
    funext c
    by_cases hc : c = a <;> simp [hc, Ne.symm h]
  right_inv x := by
    funext c
    by_cases hc : c = a <;> simp [hc, Ne.symm h]
  map_add' x y := by
    funext c
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' s x := by
    funext c
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp [mul_add]

section

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

private def twist (h : a ≠ b) (A : k → Submodule ℚ (i → U)) :
    Submodule ℚ (k.prod i → U) :=
  (striped U A).comap (expand U (extendGL k i (shear h)).symm.toLinearMap)

private abbrev row (u : k.prod i → U) (a : k) : i → U :=
  fun p => u (a, p)

private lemma mem_twist (h : a ≠ b) (A : k → Submodule ℚ (i → U)) (u) :
    u ∈ twist h A ↔
      row u a - row u b ∈ A a ∧ ∀ c, c ≠ a → row u c ∈ A c := by
  have eq (c : k) :
      row (expand U (extendGL k i (shear h)).symm.toLinearMap u) c =
        if c = a then row u c - row u b else row u c := by
    funext p
    refine dual_ext fun φ => ?_
    rw [row, eval_expand]
    change (if c = a then φ _ - φ _ else φ _) = _
    split
    · rw [Pi.sub_apply, map_sub]
    · rfl
  change (∀ c, row (expand _ _ u) c ∈ A c) ↔ _
  simp_rw [eq]
  refine ⟨fun hu => ⟨by simpa using hu a, fun c hc => by simpa [hc] using hu c⟩, ?_⟩
  intro hu c
  split
  · subst c; exact hu.1
  · exact hu.2 _ ‹_›

private lemma twist_meet (h : a ≠ b) (A : k → Submodule ℚ (i → U))
    (E : Submodule ℚ (i → U)) :
    twist h (fun c => if c = b then E else A c) ⊓ striped U A =
      twist h (fun c => if c = b then E ⊓ (A a ⊓ A b) else A c) := by
  apply Submodule.ext
  intro u
  rw [Submodule.mem_inf, mem_twist, mem_twist]
  simp only [ite_eq_right h]
  constructor
  · rintro ⟨⟨ha, hc⟩, hA⟩
    have hb := hc b h.symm
    rw [ite_eq_left rfl] at hb
    refine ⟨ha, fun c hca => ?_⟩
    by_cases hcb : c = b
    · subst c
      rw [ite_eq_left rfl]
      exact ⟨hb, by simpa using (A a).sub_mem (show row u a ∈ A a from hA a) ha, hA b⟩
    · rw [ite_eq_right hcb]
      exact hA c
  · rintro ⟨ha, hc⟩
    have hb := hc b h.symm
    rw [ite_eq_left rfl] at hb
    refine ⟨⟨ha, fun c hca => ?_⟩, fun c => ?_⟩
    · by_cases hcb : c = b
      · subst c; rw [ite_eq_left rfl]; exact hb.1
      · simpa [hcb] using hc c hca
    · by_cases hca : c = a
      · subst c
        simpa using (A a).add_mem ha hb.2.1
      by_cases hcb : c = b
      · subst c; exact hb.2.2
      simpa [hcb] using hc c hca

private lemma twist_join (h : a ≠ b) (A : k → Submodule ℚ (i → U)) :
    twist h A ⊔ striped U A =
      striped U (fun c => if c = a then A a ⊔ A b else A c) := by
  apply le_antisymm
  · apply sup_le
    · intro u hu c
      obtain ⟨ha, hc⟩ := (mem_twist ..).mp hu
      dsimp only
      by_cases hca : c = a
      · subst c
        rw [ite_eq_left rfl]
        exact Submodule.mem_sup.mpr ⟨_, ha, _, hc _ h.symm, sub_add_cancel ..⟩
      · rw [ite_eq_right hca]
        exact hc _ hca
    · intro u hu c
      dsimp only
      by_cases hca : c = a
      · subst c; rw [ite_eq_left rfl]
        exact Submodule.mem_sup_left (hu a)
      · rw [ite_eq_right hca]; exact hu c
  · intro u hu
    have ha := hu a
    dsimp only at ha
    rw [ite_eq_left rfl] at ha
    obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.mp ha
    let y : k.prod i → U := fun p =>
      if p.1 = a ∨ p.1 = b then w p.2 else 0
    have ya : row y a = w := by funext; simp [row, y]
    have yb : row y b = w := by funext; simp [row, y]
    have yc (c) (hc : c ≠ a) : row y c ∈ A c := by
      by_cases hcb : c = b
      · subst c; rwa [yb]
      rw [show row y c = 0 by funext; simp [row, y, hc, hcb]]
      exact (A c).zero_mem
    refine Submodule.mem_sup.mpr ⟨y, (mem_twist ..).mpr ⟨?_, yc⟩, u-y, ?_, add_sub_cancel ..⟩
    · rw [ya, yb, sub_self]
      exact (A a).zero_mem
    · intro c
      change row u c - row y c ∈ A c
      by_cases hc : c = a
      · subst c
        change _ = row u a at e
        rwa [ya, ← e, add_sub_cancel_right]
      exact (A c).sub_mem (by simpa [hc] using hu c) (yc c hc)

end

private abbrev replace (b : k) (x : k → H.Pt i) (e : H.Pt i) :=
  fun c => if c = b then e else x c

private def twisted (h : a ≠ b) (x : k → H.Pt i) :=
  H.act k (shear h) (H.pack k i x)

private lemma Face.replace (b : k) {x : k → H.Pt i} {e : H.Pt i} {B : k → H.Shapes i}
    {D : H.Shapes i} (hx : ∀ c, H.Face (x c) (B c)) (he : H.Face e D) (c) :
    H.Face (replace b x e c) (fun n => if c = b then D n else B c n) := by
  by_cases h : c = b
  · simpa [Hall.replace, h] using he
  simpa [Hall.replace, h] using hx c

private lemma Face.twisted (h : a ≠ b) {x : k → H.Pt i} {B : k → H.Shapes i}
    (hx : ∀ c, H.Face (x c) (B c)) :
    H.Face (twisted h x) (fun n => twist h (fun c => B c n)) :=
  (Face.pack _ _ hx).mix _

private lemma twisted_join (h : a ≠ b) (x : k → H.Pt i) :
    twisted h x ⊔ H.pack k i x = H.pack k i (replace a x (x a ⊔ x b)) :=
  let hx c := H.faces (x c)
  ((Face.twisted h hx).sup (Face.pack _ _ hx)).eq
    (Face.pack _ _ (Face.replace a hx ((hx a).sup (hx b)))) (fun _ => twist_join ..)

private def stripe (_h : a ≠ b) (x : k → H.Pt i) (t : ℝ) :=
  replace b x (shift (x a ⊓ x b) t)

private def rail (h : a ≠ b) (x : k → H.Pt i) (t : ℝ) :=
  twisted h (stripe h x t)

private lemma rail_meet (h : a ≠ b) (x : k → H.Pt i) {t} (ht : 0 ≤ t) :
    rail h x t ⊓ H.pack k i x = rail h x 0 := by
  let e := shift (x a ⊓ x b) t
  have meet :
      twisted h (replace b x e) ⊓ H.pack k i x =
      twisted h (replace b x (e ⊓ (x a ⊓ x b))) :=
    let hx c := H.faces (x c)
    ((Face.twisted h (Face.replace b hx (H.faces e))).inf (Face.pack _ _ hx)).eq
      (Face.twisted h (Face.replace b hx ((H.faces e).inf ((hx a).inf (hx b)))))
      (fun _ => twist_meet ..)
  exact meet.trans (by rw [inf_eq_right.mpr (le_shift _ ht)]; simp [rail, stripe])

private lemma rail_mono (h : a ≠ b) (x : k → H.Pt i) : Monotone (rail h x) := by
  intro s t hst
  refine (H.actRow _ _).mono (H.pack_le _ _ (fun c => ?_))
  dsimp [stripe, replace]
  split
  · exact monotone_shift _ hst
  · exact le_rfl

private lemma rail_upper (h : a ≠ b) (x : k → H.Pt i) {t} (ht : 0 ≤ t) :
    rail h x t ≤ shift (rail h x 0) t := by
  unfold rail twisted
  rw [← (H.actRow _ _).shift_eq]
  unfold pack
  rw [← H.stack_shift]
  refine (H.actRow _ _).mono (H.pack_le _ _ (fun c => ?_))
  dsimp [stripe, replace]
  split
  · rw [shift_zero]
  · exact le_shift _ ht

private lemma rail_literal (h : a ≠ b) (x : k → H.Pt i) (s : ℝ) :
    H.Literal _ (fun t => rail h x (t*s)) := by
  have hh (t : ℝ) :
      stripe h x (t*s) = fun c => shift (stripe h x 0 c) (t * (if c = b then s else 0)) := by
    funext c
    dsimp [stripe, replace]
    split <;> simp
  simp_rw [rail, twisted, hh]
  exact (literal_stack k i (stripe h x 0) (fun c => if c = b then s else 0)).mix _

/-- Diagonal ray from stack x, trading blocks b → a with speed s. -/
@[no_expose]
def diagonal (h : a ≠ b) (x : k → H.Pt i) (s t : ℝ) :=
  rail h x (t*s) ⊔ H.pack k i x

private lemma diagonal_dist (h : a ≠ b) (x : k → H.Pt i)
    {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (diagonal h x s t) (diagonal h x s u) =
      dist (rail h x (t*s)) (rail h x (u*s)) := by
  let r := t*s+u*s
  have hr : 0 ≤ r := by unfold r; positivity
  have cut {v} (hv : 0 ≤ v) (hvr : v*s ≤ r) :
      diagonal h x s v ⊓ rail h x r = rail h x (v*s) := by
    rw [diagonal, sup_inf_assoc_of_le _ (rail_mono h x hvr), inf_comm, rail_meet h x hr]
    exact sup_eq_left.mpr (rail_mono h x (mul_nonneg hv hs))
  apply le_antisymm
  · exact (dist_sup_le ..).trans (by simp)
  · rw [← cut ht (le_add_of_nonneg_right (mul_nonneg hu hs)),
      ← cut hu (le_add_of_nonneg_left (mul_nonneg ht hs))]
    exact (dist_inf_le ..).trans (by simp)

lemma diagonal_literal (h : a ≠ b) (x : k → H.Pt i) {s} (hs : 0 ≤ s) :
    H.Literal _ (diagonal h x s) := by
  have g := rail_literal h x s
  refine g.of_bounded ?_ (dist (rail h x 0) (H.pack k i x)) (fun t ht => ?_)
  · intro t u ht hu
    rw [diagonal_dist h x hs ht hu, diagonal_dist h x hs le_rfl zero_le_one]
    exact g.1 ht hu
  · rw [dist_comm, diagonal, ← dist_inf_eq_sup', rail_meet _ _ (mul_nonneg ht hs)]

lemma diagonal_bounds (h : a ≠ b) (x : k → H.Pt i)
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    H.pack k i x ≤ diagonal h x s t ∧
      diagonal h x s t ≤ shift (H.pack k i x) (t*s) :=
  ⟨le_sup_right, sup_le
    ((rail_upper h x (mul_nonneg ht hs)).trans
      (shift_mono _ (inf_eq_left.mp (rail_meet h x le_rfl))))
    (le_shift _ (mul_nonneg ht hs))⟩

lemma diagonal_join (h : a ≠ b) (x : k → H.Pt i) (s t : ℝ) (y : k → H.Pt i)
    (hxy : ∀ c, x c ≤ y c)
    (hle : shift (x a ⊓ x b) (t*s) ≤ y b) :
    diagonal h x s t ⊔ H.pack k i y =
      H.pack k i (fun c => if c = a then y a ⊔ shift (x a ⊓ x b) (t*s) else y c) := by
  let z := stripe h x (t*s)
  have le (c) : z c ≤ y c := by
    by_cases e : c = b
    · simpa [z, stripe, replace, e] using hle
    · simpa [z, stripe, replace, e] using hxy c
  rw [diagonal, sup_assoc, sup_eq_right.mpr (H.pack_le _ _ hxy)]
  change twisted h z ⊔ _ = _
  nth_rw 1 [← sup_eq_right.mpr (H.pack_le _ _ le)]
  rw [← sup_assoc, twisted_join, ← pack_sup]
  congr 1
  funext c
  by_cases e : c = a
  · subst c
    rw [replace, ite_eq_left rfl, ite_eq_left rfl, sup_comm (z a), sup_assoc, sup_eq_right.mpr (le _), sup_comm]
    simp [z, stripe, replace]
  · rw [replace, ite_eq_right e, ite_eq_right e, sup_eq_right.mpr (le _)]

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
