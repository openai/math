module
public import OAI.NumberTheory.HeckeWeil.EN.MapRules

/-!
# Inflation through an epi and extension through a mono

E.g. pull along epi is "inflation" above the floor. Get this
directly from the twist analysis, no upper caps. E.g. it preserves
length relative to the floor (`len_inflate`) and projecting is left
inverse (`project_pull`, by inclusion, gap contraction and strict
length).
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {p i : Value A B}

lemma tp_onto (hp : Onto p) (x : Em G A) (y : Em G B) :
    (twist p x y).port = y ⊓ project p x := by
  refine eq_of_forall_le_iff (fun z => ?_)
  rw [le_tp hp.quasi, le_inf_iff, project_iff hp]

lemma tk_monoMap (hi : MonoMap i) (x : Em G A) (y : Em G B) :
    (twist i x y).ker = x ⊔ restrict i y := by
  refine eq_of_forall_ge_iff (fun z => ?_)
  rw [tk_le hi.quasi, sup_le_iff, restrict_iff hi]

lemma charge_project (hp : Onto p) {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    gap (pull a p y) x = gap y (project p x) := by
  rw [pull_charge hp.quasi hx, tp_onto hp, gap_eq]

lemma charge_restrict (hi : MonoMap i) (x : Em G A) {b} {y : Em G B} (hy : y ≤ anchor b) :
    gap y (push b i x) = gap (restrict i y) x := by
  rw [push_charge hi.quasi x hy, tk_monoMap hi, gap_eq_sup, sup_comm]

lemma low_project (hp : Onto p) {a} {x : Em G A} (hx : anchor a ≤ x) :
    anchor a ≤ project p x := (project_anchor hp a).ge.trans (project_mono hp hx)

lemma low_restrict (hi : MonoMap i) {a} {y : Em G B} (hy : anchor a ≤ y) :
    anchor a ≤ restrict i y := (restrict_anchor hi a).ge.trans (restrict_mono hi hy)

lemma pull_inf_project (hp : Onto p) {a} {x : Em G A} (hx : anchor a ≤ x)
    (y : Em G B) :
    pull a p (y ⊓ project p x) = pull a p y ⊓ x := by
  rw [← tp_onto hp, pull_tp hp.quasi hx]

lemma push_sup_restrict (hi : MonoMap i) (x : Em G A) {b} {y : Em G B}
    (hy : y ≤ anchor b) :
    push b i (x ⊔ restrict i y) = push b i x ⊔ y := by
  rw [← tk_monoMap hi, push_tk hi.quasi x hy]

lemma project_pull (hp : Onto p) (a) (y : Em G B) :
    project p (pull a p y) = y ⊔ anchor a := by
  have e := low_project hp (pull_lower hp.quasi a y)
  have k := gap_project hp (pull a p y) (anchor a)
  rw [charge_project hp le_rfl, project_anchor hp, gap_of_ge e, gap_eq_sup] at k
  symm
  apply eq_of_len (sup_le ((project_iff hp ..).mpr (pull_emit hp.quasi ..)) e)
  linarith

lemma restrict_push (hi : MonoMap i) (b) (x : Em G A) :
    restrict i (push b i x) = x ⊓ anchor b := by
  have e := (restrict_mono hi (push_upper hi.quasi b x)).trans (restrict_anchor hi b).le
  have k := gap_restrict hi (anchor b) (push b i x)
  rw [charge_restrict hi x le_rfl, restrict_anchor hi, gap_of_ge e, gap_eq, inf_comm] at k
  apply eq_of_len (le_inf ((restrict_iff hi ..).mpr (emit_push hi.quasi ..)) e)
  linarith

lemma len_inflate (hp : Onto p) {a} {y : Em G B} (hy : anchor a ≤ y) :
    len (pull a p y) - len (anchor a : Em G A) = len y - len (anchor a : Em G B) := by
  rw [← gap_of_ge (pull_lower hp.quasi ..), charge_project hp le_rfl, project_anchor hp,
    gap_of_ge hy]

lemma len_inflate_zero (hp : Onto p) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 p y) = len y := by
  simpa using len_inflate hp (a := 0) (y := y) (by simpa using hy)

lemma inflate_le (hp : Onto p) {a} {y z : Em G B} (hz : anchor a ≤ z) :
    pull a p y ≤ pull a p z ↔ y ≤ z := by
  rw [pull_le_iff hp.quasi (pull_lower hp.quasi ..), ← project_iff hp,
    project_pull hp, sup_eq_left.mpr hz]

lemma inflate_inj (hp : Onto p) {a} {y z : Em G B} (hy : anchor a ≤ y)
    (hz : anchor a ≤ z) :
    pull a p y = pull a p z ↔ y = z := by
  simp [le_antisymm_iff, inflate_le hp hy, inflate_le hp hz]

lemma gap_inflate (hp : Onto p) {a} {y z : Em G B} (hy : anchor a ≤ y)
    (hz : anchor a ≤ z) :
    gap (pull a p y) (pull a p z) = gap y z := by
  refine le_antisymm (gap_pull hp.quasi ..) ?_
  simpa only [project_pull hp, sup_eq_left.mpr hy, sup_eq_left.mpr hz] using
    gap_project hp (pull a p y) (pull a p z)

lemma dist_inflate (hp : Onto p) {a} {y z : Em G B} (hy : anchor a ≤ y)
    (hz : anchor a ≤ z) :
    dist (pull a p y) (pull a p z) = dist y z := by
  refine le_antisymm (dist_pull hp.quasi ..) ?_
  simpa only [project_pull hp, sup_eq_left.mpr hy, sup_eq_left.mpr hz] using
    dist_project hp (pull a p y) (pull a p z)

lemma inflate_inf (hp : Onto p) {a} (y : Em G B) {z : Em G B} (hz : anchor a ≤ z) :
    pull a p (y ⊓ z) = pull a p y ⊓ pull a p z := by
  rw [← pull_inf_project hp (pull_lower hp.quasi ..), project_pull hp, sup_eq_left.mpr hz]

lemma inflate_inf_anchor (hp : Onto p) {a b} (h : a ≤ b) (y : Em G B) :
    pull a p (y ⊓ anchor b) = pull a p y ⊓ anchor b := by
  rw [← pull_inf_project hp (anchor_mono h), project_anchor hp]

lemma inflate_clip (hp : Onto p) {a c d} (h : a ≤ c) (h' : c ≤ d) (y : Em G B) :
    pull c p (clip y c d) = clip (pull a p y) c d := by
  rw [clip, clip, pull_sup hp.quasi, pull_anchor hp.quasi, sup_eq_left.mpr (pull_lower hp.quasi ..),
    ← pull_raise hp.quasi h, inflate_inf_anchor hp (h.trans h')]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
