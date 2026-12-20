module
public import OAI.NumberTheory.HeckeWeil.EN.Adjunction
public import OAI.NumberTheory.HeckeWeil.EN.LargeHeat

/-!
# Rank defect, fusion and intervals

With just a floor at the source or a ceiling at the target, conservation of
length on grading the graph computes a directed gap. We obtain contractivity,
then fusion with no other caps. This in particular handles lifting through
an interval with unbounded endpoints.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {f : Value A B}

section
variable (hf : Quasi f)
include hf

lemma tp_prop (x : Em G A) (y : Em G B) :
    (twist f x y).port ≤ y ∧ Emit x.val f (twist f x y).port.val :=
  (le_tp hf ..).mp le_rfl

lemma tk_prop (x : Em G A) (y : Em G B) :
    x ≤ (twist f x y).ker ∧ Emit (twist f x y).ker.val f y.val :=
  (tk_le hf ..).mp le_rfl

lemma len_twist (x : Em G A) (y : Em G B) :
    len (twist f x y).port + len (twist f x y).ker = len x + len y := by
  rw [split_len, ← Em.len_val, val_twist hf, Gate.len_act, len_tensor, Em.len_val, Em.len_val]

lemma pull_charge {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    gap (pull a f y) x = len y - len (twist f x y).port := by
  rw [gap_eq_sup, sup_comm, ← ker_twist hf hx]
  linarith [len_twist hf x y]

lemma push_charge (x : Em G A) {b} {y : Em G B} (hy : y ≤ anchor b) :
    gap y (push b f x) = len (twist f x y).ker - len x := by
  rw [gap_eq, ← port_twist hf _ hy]
  linarith [len_twist hf x y]

end

lemma gap_pull_push (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
    (hx : anchor a ≤ x) (hy : y ≤ anchor b) :
    gap (pull a f y) x = gap y (push b f x) := by
  rw [pull_charge hf hx, port_twist hf x hy, gap_eq]

lemma len_pull (hf : Quasi f) (a) {b} {y : Em G B} (hy : y ≤ anchor b) :
    len (pull a f y) - len (anchor a : Em G A) = gap y (push b f (anchor a)) := by
  rw [← gap_pull_push hf le_rfl hy, gap_of_ge (pull_lower hf ..)]

lemma gap_pull (hf : Quasi f) (a) (y z : Em G B) :
    gap (pull a f y) (pull a f z) ≤ gap y z := by
  rw [pull_charge hf (pull_lower hf ..), gap_eq]
  apply sub_le_sub_left
    (len_mono ((le_tp hf ..).mpr
      ⟨inf_le_left, (pull_emit hf ..).trans ((Em.emit_iff ..).mpr inf_le_right)⟩))

lemma gap_push (hf : Quasi f) (b) (x z : Em G A) :
    gap (push b f x) (push b f z) ≤ gap x z := by
  rw [push_charge hf z (push_upper hf ..), gap_eq_sup]
  apply sub_le_sub_right
    (len_mono ((tk_le hf ..).mpr
      ⟨le_sup_right, eqcomp hf ((Em.emit_iff ..).mpr le_sup_left) (emit_push hf ..)⟩))

lemma len_pull_le (hf : Quasi f) {a} {y : Em G B} (hy : anchor a ≤ y) :
    len (pull a f y) - len (anchor a : Em G A) ≤ len y - len (anchor a : Em G B) := by
  have h := gap_pull hf a y (anchor a)
  rwa [pull_anchor hf, gap_of_ge (pull_lower hf ..), gap_of_ge hy] at h

lemma len_pull_zero (hf : Quasi f) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 f y) ≤ len y := by
  simpa using len_pull_le hf (a := 0) (y := y) (by simpa using hy)

lemma pull_tp (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    pull a f (twist f x y).port = pull a f y ⊓ x := by
  obtain ⟨h, e⟩ := tp_prop hf x y
  have k := pull_mono hf a h
  refine eq_of_len (le_inf k ((pull_le_iff hf hx _).mpr e)) ?_
  have d := gap_pull hf a y (twist f x y).port
  rw [gap_of_ge k, gap_of_ge h, ← pull_charge hf hx, gap_eq] at d
  linarith

lemma push_tk (hf : Quasi f) (x : Em G A) {b} {y : Em G B} (hy : y ≤ anchor b) :
    push b f (twist f x y).ker = push b f x ⊔ y := by
  obtain ⟨h, e⟩ := tk_prop hf x y
  have k := push_mono hf b h
  symm
  refine eq_of_len (sup_le k ((le_push_iff hf hy _).mpr e)) ?_
  have d := gap_push hf b (twist f x y).ker x
  rw [gap_of_ge k, gap_of_ge h, ← push_charge hf _ hy, gap_eq_sup, sup_comm] at d
  linarith

lemma pull_inf_push (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
    (hx : anchor a ≤ x) (hy : y ≤ anchor b) :
    pull a f (y ⊓ push b f x) = pull a f y ⊓ x := by
  rw [← port_twist hf _ hy, pull_tp hf hx]

lemma push_sup_pull (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
    (hx : anchor a ≤ x) (hy : y ≤ anchor b) :
    push b f (x ⊔ pull a f y) = push b f x ⊔ y := by
  rw [← ker_twist hf hx, push_tk hf _ hy]

lemma pull_push (hf : Quasi f) {a} (b) {x : Em G A} (hx : anchor a ≤ x) :
    pull a f (push b f x) = x ⊓ pull a f (anchor b) := by rw [push, pull_tp hf hx, inf_comm]

lemma push_pull (hf : Quasi f) (a) {b} {y : Em G B} (hy : y ≤ anchor b) :
    push b f (pull a f y) = y ⊔ push b f (anchor a) := by rw [pull, push_tk hf _ hy, sup_comm]

lemma pull_interval (hf : Quasi f) (a) {y z : Em G B} (h : y ≤ z) :
    (pull a f) '' Set.Icc y z = Set.Icc (pull a f y) (pull a f z) := by
  refine Set.Subset.antisymm ((pull_mono hf a).image_Icc_subset) ?_
  rintro x ⟨h₁, h₂⟩
  have hx := (pull_lower hf ..).trans h₁
  refine ⟨(twist f x z).port,
    ⟨(le_tp hf ..).mpr ⟨h, (pull_le_iff hf hx _).mp h₁⟩, (tp_prop hf ..).1⟩, ?_⟩
  rw [pull_tp hf hx, inf_eq_right.mpr h₂]

lemma push_interval (hf : Quasi f) (b) {x z : Em G A} (h : x ≤ z) :
    (push b f) '' Set.Icc x z = Set.Icc (push b f x) (push b f z) := by
  refine Set.Subset.antisymm ((push_mono hf b).image_Icc_subset) ?_
  rintro y ⟨h₁, h₂⟩
  have hy := h₂.trans (push_upper hf ..)
  refine ⟨(twist f x y).ker,
    ⟨(tk_prop hf ..).1, (tk_le hf ..).mpr ⟨h, (le_push_iff hf hy _).mp h₂⟩⟩, ?_⟩
  rw [push_tk hf _ hy, sup_eq_right.mpr h₁]

lemma y_lel (hf : Quasi f) (x : Em G A) (y : Em G B) :
    Emit y.val (Value.inl _ _) (twist f x y).val := by
  rw [twist_in hf (emBot _)]
  have e : (Value.fst _ _ + f ∘ₑ Value.snd _ _) ∘ₑ Value.inl _ _ =
      Value.id _ + fun i _ => f i 0 := rfl
  rw [e]
  exact ⟨emit_zero ..,
    (member_self y.mem).add (tiny_emit (Tiny.const _) (emBot _) (emTop _))⟩

lemma twist_hull (hf : Quasi f) (x : Em G A) (y : Em G B) :
    twist f x y ⊔ (y ⊞ₑ x) = y ⊞ₑ (twist f x y).ker := by
  apply split_eq_of
  · exact sup_le ((le_box ..).mpr ⟨y_lel hf x y, ker_emit _⟩)
      ((box_le_box ..).mpr ⟨le_rfl, (tk_prop hf ..).1⟩)
  · exact le_trans (by rw [port_box, port_box]) (port_mono le_sup_right)
  · rw [ker_box]; exact ker_mono le_sup_left

omit [EA G] in
lemma box_len (x : Em G A) (y : Em G B) :
    len (x ⊞ₑ y) = len x + len y := by
  rw [← split_len, port_box, ker_box]

lemma sup_twist (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x)
    (y : Em G B) :
    twist f x y ⊔ (y ⊞ₑ x) = y ⊞ₑ (x ⊔ pull a f y) := by rw [twist_hull hf, ker_twist hf hx]

lemma gap_twist (hf : Quasi f) (a) (y : Em G B) :
    gap (twist f (anchor a) y) (y ⊞ₑ anchor a) =
      len (pull a f y) - len (anchor a : Em G A) := by
  rw [gap_eq_sup, twist_hull hf, box_len, box_len, pull]
  ring

lemma tkp_dist (hf : Quasi f) (x u : Em G A) (y v : Em G B) :
    dist (twist f x y).port (twist f u v).port ^ 2 +
    dist (twist f x y).ker (twist f u v).ker ^ 2 ≤ dist x u ^ 2 + dist y v ^ 2 := by
  rw [← Em.dist_val, ← Em.dist_val (twist f x y).ker, val_port, val_ker, val_port, val_ker]
  apply (grade_dist ..).trans
  rw [val_twist hf, val_twist hf, Gate.dist_act, dist_sq_tensor, Em.dist_val, Em.dist_val]

lemma dist_pull (hf : Quasi f) (a) (y z : Em G B) :
    dist (pull a f y) (pull a f z) ≤ dist y z := by
  apply le_of_sq_le_sq _ dist_nonneg
  simpa [pull] using (le_add_of_nonneg_left (sq_nonneg _)).trans
    (tkp_dist hf (anchor a) (anchor a) y z)

lemma continuous_pull (hf : Quasi f) (a) :
    Continuous (pull (G := G) a f) :=
  (LipschitzWith.of_dist_le_mul (K := 1)
    (fun x z => by simpa using dist_pull hf a x z)).continuous

lemma dist_push (hf : Quasi f) (b) (x z : Em G A) :
    dist (push b f x) (push b f z) ≤ dist x z := by
  apply le_of_sq_le_sq _ dist_nonneg
  simpa [push] using (le_add_of_nonneg_right (sq_nonneg _)).trans
    (tkp_dist hf x z (anchor b) (anchor b))

lemma continuous_push (hf : Quasi f) (b) :
    Continuous (push (G := G) b f) :=
  (LipschitzWith.of_dist_le_mul (K := 1)
    (fun x z => by simpa using dist_push hf b x z)).continuous

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
