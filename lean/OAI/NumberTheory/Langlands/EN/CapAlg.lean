module

public import OAI.NumberTheory.Langlands.EN.DispAlg

/-!
# Algebraic control rules

See Paper 7, `Wv:gates:control`, `Wflag:sec:EN1`. We use the EA rule
(`Control`) as hypothesis for postprocessing a lower cap through
arbitrary functions. Many manipulations do not need even this.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K}
variable {A D : Lab K} {B C : ALab K}
variable {x : State G A} {f : Map A B.lab} {s : Shift A B} {l u t : ℝ}

section Low

lemma low_push_iff (B : ALab K) (e : Gate A D) (g : Map D B.lab) (x : State G A) (t : ℝ) :
    Low B g (push e x) t ↔ Low B (g.comp e.toMap) x t :=
  emit_push_iff ..

lemma Low.push (h : Low B f x t) (e : Gate A D) (g : Map D B.lab)
    (he : ∀ a, g (e a) = f a) :
    Low B g (EN.push e x) t := by
  have hf : g.comp e.toMap = f := Map.ext he
  rwa [low_push_iff, hf]

lemma Low.pair {g : Map A C.lab} (h : Low B f x t) (k : Low C g x t) :
    Low (B.prod C) (f.pair g) x t := by
  change Emit (B.prod C) _ _ (anchor G (B.lab.prod C.lab) t)
  rw [anchor_prod]
  exact h.emit.column k.emit

lemma low_fst_iff (B : ALab K) (f : Map A B.lab)
    (x : State G A) (y : State G D) (t : ℝ) :
    Low B (f.comp (.fst A D)) (x ⊗ₑ y) t ↔ Low B f x t :=
  emit_fst_iff ..

lemma low_snd_iff (B : ALab K) (f : Map A B.lab)
    (x : State G A) (y : State G D) (t : ℝ) :
    Low B (f.comp (.snd D A)) (y ⊗ₑ x) t ↔ Low B f x t :=
  emit_snd_iff ..

lemma Low.fst (h : Low B f x t) (y : State G D) :
    Low B (f.comp (.fst A D)) (x ⊗ₑ y) t :=
  (low_fst_iff ..).mpr h

lemma Low.snd (h : Low B f x t) (y : State G D) :
    Low B (f.comp (.snd D A)) (y ⊗ₑ x) t :=
  (low_snd_iff ..).mpr h

lemma Low.prod {g : Map D C.lab} {y : State G D} (h : Low B f x t) (k : Low C g y t) :
    Low (B.prod C) (f.prod g) (x ⊗ₑ y) t :=
  (h.fst y).pair (k.snd x)

lemma Low.comp_hom (h : Low B f x t) (g : B.Hom C) : Low C (g.toMap.comp f) x t :=
  h.emit.trans (emit_anchor _ _ _ le_rfl)

section Control

variable [Control G]

lemma Low.control (h : Low B f x t) (e : FiberGate B.lab D D) :
    EN.push (e.pull f).gate (x ⊗ₑ anchor G D t) = x ⊗ₑ anchor G D t := by
  rw [← displacement_eq_zero]
  refine le_antisymm ((Control.bound B f x t e).trans ?_) (displacement_nonneg ..)
  rw [h.emit.disp_zero, mul_zero]

lemma Low.comp (h : Low B f x t) (C : ALab K) (g : Map B.lab C.lab) :
    Low C (g.comp f) x t :=
  h.control ((Shift.reg C).fiberGate.pull g)

lemma Low.all {y : State G B.lab} (h : Low B (.id _) y t) (C : ALab K)
    (g : Map B.lab C.lab) :
    Low C g y t :=
  h.comp C g

end Control

lemma Low.emit_of (h : Low B f x l) {y : State G B.lab}
    (k : High (.reg B) y u) (hu : u ≤ l) :
    Emit B f x y :=
  (h.mono hu).emit.trans_id k.emit

end Low

section High

lemma High.push (h : High s x u) (e : Gate A D) (v : Shift D B)
    (he : ∀ a b, e (s a b) = v (e a) b) :
    High v (EN.push e x) u :=
  h.carries.transfer ((Carries.refl _).prod (.of_push ..)) fun _ => Prod.ext rfl (he ..)

lemma high_push_iff (s : Shift D B) (e : Gate A D) (x : State G A) (u : ℝ) :
    High s (push e x) u ↔ High (s.pull e) x u := by
  constructor
  · intro h
    rw [← push_symm_push e x]
    refine h.push _ _ fun a b => ?_
    rw [Shift.pull_apply, Gate.apply_symm_apply]
  · exact fun h => h.push e _ fun _ _ => Gate.apply_symm_apply ..

lemma high_onFst_iff (s : Shift A B) (x : State G A) (y : State G D) (u : ℝ) :
    High (s.onFst D) (x ⊗ₑ y) u ↔ High s x u := by
  have he : displacement ((s.onFst D).gate) (anchor G B.lab u ⊗ₑ x ⊗ₑ y) =
      displacement s.gate (anchor G B.lab u ⊗ₑ x) := by
    rw [← displacement_prod_refl s.gate _ y]
    exact (Carries.assoc _ _ _).symm.displacement_eq fun _ => rfl
  rw [High, ← displacement_eq_zero, he, displacement_eq_zero, High]

lemma high_onSnd_iff (s : Shift A B) (x : State G A) (y : State G D) (u : ℝ) :
    High (s.onSnd D) (y ⊗ₑ x) u ↔ High s x u := by
  rw [Shift.onSnd, ← high_push_iff, push_swap, high_onFst_iff]

lemma High.onFst (h : High s x u) (y : State G D) :
    High (s.onFst D) (x ⊗ₑ y) u :=
  (high_onFst_iff ..).mpr h

lemma High.onSnd (h : High s x u) (y : State G D) :
    High (s.onSnd D) (y ⊗ₑ x) u :=
  (high_onSnd_iff ..).mpr h

end High

section Internal

/-- Internal control via a fresh additive register carrying the instruction. -/
lemma displacement_byMap_le (f : Map A B.lab) (s : Shift A B) (x : State G A)
    (hf : ∀ a b, f (s a b) = f a) (y : State G B.lab) :
    displacement (s.byMap f hf) x ≤
      2 * (disp B f x y + displacement s.gate (y ⊗ₑ x)) := by
  let h := (Gate.swap A B.lab).trans (s.gate.trans (.swap ..))
  have dh : displacement s.gate (y ⊗ₑ x) = displacement h (x ⊗ₑ y) :=
    (Carries.swap y x).displacement_eq fun _ => rfl
  have cm : ((shear B f).trans h).trans ((shear B f).symm.trans h.symm) =
      (s.byMap f hf).prod (.refl _) := by
    ext z : 1
    obtain ⟨a,b⟩ := z
    change
      (s (s a ((b : B) + (f a : B))) (-((b : B) + (f a : B) +
        -(f (s a ((b : B) + (f a : B))) : B))),
        (b : B) + (f a : B) + -(f (s a ((b : B) + (f a : B))) : B)) = (s a (f a), (b : B))
    rw [hf, add_neg_cancel_right, ← s.add, add_comm (b : B), add_neg_cancel_right]
  rw [dh, ← displacement_prod_refl (s.byMap f hf) x y, ← cm]
  exact displacement_commutator_le ..

lemma Low.shift (h : Low B f x l) (k : High s x l)
    (hf : ∀ a b, f (s a b) = f a) :
    EN.push (s.byMap f hf) x = x := by
  rw [← displacement_eq_zero]
  refine le_antisymm ((displacement_byMap_le f s x hf (anchor G B.lab l)).trans ?_)
    (displacement_nonneg ..)
  rw [h.emit.disp_zero, displacement_eq_zero.mpr k.eq, add_zero, mul_zero]

lemma Low.shift_fresh (h : Low B f x l) {v : Shift D B} {y : State G D} (k : High v y l) :
    EN.push (v.fiberGate.pull f).gate (x ⊗ₑ y) = x ⊗ₑ y :=
  (h.fst y).shift (k.onSnd x) (fun _ _ => rfl)

end Internal

lemma High.control (h : High s x u) (g : Map D B.lab) (ht : u ≤ t) :
    EN.push (s.fiberGate.pull g).gate (anchor G D t ⊗ₑ x) = anchor G D t ⊗ₑ x :=
  (low_anchor G B g ht).shift_fresh h

lemma High.mono (h : High s x u) (ht : u ≤ t) : High s x t :=
  h.control (.id _) ht

lemma High.of_map (h : High s x u) (v : Shift A C) (g : Map C.lab B.lab)
    (hg : ∀ a c, s a (g c) = v a c) :
    High v x u :=
  (EN.carries (h.control g le_rfl)).congr fun _ => Prod.ext rfl (hg ..)

lemma High.restrict (h : High s x u) (g : C.Hom B) :
    High (s.restrict g) x u :=
  h.of_map _ g.toMap fun _ _ => rfl

lemma High.combine {v : Shift A C} (h : High s x u) (k : High v x u)
    {E : ALab K} (w : Shift A E) (g : Map E.lab B.lab) (j : Map E.lab C.lab)
    (hw : ∀ a e, v (s a (g e)) (j e) = w a e) :
    High w x u :=
  ((EN.carries (h.control g le_rfl)).trans (EN.carries (k.control j le_rfl))).congr
    fun _ => Prod.ext rfl (hw ..)

lemma High.prod {v : Shift D C} {y : State G D}
    (h : High s x u) (k : High v y u) :
    High (s.prod v) (x ⊗ₑ y) u :=
  (h.onFst y).combine (k.onSnd x) _ (.fst B.lab C.lab) (.snd B.lab C.lab) fun _ _ => rfl

section Whole

variable {z : State G B.lab} {w : State G C.lab}

lemma Caps.prod (h : Caps B z l u) (k : Caps C w l u) :
    Caps (B.prod C) (z ⊗ₑ w) l u :=
  ⟨h.le, h.low.prod k.low, h.high.prod k.high⟩

lemma Capped.prod (h : Capped B z) (k : Capped C w) :
    Capped (B.prod C) (z ⊗ₑ w) := by
  obtain ⟨l,u,h⟩ := h
  obtain ⟨a,b,k⟩ := k
  exact ((h.mono (min_le_left l a) (le_max_left u b)).prod
    (k.mono (min_le_right l a) (le_max_right u b))).capped

lemma Low.push_add (h : Low B (.id _) z l) (C : ALab K) (e : Gate B.lab C.lab)
    (he : ∀ a b : B, e (a+b) = (e a : C) + (e b : C)) :
    Low C (.id _) (EN.push e z) l := by
  have := h.emit.transport C (.id _) e e (fun _ _ => he ..)
  rw [push_anchor] at this
  exact this

lemma High.push_add (h : High (.reg B) z u) (C : ALab K) (e : Gate B.lab C.lab)
    (he : ∀ a b : B, e (a+b) = (e a : C) + (e b : C)) :
    High (.reg C) (EN.push e z) u := by
  have := Emit.transport h.emit C (.id _) e e (fun _ _ => he ..)
  rw [push_anchor] at this
  exact this

lemma Caps.push_add (h : Caps B z l u) (C : ALab K) (e : Gate B.lab C.lab)
    (he : ∀ a b : B, e (a+b) = (e a : C) + (e b : C)) :
    Caps C (push e z) l u :=
  ⟨h.le, h.low.push_add C e he, h.high.push_add C e he⟩

lemma Capped.push_add (h : Capped B z) (C : ALab K) (e : Gate B.lab C.lab)
    (he : ∀ a b : B, e (a+b) = (e a : C) + (e b : C)) :
    Capped C (push e z) := by
  obtain ⟨_,_,h⟩ := h
  exact (h.push_add C e he).capped

lemma IsEven.prod (h : IsEven B z) (k : IsEven C w) : IsEven (B.prod C) (z ⊗ₑ w) :=
  h.carries.prod k.carries

end Whole

end OAI.NumberTheory.Langlands.EN
