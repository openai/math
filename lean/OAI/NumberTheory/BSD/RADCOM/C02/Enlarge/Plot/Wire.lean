module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Algebra
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Full

/-!
# Wiring

A `Wire` in the physical frame takes a point and stacks it several
times, with each copy transported through its own gate (possibly
changing layouts). Then rearrange rows.

To describe labels for this operation, one specifies where we send
each physical row of each copy, and the layout permutation on each
copy.

All other choices of how to write the operation (order of the
copies, intermediate row choices, etc.) do not matter.

Here we set up constructions on wires, with their actions on labels
and points. Coherence will be established in a more general form in
`Travel`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ

open Web Loose

variable [Copies F]

/-- Stack of gates, followed by row permutation. -/
structure Wire (S T : 𝓡) where
  I : Slots
  M : F
  port : I → (S ⟶ᵍ (M ⌢ₘ T.2))
  row : (F.copy I ▣ M) ⟶ᵍ T.1

namespace Wire
variable {S T U : Mark.frame F τ}

abbrev gate (w : Wire S T) : (w.I ▤ (w.M ⌢ₘ T.2)) ⟶ᵍ T :=
  rowOnly w.row T.2

abbrev lay (w : Wire S T) (i : w.I) : Hom S.2 T.2 := (w.port i).2

def send (w : Wire S T) (i : w.I) {ω : F.Ω} (p : F.L S.1 ω) : F.L T.1 ω :=
  F.eval w.row ω (F.pack (F.write w.I ω i, F.eval (w.port i).1 ω p))

lemma surj (w : Wire S T) {ω} (q : F.L T.1 ω) :
    ∃ i p, w.send i p = q := by
  obtain ⟨z,rfl⟩ := (F.eval w.row ω).surjective q
  obtain ⟨⟨a,b⟩,rfl⟩ := F.pack.surjective z
  obtain ⟨i,rfl⟩ := (F.write w.I ω).surjective a
  obtain ⟨p,rfl⟩ := (F.eval (w.port i).1 ω).surjective b
  exact ⟨i,p,rfl⟩

lemma disjoint (w : Wire S T) {i j : w.I} {ω} {p q : F.L S.1 ω}
    (h : w.send i p = w.send j q) : i = j :=
  (F.write w.I ω).injective
    (congrArg Prod.fst (F.pack.injective ((F.eval w.row ω).injective h)))

def run {W : Web 𝓡} [LooseData W] (w : Wire S T) (x : W S) : W T :=
  w.gate ▷ᵍ lstk w.I (fun i => w.port i ▷ᵍ x)

variable {W : Web (Mark.frame F τ)} [Lat W] [Loose W]

lemma dist_run (w : Wire S T) (x y : W S) :
    dist (w.run x) (w.run y) = dist x y := by
  rw [run, run, dist_act]
  exact dist_lstk_eq _ _ _ _ fun i => dist_act ..

lemma run_inf (w : Wire S T) (x y : W S) :
    w.run (x ⊓ y) = w.run x ⊓ w.run y := by
  simp [run, lstk_inf, Lat.act_inf]

lemma run_sup (w : Wire S T) (x y : W S) :
    w.run (x ⊔ y) = w.run x ⊔ w.run y := by
  simp [run, lstk_sup, Lat.act_sup]

lemma run_shift (w : Wire S T) (x : W S) (t) :
    w.run (shift x t) = shift (w.run x) t := by
  simp [run, lstk_shift, Lat.act_shift]

section one
variable [Full F]

abbrev solo := Slots.of Unit

def soloUnit (F : Frame) [Copies F] [Full F] :
    F.copy solo ⟶ᵍ F.unit :=
  (Full.realize _ _ (fun ω =>
    (F.write solo ω).symm.trans (show Unit ≃ F.L F.unit ω from
      ⟨fun _ => F.dot ω, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩))).choose

def pop (A : F) : (F.copy solo ▣ A) ⟶ᵍ A :=
  soloUnit F ⊠ᵍ F.id _ ≫ᵍ F.swap .. ≫ᵍ F.unitor _

def one (g : S ⟶ᵍ T) : Wire S T :=
  ⟨solo, T.1, fun _ => g, pop _⟩

lemma one_send (g : S ⟶ᵍ T) (i : solo) {ω} (p : F.L S.1 ω) :
    (one g).send i p = F.eval g.1 ω p := by
  change F.eval (pop T.1) ω (F.pack (F.write solo ω i, F.eval g.1 ω p)) = _
  simp [pop]

lemma one_run (g : S ⟶ᵍ T) (x : W S) : (one g).run x = g ▷ᵍ x := by
  change rowOnly (pop T.1) T.2 ▷ᵍ lstk solo (fun _ => g ▷ᵍ x) = _
  rw [lstk_const, ← act_seq]
  let m := Mark.frame F τ
  let k : (F.copy solo ⌢ₘ empty) ⟶ᵍ m.unit := rowOnly (soloUnit F) _
  mark_via (k ⊠ᵍ m.id T ≫ᵍ m.swap _ _ ≫ᵍ m.unitor T) using [pop, k, m]
  rw [act_seq, act_par, act_zero, act_id, act_seq, act_swap]
  exact W.act_unitor _

end one

section trans
variable (w : Wire S T) (v : Wire T U)

def thread (j : v.I) : (F.copy w.I ▣ w.M) ⟶ᵍ v.M :=
  w.row ≫ᵍ (v.port j).1

abbrev trans : Wire S U where
  I := v.I.prod w.I
  M := w.M
  port ji := w.port ji.2 ≫ᵍ bend w.M (v.lay ji.1)
  row := ((F.fuse v.I w.I)⁻¹ᵍ ⊠ᵍ F.id _) ≫ᵍ F.assoc .. ≫ᵍ
    F.ctrl v.I (w.thread v) ≫ᵍ v.row

lemma trans_send (ji : v.I.prod w.I) {ω} (p : F.L S.1 ω) :
    (w.trans v).send ji p = v.send ji.1 (w.send ji.2 p) := by
  unfold send
  dsimp +instances [trans]
  mark_simp
  rw [eval_inv_fuse, F.eval_assoc, F.eval_ctrl, thread, F.eval_seq]

lemma thread_gate (j : v.I) :
    arrayMap w.I (bend w.M (v.lay j)) ≫ᵍ rowOnly (w.thread v j) U.2 =
      w.gate ≫ᵍ v.port j := by
  mark_chase [thread, lay, gate]

lemma trans_gate :
    (w.trans v).gate =
      (arrayFuse v.I w.I (w.M ⌢ₘ U.2))⁻¹ᵍ ≫ᵍ
      rowOnly (F.ctrl v.I (w.thread v)) U.2 ≫ᵍ v.gate := by
  apply Prod.ext
  · simp [arrayFuse, gate, rowOnly, trans, F.seq_seq]
  · rfl

lemma trans_run (x : W S) :
    (w.trans v).run x = v.run (w.run x) := by
  let f (j : v.I) (i : w.I) :=
    (w.port i ≫ᵍ bend w.M (v.lay j)) ▷ᵍ x
  change (w.trans v).gate ▷ᵍ lstk (v.I.prod w.I) (fun ji => f ji.1 ji.2) = _
  rw [trans_gate, ← fuse_lstk, act_seq, inv_act, act_seq, rowOnly,
      ctrl_lstk (A := w.I ▤ (w.M ⌢ₘ U.2)) (B := v.M ⌢ₘ U.2)]
  have hf (j : v.I) :
      rowOnly (w.thread v j) U.2 ▷ᵍ lstk w.I (f j) =
        v.port j ▷ᵍ w.run x := by
    rw [run, ← act_seq, ← thread_gate, act_seq, act_lstk]
    simp [f]
  exact congrArg (fun u => v.gate ▷ᵍ lstk v.I u) (funext hf)

end trans

section fst

abbrev fst (w : Wire S T) (U : 𝓡) : Wire (S ▣ U) (T ▣ U) where
  I := w.I
  M := w.M ▣ U.1
  port i := w.port i ⊠ᵍ (Mark.frame F τ).id U
  row := (F.assoc ..)⁻¹ᵍ ≫ᵍ w.row ⊠ᵍ F.id _

lemma fst_send (w : Wire S T) (i : w.I) {ω} (p : F.L S.1 ω) (q : F.L U.1 ω) :
    (w.fst U).send i (F.pack (p,q)) = F.pack (w.send i p,q) := by
  mark_simp [send, fst]

lemma fst_gate (w : Wire S T) :
    arrayAssoc w.I (w.M ⌢ₘ T.2) U ≫ᵍ (w.fst U).gate =
      w.gate ⊠ᵍ (Mark.frame F τ).id U := by
  mark_chase [fst, gate]

lemma fst_run (w : Wire S T) (x : W S) (y : W U) :
    (w.fst U).run (x ⊗ᵍ y) = w.run x ⊗ᵍ y := by
  have h := congrArg (fun g => g ▷ᵍ (lstk w.I (fun i => w.port i ▷ᵍ x) ⊗ᵍ y))
    (fst_gate w)
  rw [act_seq, lstk_ten, act_par, act_id] at h
  refine Eq.trans ?_ h
  change (w.fst U).gate ▷ᵍ lstk w.I
    (fun i => (w.port i ⊠ᵍ (Mark.frame F τ).id U) ▷ᵍ (x ⊗ᵍ y)) = _
  simp

end fst

section arrays
variable (w : Wire S T) (K : Slots)

abbrev lift : Wire (K ▤ S) (K ▤ T) where
  I := w.I
  M := F.copy K ▣ w.M
  port i := arrayMap K (w.port i)
  row := cross .. ≫ᵍ F.id _ ⊠ᵍ w.row

lemma lift_send (i : w.I) {ω} (k : F.L (F.copy K) ω) (p : F.L S.1 ω) :
    (w.lift K).send i (F.pack (k,p)) = F.pack (k,w.send i p) := by
  mark_simp [send, lift, cross]

lemma lift_gate :
    (w.lift K).gate = arrayCross w.I K (w.M ⌢ₘ T.2) ≫ᵍ arrayMap K w.gate := rfl

lemma lift_run (x : W (K ▤ S)) :
    (w.lift K).run x =
      arrayMap K w.gate ▷ᵍ arrayCross w.I K (w.M ⌢ₘ T.2) ▷ᵍ
        lstk w.I (fun i => arrayMap K (w.port i) ▷ᵍ x) := by
  rw [run, lift_gate, act_seq]

lemma lift_lstk (x : K → W S) :
    (w.lift K).run (lstk K x) = lstk K (fun k => w.run (x k)) := by
  rw [lift_run]
  simp_rw [act_lstk]
  rw [cross_stack, act_lstk]
  rfl

lemma lift_lmix [AllTight W] (g : K.GLQ) (x : W (K ▤ S)) :
    lmix K g ((w.lift K).run x) = (w.lift K).run (lmix K g x) := by
  rw [lift_run, lift_run, lmix_act, cross_mix]
  simp only [lmix_act]

end arrays

section align

variable (w v : Wire S T)

lemma bij (f : w.I → v.I) (s : w.I → (S ⟶ᵍ S))
    (hs : ∀ i {ω} (p : F.L S.1 ω),
      v.send (f i) (F.eval (s i).1 ω p) = w.send i p) :
    Function.Bijective f := by
  obtain ⟨ω⟩ := F.axes
  obtain ⟨p⟩ := F.ne S.1 ω
  constructor
  · intro i j e
    obtain ⟨q,hq⟩ := (F.eval (s j).1 ω).surjective (F.eval (s i).1 ω p)
    apply w.disjoint (ω := ω) (p := p) (q := q)
    rw [← hs, ← hs, hq, e]
  · intro j
    obtain ⟨i,q,hq⟩ := w.surj (v.send j p)
    exact ⟨i, v.disjoint ((hs i q).trans hq)⟩

lemma align_gate (e : w.I ≃ v.I) (h : w.I → (w.M ⟶ᵍ v.M))
    (hs : ∀ i ω p,
      F.eval v.row ω (F.pack (F.write v.I ω (e i), F.eval (h i) ω p)) =
      F.eval w.row ω (F.pack (F.write w.I ω i,p))) :
    w.gate =
      rowOnly (F.ctrl w.I h) T.2 ≫ᵍ
      arrayPerm w.I v.I (v.M ⌢ₘ T.2) e ≫ᵍ
      v.gate := by
  mark_chase [gate, hs]

lemma align_run (e : w.I ≃ v.I) (x : W S) (s : w.I → (S ⟶ᵍ S))
    (hx : ∀ i, s i ▷ᵍ x = x)
    (hl : ∀ i, (s i).2.trans (v.lay (e i)) = w.lay i)
    (hs : ∀ i ω (p : F.L S.1 ω),
      v.send (e i) (F.eval (s i).1 ω p) = w.send i p) :
    w.run x = v.run x := by
  let h (i : w.I) : w.M ⟶ᵍ v.M :=
    (w.port i).1⁻¹ᵍ ≫ᵍ (s i).1 ≫ᵍ (v.port (e i)).1
  have hg := w.align_gate v e h (by
    intro i ω q
    obtain ⟨p,rfl⟩ := (F.eval (w.port i).1 ω).surjective q
    simp only [h, Frame.eval_seq, Frame.eval_inv_after]
    exact hs i ω p)
  have hp (i : w.I) :
      w.port i ≫ᵍ rowOnly (h i) T.2 = s i ≫ᵍ v.port (e i) := by
    apply Prod.ext
    · simp only [seq_fst, rowOnly, h]
      rw [← Frame.seq_seq, Frame.seq_inv, Frame.id_seq]
    · exact (hl i).symm
  rw [run, hg, act_seq, act_seq, rowOnly,
    ctrl_lstk (A := w.M ⌢ₘ T.2) (B := v.M ⌢ₘ T.2), perm_lstk]
  refine congrArg (fun u => v.gate ▷ᵍ lstk v.I u) (funext fun j => ?_)
  rw [← act_seq, ← rowOnly, hp, act_seq, hx, Equiv.apply_symm_apply]

/-- Slot criterion for equality. Each slot of w has an equivalent slot
of v; equivalent means they have identical label action (including
layout permutation) up to an automorphism fixing x. -/
lemma align (x : W S)
    (h : ∀ i : w.I, ∃ (j : v.I) (s : S ⟶ᵍ S),
      s ▷ᵍ x = x ∧ s.2.trans (v.lay j) = w.lay i ∧
      ∀ ω (p : F.L S.1 ω), v.send j (F.eval s.1 ω p) = w.send i p) :
    w.run x = v.run x := by
  choose f s hx hl hs using h
  exact align_run w v (Equiv.ofBijective f (bij w v f s (fun i {ω} => hs i ω))) x s hx hl hs

end align

end Wire
end OAI.NumberTheory.BSD.RADCOM.Enlarge
