module

public import OAI.NumberTheory.Langlands.BlochKato.Pad
import OAI.NumberTheory.Langlands.BlochKato.Script.Products

/-!
# Differential slot splice
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}

/-- Difference quotient, first copy kernel coordinate. -/
def diffSeat (Y : ALab finiteKit) :=
  (shear Y (.id Y.lab)).symm.trans (Gate.swap ..)

lemma diffSeat_symm (d k : Y) : (diffSeat Y).symm (d, k) = (k, d+k) := rfl

lemma diffSeat_emits {X : Geo finiteKit} {x y : State X Y.lab}
    (e : Emits Y x y) : push (diffSeat Y) (x ⊗ₑ y) = y ⊗ₑ x := by
  rw [diffSeat, push_trans]
  have h := push_symm_push (shear Y (.id Y.lab)) (x ⊗ₑ y)
  rw [e] at h
  rw [h, push_swap]

lemma Remote.slide_self {X : Geo finiteKit} (x : State X U) (y : State X V) :
    Remote.Slide (x ⊗ₑ y) x y :=
  ⟨Gate.refl _, fun _ => rfl, push_refl _, .of_forall (fun _ => push_refl _)⟩

namespace Tone.Chime

open scoped Classical

lemma positive {u : Tone Y.lab} (hu : Chime Y u) (a b) : 0 ≤ u a b := hu.nonneg ..

lemma product_at {u : Tone Y.lab} {v : Tone Z.lab} (hu : Chime Y u) (hv : Chime Z v)
    (a : Y) (b : Z) (c : Y) (d : Z) :
    u.product v (a, b) (c, d) = max (u a c) (v b d) := by
  simp only [product]
  split_ifs with ac bd
  · rw [ac, hu.self, max_eq_right (hv.positive b d)]
  · rw [bd, hv.self, max_eq_left (hu.positive a c)]
  · rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma slide {u : Tone Y.lab} {v : Tone Z.lab} (hu : Chime Y u) (hv : Chime Z v)
    {t : Tone (Y.lab.prod Z.lab)} (σ : Y → Z)
    (e : ∀ (a : Y) (b : Z) (c : Y) (d : Z),
      t (a, b) (c, d) = max (u a c) (v (b + σ a) (d + σ c))) :
    Slide t u v := by
  refine ⟨shear Z ⟨σ, trivial⟩, fun _ => rfl, ?_, ?_⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    rw [Tone.pull, shear_apply, shear_apply, hu.product_at hv, e]
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr fun b =>
    eventually_ge_atTop (v a b))] with T h
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Tone.pull, shear_apply, shear_apply]
  change (u.shift T).product v (a, b+σ a) (c, d+σ c) = _
  by_cases eq : a = c
  · subst c; simp [product, hv.trans]

  · have low y z : v y z ≤ u a c + T :=
      (h y z).trans (le_add_of_nonneg_left (hu.positive a c))
    simp [product, shift, eq, max_eq_left (low _ _)]

lemma replace_entry {t : Tone Y.lab} (h : Chime Y t) {a b c d} (x : t a c = 0)
    (y : t b d = 0) : t a b = t c d := by
  have s {a c} (w : t a c = 0) (b) : t a b ≤ t c b := by
    simpa [w, max_eq_right (h.positive ..)] using h.tri a c b
  rw [le_antisymm (s x b) (s ((h.symm ..).trans x) b), h.symm c b, h.symm c d]
  exact le_antisymm (s y c) (s ((h.symm ..).trans y) c)

lemma share {t u : Tone Y.lab} (ht : Chime Y t) (hu : Chime Y u)
    (cover : ∀ d, ∃ w, t (0 : Y) w = 0 ∧ u d w = 0) :
    Slide ((t.product u).pull (diffSeat Y).symm) 0 (t ⊔ u) := by
  choose σ h g using cover
  refine slide .zero (ht.sup hu) σ ?_
  intro a b c d
  rw [Tone.pull, diffSeat_symm, diffSeat_symm, ht.product_at hu,
    Pi.zero_apply, Pi.zero_apply, max_eq_right ((ht.sup hu).positive ..)]
  rw [add_comm b, add_comm d]
  refine congrArg₂ max (ht.replace_entry (a := b) ?_ ?_) (hu.replace_entry ?_ ?_)
  · simpa [h] using ht.trans 0 (σ a) b
  · simpa [h] using ht.trans 0 (σ c) d
  · rw [hu.trans, g]
  · rw [hu.trans, g]

end Tone.Chime

namespace Engine.Flow
variable (h : E.Flow)
include h

set_option backward.isDefEq.respectTransparency.types false in
theorem crossed {u : ι → Tone U} {v : ι → Tone V}
    (hu : Script.Good d u) (hv : Script.Good d v)
    (x : E.remote.Refs U) (y : E.remote.Refs V) :
    E.line d (fun j => (u j).product (v j)) (E.remote.tens x y) =
      E.line d (fun j => (v j).product (u j)) (E.remote.tens y x) := by
  rw [← h.relabel (hu.product hv) _ (Gate.swap ..)]
  refine congrArg₂ (E.line d) ?_ (funext fun i => funext fun p => push_swap ..)
  ext j ⟨a, b⟩ ⟨c, k⟩
  simp [Tone.pull, Tone.product]
  split_ifs <;> try rfl
  · subst_vars
    rw [(hu.tone j).self, (hv.tone j).self]
  · exact max_comm ..

theorem spacer_left {v : ι → Tone V} (hv : Script.Good d v)
    (y : E.remote.Refs V) (U : Lab finiteKit) :
    E.line d (fun j => Tone.product 0 (v j)) (E.remote.tens (A:=U) 0 y) =
      E.line d v y :=
  (h.crossed (hv.blank U) hv ..).trans (h.spacer hv ..)

variable {t u : ι → Tone Y.lab}

theorem share (ht : Script.Good d t)
    (ct : ∀ j, Tone.Chime Y (t j)) (cu : ∀ j, Tone.Chime Y (u j))
    (cover : ∀ j a, ∃ w, t j (0 : Y) w = 0 ∧ u j a w = 0)
    {x y v w : E.remote.Refs Y.lab}
    (rig : ∀ i p, Remote.Slide (EN.push (diffSeat Y) (x i p ⊗ₑ y i p)) (w i p) (v i p)) :
    E.line d (fun j => (t j).product (u j)) (E.remote.tens x y) ≤
      E.line d (fun j => (t j ⊔ u j).product 0) (E.remote.tens v w) := by
  have n : Script.Good d (fun _ => (0 : Tone Y.lab)) := ht.blank Y.lab
  have s := ht.like fun j => ((ct j).sup (cu j)).good
  rw [← h.relabel (ht.product (ht.like fun j => (cu j).good)) _ (diffSeat Y),
    h.crossed s n]
  exact h.slide n s (fun j => (ct j).share (cu j) (cover j)) rig

end Engine.Flow
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Price erasures without insertion

Killing clean kernels. Erasing ordinary axes by independent presentation and diagonal warming.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}

namespace Tone.Chime

lemma clean {t : Tone (Y.prod C).lab} (h : Chime (Y.prod C) t)
    (cov : ∀ c : C, ∃ y, t (0 : Y.prod C) (y, c) = 0) :
    Slide (t.pull (Gate.swap Y.lab C.lab).symm) 0 (t.pull (fun y : Y => ((y, 0) : Y.prod C))) := by
  choose σ z using cov
  let f := AddMonoidHom.inl Y C
  have p : Chime Y (t.pull (fun y : Y => ((y, 0) : Y.prod C))) :=
    h.pull (Z:=Y) f
  refine slide .zero p (fun c => -σ c) ?_
  intro a b c d
  rw [Pi.zero_apply, Pi.zero_apply, max_eq_right (p.positive ..)]
  have key (c : C) (y : Y) : t (y, c) (y + -σ c, 0) = 0 := by
    have k := h.trans 0 (σ c, c) (y + -σ c, 0)
    rw [zero_add, z] at k
    change t _ (σ c + (y + -σ c), c+0) = _ at k
    rw [add_zero, show σ c + (y + -σ c) = y by rw [add_left_comm];simp] at k
    rwa [h.symm]
  exact h.replace_entry (key ..) (key ..)

end Tone.Chime

namespace Engine.Flow

variable (h : E.Flow)
include h

lemma kernel {s : Script B.D (Y.prod C).lab} (hs : s.Valid)
    (ps : s.Positive (Y.prod C)) (hr : s.relOnly = s)
    (clean : ∀ z (c : C), ∃ y : Y, s.rel z (0 : Y.prod C) (y, c) = 0) (q : E.remote.Refs Y.lab) :
    E.pay ⟨s, E.remote.tens (A' := C.lab) q 0⟩ ≤
      E.pay ⟨Script.pull (fun y : Y => ((y, 0) : Y.prod C)) s, q⟩ := by
  obtain ⟨ι, _, d, t, ht, rfl⟩ := hs.clear
  have c := ht.chime ps
  rw [Script.pull_chart]
  have g : Script.Good d (fun j => (t j).pull (A:=Y.lab) (fun y : Y => ((y, 0) : Y.prod C))) :=
    ht.like fun j => ((c j).pull (Z:=Y) (AddMonoidHom.inl Y C)).good
  change E.line d t _ ≤ E.line d _ _
  rw [← h.relabel ht.toGood _ (Gate.swap Y.lab C.lab), ← h.spacer_left g q C.lab]
  apply h.slide (ht.blank _) g
  · intro j
    apply (c j).clean
    intro v
    obtain ⟨f, _, _, e⟩ := ht.relative hr j
    obtain ⟨z, hz⟩ : ∃ z, B.readRel z (d j) ≠ 0 := by
      by_contra! n
      simp [e, Surface.readRel_apply] at n
      exact ht.here j (by rw [e, show f = 0 by ext; apply n, map_zero])
    obtain ⟨y, no⟩ := clean z v
    rw [← Script.see_readRel, ht.see_eq _ hz] at no
    exact ⟨y, (mul_eq_zero.mp no).resolve_left hz⟩
  · intro i p
    rw [Remote.push, Remote.tens, push_swap]
    exact Remote.slide_self ..

/-- Restore one axis slot after muting. -/
lemma restore {t : ι → Tone Y.lab} (ht : Script.Good d t)
    (ct : ∀ j, Tone.Chime Y (t j)) {q} (hq : E.remote.Positive Y q)
    (j₀) (free : B.form (d j₀) = 0)
    {r : ι → Tone Y.lab} (mute : r j₀ = 0) (keep : ∀ j, j ≠ j₀ → r j = t j) :
    E.line d r q ≤ E.line d t q := by
  classical
  let a j : ℝ := if j = j₀ then 1 else 0
  let u j := a j • t j₀
  have old j : (r j = t j ∧ u j = 0) ∨ (r j = 0 ∧ u j = t j) := by
    rcases eq_or_ne j j₀ with rfl|n
    · exact .inr ⟨mute, by simp [u, a]⟩
    · exact .inl ⟨keep j n, by simp [u, a, n]⟩
  have cr j : Tone.Chime Y (r j) := by
    rcases old j with k|k
    · rw [k.1]; exact ct j
    · rw [k.1]; exact .zero
  have hr := ht.like fun j => (cr j).good
  have fee := h.solo hr (ht.tone j₀) q (c:=a) (by intro j; change 0 ≤ ite _ _ _; split <;> norm_num)
  rw [show ∑ j, a j • d j = d j₀ by simp [a, ite_smul],
    free, mul_zero, add_zero] at fee
  have merge j : t j = r j ⊔ u j := by
    rcases old j with k|k <;> simp [k.1, k.2, (ct j).nonneg]
  rw [← fee, ← h.spacer ht q Y.lab]
  simp_rw [show (fun j => (t j).product (0 : Tone Y.lab)) = (fun j => (r j ⊔ u j).product 0)
    from funext fun j => congrArg (fun s => Tone.product s _) (merge j)]
  apply h.share (u:=u) hr cr
  · intro j
    rcases old j with k|k
    · rw [k.2]; exact .zero
    · rw [k.2]; exact ct j
  · intro j a
    rcases old j with k|k
    · exact ⟨(0 : Y), (cr j).self _, by rw [k.2];rfl⟩
    · exact ⟨a, by rw [k.1];rfl, by rw [k.2, (ct j).self]⟩
  · intro i p
    change Remote.Slide (EN.push _ (_ ⊗ₑ 0)) _ _
    rw [diffSeat_emits (hq i p).nonneg]
    exact Remote.slide_self ..

lemma mute_many {t : ι → Tone Y.lab} (ht : Script.Good d t)
    (ct : ∀ j, Tone.Chime Y (t j)) {q} (hq : E.remote.Positive Y q)
    (s : Finset ι) (free : ∀ j ∈ s, B.form (d j) = 0)
    {r : ι → Tone Y.lab} (mute : ∀ j ∈ s, r j = 0) (keep : ∀ j ∉ s, r j = t j) :
    E.line d r q ≤ E.line d t q := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [show r = t by ext j; rw [keep j (by simp)]]
  | @insert j s _ ih =>
    let u k := if k = j then 0 else t k
    have back := h.restore ht ct hq j (free j (by simp)) (r:=u)
      (by simp [u]) (by intro k n; simp [u, n])
    refine le_trans ?_ back
    have c k : Tone.Chime Y (u k) := by
      dsimp [u]
      split
      · exact .zero
      · exact ct k
    apply ih (ht.like fun k => (c k).good) c
    · exact fun k g => free _ (by simp [g])
    · exact fun k g => mute _ (by simp [g])
    · intro k n
      rcases eq_or_ne k j with rfl|ne
      · rw [mute k (by simp)]; simp [u]
      · rw [keep k (by simp [ne, n])]; simp [u, ne]

set_option backward.isDefEq.respectTransparency.types false in
lemma axes {s : Script B.D Y.lab} {q : E.remote.Refs Y.lab}
    (hs : s.Valid) (ps : s.Positive Y) (hq : E.remote.Positive Y q) :
    E.pay ⟨s.relOnly, q⟩ ≤ E.pay ⟨s, q⟩ := by
  classical
  obtain ⟨ι, _, d, t, ht, rfl⟩ := hs.clear
  let m := Finset.univ.filter fun j => B.age (d j) = 0
  let r j := if B.age (d j) = 0 then 0 else t j
  have cases' j : (B.age (d j) = 0 ∧ B.form (d j) = 0) ∨
      (B.age (d j) ≠ 0 ∧ B.rel (B.age (d j)) = d j) := by
    have s := ht.slot j
    have n := ht.here j
    generalize d j = v at *
    cases s with
    | rel =>
      right
      rw [Surface.age_rel]
      exact ⟨fun h => n (by rw [h, map_zero]), rfl⟩
    | axis => exact .inl ⟨B.age_axis .., B.axis_form_zero ..⟩
  have e : (Script.chart d t).relOnly = Script.chart d r := by
    funext a b
    simp only [Script.relOnly, Script.chart, Finset.sum_apply, Script.single, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases cases' j with w|w <;> simp [r, w.1, w.2]
  rw [e]
  apply h.mute_many ht.toGood (ht.chime ps) hq m
  · intro j hj
    exact ((cases' j).resolve_right (fun w => w.1 (Finset.mem_filter.mp hj).2)).2
  · intro j g; simp [m] at g; simp [r, g]
  · intro j g; simp [m] at g; simp [r, g]

end Engine.Flow
end OAI.NumberTheory.Langlands.BlochKato
