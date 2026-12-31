module

public import OAI.NumberTheory.Langlands.BlochKato.Difference
public import OAI.NumberTheory.Langlands.BlochKato.InkAPI
import OAI.NumberTheory.Langlands.BlochKato.Script.Products

/-!
# Peeling a spur's unused spectators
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

namespace Engine.Flow

variable (h : E.Flow)

include h in
lemma pad_compare {t : ι → Tone A} {z : E.remote.Refs A}
    {u : ι → Tone U} (hu : Script.Good d u) (x : E.remote.Refs U)
    (g : Gate A (U.prod V))
    (eqt : ∀ j, ((u j).product (0 : Tone V)).pull g = t j)
    (eqr : ∀ i p, EN.push g (z i p) = x i p ⊗ₑ 0) :
    E.line d t z = E.line d u x := by
  have k := h.relabel (hu.product (hu.blank V)) (E.remote.tens x 0) g.symm
  rw [Gate.symm_symm] at k
  refine Eq.trans ?_ (k.trans (h.spacer hu x V))
  refine congrArg₂ _ (funext (fun j => (eqt j).symm)) (funext fun i => funext fun p => ?_)
  change _ = EN.push _ (_ ⊗ₑ 0)
  rw [← eqr, push_symm_push]

lemma mask_gate (ν : C →+ Z) (hn : Function.Surjective ν) :
    ∃ (N : Lab finiteKit) (g : Gate C.lab (Z.lab.prod N)), ∀ c, (g c).1 = ν c := by
  let K := ALab.ofFinite ν.ker
  choose σ e using hn
  let flag : ALab.Flag K C Z :=
    ⟨⟨ν.ker.subtype, trivial⟩, ⟨ν, trivial⟩, ⟨σ, trivial⟩, Subtype.val_injective,
      fun c => ⟨fun hc => ⟨⟨c, hc⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩, e⟩
  exact ⟨_, flag.coord, flag.coord_fst⟩

lemma right_blank {t : Tone U} (ht : t.Good) (nn : ∀ a b, 0 ≤ t a b)
    (a b) (c d : V) : t.product 0 (a, c) (b, d) = t a b := by
  simp only [Tone.product, Pi.zero_apply, max_eq_left (nn ..)]
  split_ifs with h
  · rw [h, ht.self]
  all_goals rfl

variable {W : ALab finiteKit}

include h in
lemma peel {ν : C →+ Z} (hn : Function.Surjective ν)
    {t : ι → Tone W.lab} (ht : Script.Good d t) (ct : ∀ j, Tone.Chime W (t j))
    {u : ι → Tone (Y.prod Z).lab} (cu : ∀ j, Tone.Chime (Y.prod Z) (u j))
    {v : ι → Tone (Y.prod C).lab} (cv : ∀ j, Tone.Chime (Y.prod C) (v j))
    (e : ∀ j y c y' c', u j (y, ν c) (y', ν c') = v j (y, c) (y', c'))
    (x : E.remote.Refs W.lab) (r : E.remote.Refs Y.lab) :
    E.line d (fun j => (t j).product (v j))
        (E.remote.tens x (E.remote.tens (A':=C.lab) r 0)) =
      E.line d (fun j => (t j).product (u j))
        (E.remote.tens x (E.remote.tens (A':=Z.lab) r 0)) := by
  obtain ⟨n, g, fg⟩ := mask_gate ν hn
  let k := ((Gate.refl Y.lab).prod g).trans (Gate.assoc _ _ _).symm
  let l := ((Gate.refl W.lab).prod k).trans (Gate.assoc _ _ _).symm
  apply h.pad_compare (ht.product (ht.like fun j => (cu j).good)) _ l
  · intro j
    ext ⟨a, y, c⟩ ⟨b, y', c'⟩
    change ((t j).product (u j)).product 0 ((a, y, (g c).1), (g c).2) ((b, y', (g c').1), (g c').2) = _
    rw [right_blank ((ct j).good.product (cu j).good), fg, fg, (ct j).product_at (cu j),
      (ct j).product_at (cv j), e]
    rintro ⟨a, v⟩ ⟨b, w⟩
    rw [(ct j).product_at (cu j)]
    exact le_max_of_le_left ((ct j).positive ..)
  · intro i p
    simp only [l, k, Remote.tens, Pi.zero_apply, push_trans, push_prod, push_refl, push_zero]
    rw [← zero_tens_zero, push_assoc_symm, push_assoc_symm]

end Engine.Flow
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Simultaneous presentation of a chord
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D}

namespace Stencil

open Analysis.Langlands

variable {L : Type} [Fintype L] {S : Stencil G L}
variable {Z : ι → ALab finiteKit} {p : (i : ι) → Pulse G L Y (Z i)}

theorem Chord.grid (h : S.Chord p) (B : Surface G) :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → Age G) (w : ι → κ → ℝ) (r : κ → L),
      (∀ j, 0 ≤ f j) ∧ (∀ j, Surface.Short (f j)) ∧
      Pairwise (fun j j' => f j ⊓ f j' = 0) ∧
      (∀ j, S.Coarse (f j)) ∧ 0 ≤ w ∧
      (∀ {A} (t : L → Tone A) (i), S.relInk B (p i).age t =
        Script.chart (fun j => B.rel (f j)) (fun j => w i j • t (r j))) := by
  classical
  obtain ⟨κ, g, loc, pick, c, hc, e, hs⟩ := aligned_partition h.aligned
  let z k := (p (pick k)).age
  have hz k : S.Slot (z k) := h.slot _
  let f (j : κ × L) := (z j.1).mask (S.clopen j.2)
  let w i (j : κ × L) := if j.1 = loc i then c i else 0
  have lo j : 0 ≤ f j := Age.mask_nonneg (hz _).nonneg _
  have hi j : f j ≤ z j.1 := Age.mask_le (hz _).nonneg _
  refine ⟨κ × L, inferInstance, f, w, Prod.snd, lo, ?_, ?_, ?_, ?_, ?_⟩

  · intro j
    obtain ⟨a, b, n, r⟩ := (hz j.1).narrow
    exact ⟨a, b, n, r.of_le (lo j) (hi j)⟩
  · rintro ⟨k, a⟩ ⟨l, b⟩ n
    refine le_antisymm ?_ (le_inf (lo _) (lo _))
    by_cases h : k = l
    · subst k; intro x
      have ab : a ≠ b := n ∘ congrArg (Prod.mk l)
      change min (f (l, a) x) (f (l, b) x) ≤ 0
      by_cases lx : S.label x.2 = a <;> simp [Age.mask_apply, f, lx, ab]
    exact (inf_le_inf (hi _) (hi _)).trans_eq (hs h)
  · rintro ⟨k, a⟩ x y t u
    by_cases n : S.label y.2 = a <;> simp [Age.mask_apply, f, u, n, (hz k).coarse x y t u]
  · intro i j; change 0 ≤ ite _ _ _; split; exact (hc i).le; exact le_rfl
  · intro A t i
    rw [e i]
    have scale (l) : (c i • z (loc i)).mask (S.clopen l) =
        c i • (z (loc i)).mask (S.clopen l) := by
      ext x; by_cases g : S.label x.2 = l <;> simp [Age.mask_apply, g]
    change S.relInk B (c i • z (loc i)) t = _
    funext a b
    simp [relInk, scale, Script.chart, Fintype.sum_prod_type, Script.single,
      w, f, smul_smul, mul_comm]

    symm
    rw [Finset.sum_eq_single_of_mem (loc i) (Finset.mem_univ _)]
    · simp
    · intro _ _ n; simp [n]

end Stencil

namespace Script

lemma Good.chart_join {t : ι → Tone A} (h : Good d t) (u v : ι → Tone A) :
    chart d (u ⊔ v) = chart d u ⊔ chart d v := by
  apply eq_see
  intro w
  rw [show (chart d u ⊔ chart d v).see w = (chart d u).see w ⊔ (chart d v).see w from
    funext fun _ => funext fun _ => map_sup w ..]
  simp_rw [see_chart]
  by_cases z : ∀ i, w (d i) = 0
  · simp [z]
  obtain ⟨i, n⟩ := not_forall.mp z
  have e a : ∑ j, w (d j) • (a : ι → Tone A) j = w (d i) • a i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ ne => by
      rw [h.alone w n ne, zero_smul]
  rw [e, e, e]
  ext
  exact mul_max_of_nonneg _ _ (w.nonneg (h.nonneg i))

end Script

namespace Stencil

variable {κ : Type}

/-- Abstract fusion, for slots with enough fresh marker capacity to
change the mask coordinate of one pulse arbitrarily while fixing the
others (encode by `joint` below). -/
theorem chord_induction {u : ι → κ → Tone Y.lab}
    (c : ∀ i j, Tone.Chime Y (u i j))
    (joint : ∀ i j (a : Y), ∃ w, u i j a w = 0 ∧
      ∀ i', i' ≠ i → u i' j (0 : Y) w = 0)
    {pay : (κ → Tone Y.lab) → ℝ} (base : 0 ≤ pay 0)
    {p : ι → ℝ}
    (step : ∀ t : κ → Tone Y.lab, (∀ j, Tone.Chime Y (t j)) → ∀ i,
      (∀ j (a : Y), ∃ w, t j (0 : Y) w = 0 ∧ u i j a w = 0) →
      pay t + p i ≤ pay (t ⊔ u i)) :
    ∑ i, p i ≤ pay (peak u) := by
  classical
  suffices ∀ s : Finset ι, ∑ i ∈ s, p i ≤ pay (peak fun i => if i ∈ s then u i else 0)
    by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa [show peak (fun _ : ι => (0 : κ → Tone Y.lab)) = 0 from peak_zero] using base
  | @insert i s n ih =>
    let t := peak fun i => if i ∈ s then u i else 0
    rw [show peak (fun k => if k ∈ insert i s then u k else 0) = t ⊔ u i from ?_,
      Finset.sum_insert n, add_comm]

    · refine le_trans (add_le_add_left ih _) (step t ?_ i ?_)
      · intro j
        rw [show t j = peak (fun k => (if k ∈ s then u k else 0) j) from
          map_peak (fun a : κ → Tone Y.lab => a j) (fun _ _ => rfl) rfl _]
        apply Tone.Chime.sup'
        rintro (_|k) _
        · exact .zero
        · change Tone.Chime Y ((if k ∈ s then u k else 0) j)
          split; exact c ..; exact .zero
      · intro j a
        obtain ⟨w, ok, z⟩ := joint i j a
        refine ⟨w, ?_, ok⟩
        rw [show t j (0:Y) w = peak (fun k => (if k ∈ s then u k else 0) j (0:Y) w)
          from map_peak (fun v : κ → Tone Y.lab => v j (0:Y) w) (fun _ _ => rfl) rfl _]
        refine le_antisymm (peak_le.mpr ⟨le_rfl, ?_⟩) (peak_nonneg _)
        intro k
        split
        · rename_i m
          exact (z k (ne_of_mem_of_not_mem m n)).le
        · exact le_rfl
    · apply eq_of_forall_ge_iff
      intro a
      dsimp [t]
      rw [peak_le, sup_le_iff, peak_le]
      simp only [Finset.mem_insert]
      constructor
      · rintro ⟨z, h⟩
        refine ⟨⟨z, fun k => ?_⟩, by simpa using h i⟩
        split; rename_i m; simpa [m] using h k; exact z
      · rintro ⟨⟨z, h⟩, p⟩
        refine ⟨z, fun k => ?_⟩
        rcases eq_or_ne k i with rfl|ne
        · simpa using p
        · simpa [ne] using h k

omit [Fintype ι] in
lemma joint_mask {Z : ι → ALab finiteKit} (r : (i : ι) → Y →+ Z i)
    {ν : (i : ι) → C →+ Z i} (hν : Function.Surjective (fun c i => ν i c))
    (b : ι → ℝ) (i) (a : Y.prod C) :
    let u i : Tone (Y.prod C).lab := Tone.single ((r i).coprod (ν i)) (b i)
    ∃ w, u i a w = 0 ∧ ∀ k, k ≠ i → u k (0:Y.prod C) w = 0 := by
  classical
  obtain ⟨x, h⟩ := hν (Pi.single i ((r i).coprod (ν i) a))
  change (fun i => ν i x) = _ at h
  refine ⟨(0, x), ?_, ?_⟩
  · apply ite_eq_left
    simpa using (congrFun h i).symm
  · intro k n
    apply ite_eq_left
    simpa [n] using (congrFun h k).symm

end Stencil
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Separating the catalysts (SR §22)

Warm along the difference quotient to unmask the remote rig.
Charging a copy at total heat on the same slots, graded by the
same quotient, lets us measure the resulting fee by longitude.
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

lemma total_slide {t : Tone Y.lab} (h : Chime Y t) (cap : ∀ a b, t a b ≤ 1) :
    let total := Tone.full Y.lab 1
    Slide ((t.product total).pull (diffSeat Y).symm) t total := by
  intro v
  have top : Chime Y v := full zero_le_one
  refine slide h top (fun a => a) ?_
  intro a b c d
  rw [Tone.pull, diffSeat_symm, diffSeat_symm, h.product_at top,
    add_comm b, add_comm d]
  by_cases e : a+b = c+d
  · have f : t b d = t a c := by
      rw [h.symm b, ← h.trans_zero d b, ← h.trans_zero a c,
        show d-b = a-c from sub_eq_sub_iff_add_eq_add.mpr ((add_comm ..).trans e.symm)]
    rw [f]
  · have g : v (a+b) (c+d) = 1 := ite_eq_right e
    rw [g, max_eq_right (cap ..), max_eq_right (cap ..)]

end Tone.Chime

namespace Engine.Flow

theorem surcharge (h : E.Flow) {t : ι → Tone Y.lab} (ht : Script.Good d t)
    (ct : ∀ j, Tone.Chime Y (t j)) (cap : ∀ j a b, t j a b ≤ 1)
    {q : E.remote.Refs Y.lab} (hq : ∀ i p, Emits Y (q i p) 0)
    (passive : E.line d (fun j => (t j).product 0)
        (E.remote.tens 0 q) = E.line d t 0) :
    E.line d t q ≤ E.line d t 0 +
      ∑ i, B.D.deg (∑ j, d j) (!i) * E.remote.bill i q := by
  let v := Tone.full Y.lab 1
  have hv : v.Good := Tone.good_full ..
  have hv' := ht.like fun _ => hv
  have step : E.line d (fun j => (t j).product v) (E.remote.tens q 0) ≤
      E.line d (fun j => (t j).product v) (E.remote.tens 0 q) := by
    rw [← h.relabel (ht.product hv') _ (diffSeat Y)]
    refine h.slide ht hv' (fun j => (ct j).total_slide (cap j)) ?_
    intro i p
    rw [Remote.push, Remote.tens, Pi.zero_apply, Pi.zero_apply, diffSeat_emits (hq i p)]
    exact Remote.slide_self ..
  have c : 0 ≤ fun _ : ι => (1 : ℝ) := fun _ => zero_le_one
  have L := h.solo ht hv q c
  have R := h.gain ht hv 0 (y:=q) (.inr rfl) c
  simp only [one_smul, passive] at L R
  linarith

end Engine.Flow
end OAI.NumberTheory.Langlands.BlochKato
