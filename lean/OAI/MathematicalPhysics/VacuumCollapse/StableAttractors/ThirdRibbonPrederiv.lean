module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMixed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartition

-- internal

/-!
# Pre-derivative reserves via an extra copy of the space axes

A partial-derivative estimate with its own mask and cost, before taking derivatives for
a symbol norm, is itself a symbol norm on a larger space. See
`Gauge.sym_prederiv_iff` and `Gauge.sym_prederiv_one` (all costs one on the extra axes).
Also slicing lemmas on a general product: `Gauge.sym_slices_iff`
(bounded number of derivatives), `Gauge.sym_pairMask_iff` (all orders).
`Gauge.sym_low_unit` spends unit-cost reserves to reduce some costs on a finite jet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public noncomputable section

variable {ι κ : Type}

/-- Use `m` on left letters and `n` on right letters. -/
def Mask.pairMask (m : Mask ι) (n : Mask κ) : Mask (ι ⊕ κ) where
  words := {w | w ∈ m.left ∧ w ∈ n.right}
  nil' := ⟨m.left.nil, n.right.nil⟩
  sub' h h' := ⟨m.left.sub h h'.1, n.right.sub h h'.2⟩
  perm' h h' := ⟨m.left.perm h h'.1, n.right.perm h h'.2⟩

namespace Mask

variable {m : Mask ι} {n : Mask κ}

lemma pairMask_le_left : m.pairMask n ≤ m.left := fun _ h => h.1
lemma pairMask_le_right : m.pairMask n ≤ n.right := fun _ h => h.2
lemma pairMask_top : m.pairMask (⊤ : Mask κ) = m.left :=
  Mask.ext fun _ => and_iff_left trivial

lemma mem_pairMask_lr (u : List ι) (v : List κ) :
    u.map Sum.inl ++ v.map Sum.inr ∈ m.pairMask n ↔ u ∈ m ∧ v ∈ n := by
  change (_ ∈ m.left ∧ _ ∈ n.right) ↔ _
  rw [mem_via, mem_via]
  simp

/-- Add an order cutoff. -/
def throughOrder (m : Mask ι) (k : ℕ∞) : Mask ι where
  words := {w | (w.length : ℕ∞) ≤ k ∧ w ∈ m}
  nil' := ⟨by simp, m.nil⟩
  sub' h hh := ⟨(Nat.cast_le.mpr h.length_le).trans hh.1, m.sub h hh.2⟩
  perm' h hh := ⟨h.length_eq ▸ hh.1, m.perm h hh.2⟩

end Mask

variable {X Y E : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pds_comp_add_left (w : List κ) (f : Y → E) (t : Y) :
    pds w (fun y => f (t + y)) = fun y => pds w f (t + y) := by
  simp only [add_comm t, pds_comp_add_right]

namespace Gauge

variable {G : Gauge} {x : ℋ X} {y : ℋ Y} {s : ℋ ℝ}

section slice

variable {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {m : Mask ι} {n : Mask κ}
variable {f : ℋ (X × Y → E)}

-- As for slicing in Calc.Interpolate, now in the other direction with two masks.

lemma perm_lr (w : List (ι ⊕ κ)) :
    ∃ (u : List ι) (v : List κ), w.Perm (u.map Sum.inl ++ v.map Sum.inr) := /-impl-/
  ⟨_, _, perm_join w⟩

-- begin internal

private lemma pslice_bound
    {w : List (ι ⊕ κ)} {u : List ι} {v : List κ}
    (hp : w.Perm (u.map Sum.inl ++ v.map Sum.inr))
    (hf : Ev (CAt w.length f (x, y))) :
    G.Dom (pds w f (x, y)) (s * (w.map (Sum.elim c d)).prod) ↔
    G.Dom (pds u (fun z => pds v (fun y' => f (z, y')) y) x)
      ((s * (v.map d).prod) * (u.map c).prod) := by
  have he : Ev (pds w f (x, y) = pds u (fun z => pds v (fun y' => f (z, y')) y) x) :=
    hf.mono fun h => (pds_perm hp h).trans (pds_lr u v (by simpa [hp.length_eq] using h))
  have hr [Cur] : s * (w.map (Sum.elim c d)).prod = (s * (v.map d).prod) * (u.map c).prod := by
    rw [(hp.map _).prod_eq]
    simp only [List.map_append, List.map_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
      List.prod_append]
    rw [← mul_assoc, mul_right_comm]
  simp only [hr]
  exact ⟨fun h => h.congr he, fun h => h.congr (he.mono fun h => h.symm)⟩

-- end internal

/-- Equivalence via slices, differentiating in the right space first. -/
lemma sym_slices_iff {k l : ℕ∞} (hlen : ∀ v ∈ n, (v.length : ℕ∞) ≤ l) :
    G.Sym (k+l) f (x, y) (Sum.elim c d) s ((m.throughOrder k).pairMask n) ↔
    UCAt (k+l) f (x, y) ∧ ∀ v ∈ n,
      G.Sym k (fun z => pds v (fun y' => f (z, y')) y) x c (s * (v.map d).prod) m := /-impl-/ by
  constructor
  · intro h
    refine ⟨h.uc, fun v hv => ⟨?_, fun u hu hm => ?_⟩⟩
    · exact fun p hp => (h.uc (p + v.length)
        (by simpa using add_le_add hp (hlen v hv))).mono fun h => h.sliceR v le_rfl
    · have hl : ((u.map Sum.inl ++ v.map Sum.inr).length : ℕ∞) ≤ k+l := by
        simpa using add_le_add hu (hlen v hv)
      exact (pslice_bound .rfl (h.uc _ hl)).mp (h.bound _ hl
        ((Mask.mem_pairMask_lr ..).mpr ⟨⟨hu, hm⟩, hv⟩))
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun w hw hm => ?_⟩
    obtain ⟨u, v, hp⟩ := perm_lr w
    obtain ⟨hu, hv⟩ := (Mask.mem_pairMask_lr ..).mp (Mask.perm _ hp hm)
    exact (pslice_bound hp (hf _ hw)).mpr ((h v hv).bound _ hu.1 hu.2)

/-- All-orders slicing, differentiating in the right space first. -/
lemma sym_pairMask_iff :
    G.Sym ⊤ f (x, y) (Sum.elim c d) s (m.pairMask n) ↔
    UCAt ⊤ f (x, y) ∧ ∀ v ∈ n,
      G.Sym ⊤ (fun z => pds v (fun y' => f (z, y')) y) x c (s * (v.map d).prod) m := by
  have hm : m.throughOrder ⊤ = m := Mask.ext fun _ => and_iff_right le_top
  conv_lhs => rw [← hm]
  exact sym_slices_iff (k := ⊤) (l := ⊤) (fun _ _ => le_top)

/-- Derivatives through order `k`, paying only for left letters, from a
`k`-derivative unit-cost reserve in the right letters. -/
lemma sym_low_unit {k : ℕ} {f : ℋ (X → Y → E)}
    (hf : ∀ v : List κ, v.length ≤ k →
      G.Sym ⊤ (fun z => pds v (f z.1) z.2) (x, y) (Sum.elim c d) s m.left) :
    G.Sym k (Function.uncurry f) (x, y) (Sum.elim c (fun _ => 1)) s m.left := by
  have H : G.Sym ⊤ (Function.uncurry f) (x, y) (Sum.elim c (fun _ => 1)) s
      (m.pairMask (Mask.limit k)) := by
    refine sym_pairMask_iff.mpr ⟨(hf [] (Nat.zero_le _)).uc, fun v hv => ?_⟩
    rw [← Mask.pairMask_top] at hf
    simpa using (sym_pairMask_iff.mp (hf v hv)).2 [] (Mask.nil _)
  refine ⟨H.uc.lower le_top, fun w hw hm => H.bound w le_top ⟨hm, ?_⟩⟩
  exact (List.length_filterMap_le ..).trans (Nat.cast_le.mp hw)

end slice

section prederiv

variable {c : ℋ (ι ⊕ κ → ℝ)} {d : ℋ (κ → ℝ)} {m : Mask (ι ⊕ κ)} {n : Mask κ}
variable {f : ℋ (X → Y → E)}

lemma sym_prederiv_iff :
    G.Sym ⊤ (fun z => f z.1.1 (z.1.2 + z.2)) ((x, y), 0) (Sum.elim c d) s (m.pairMask n) ↔
    ∀ v ∈ n, G.Sym ⊤ (fun z => pds v (f z.1) z.2) (x, y) c (s * (v.map d).prod) m := by
  rw [sym_pairMask_iff]
  simp only [pds_comp_add_left, add_zero]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hf : UCAt ⊤ (fun z => f z.1 z.2) (x, y) := (h [] n.nil).uc
  refine UCAt.comp (g := fun z => f z.1 z.2)
    (f := fun z : (X × Y) × Y => (z.1.1, z.1.2 + z.2)) ?_ ?_
  · simpa only [add_zero] using hf
  · exact UCAt.of_ev (Ev.all (by unfold CAt; fun_prop))

lemma sym_prederiv_one :
    G.Sym ⊤ (fun z => f z.1.1 (z.1.2 + z.2)) ((x, y), 0)
      (Sum.elim c (fun _ => 1)) s (m.pairMask n) ↔
    ∀ v ∈ n, G.Sym ⊤ (fun z => pds v (f z.1) z.2) (x, y) c s m := by
  rw [sym_prederiv_iff]
  simp

end prederiv

end Gauge

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
