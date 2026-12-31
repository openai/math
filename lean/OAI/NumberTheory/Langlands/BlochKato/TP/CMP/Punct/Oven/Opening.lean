module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Fare

/-!
# Opening an axis to its full width

We can vary width by adding an air pin on the opening axis.
In the already active box this makes no difference, even after
subtracting another cut. We use one-sided variations to prove
interpolation right to the critical width.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

structure Opening (A : Finset ℕ) (i : ℕ) (d : ℕ → Paint K) : Prop extends F.Good A d where
  fresh : i ∉ A
  mem : i ∈ F.I
  ne : i ≠ F.z

variable {F}

theorem Good.gap_nib (h : F.Good A d) (hi : i ∉ A) (hi' : i ∈ F.I) (a) :
    gap (F.box A d) (F.nib (insert i A) d A a) =
      ENNReal.ofReal (F.rate A A d a) := by
  rw [← h.bill a, ← h.strict hi hi' a, gap_inf]

namespace Opening

variable (h : F.Opening A i d) {x : ℝ}
include h

theorem width_pos : 0 < F.girth d i := h.pos h.fresh

theorem active : F.Good (insert i A) d := h.step h.mem

theorem vary (p : 0 < F.girth d i + x) : F.Good A (d+F.air i x) :=
  h.spectator h.fresh h.ne (F.air_pass (Finset.mem_insert_self ..) h.mem _) (F.air_price _ _) p

theorem girth_vary (x) : F.girth (d+F.air i x) i = F.girth d i + x :=
  h.girth_add h.fresh (F.air_price _ _)

theorem rate_vary (B x a) :
    F.rate A B (d+F.air i x) a =
      F.rate (insert i A) B d a * (F.girth d i + x) := by
  rw [F.rate_insert h.mem h.fresh, h.girth_vary]
  refine congrArg (· * _) (F.rate_congr ?_)
  intro j hj
  have s := F.air_pass (Finset.mem_insert_self i A) h.mem x
  rw [h.girth_add (fun hj' => hj (Finset.mem_insert_of_mem hj')) (s.free hj), add_zero]

theorem gap_limit (a) :
    Tendsto (fun x => gap (F.box A (d+F.air i x)) (F.nib (insert i A) d A a)) (𝓝 0)
      (𝓝 (gap (F.box A d) (F.nib (insert i A) d A a))) := by
  rw [h.gap_nib h.fresh h.mem, F.rate_insert h.mem h.fresh]
  have q : Tendsto (fun x => F.girth d i + x) (𝓝 0) (𝓝 (F.girth d i)) :=
    by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (F.girth d i)
  apply (ENNReal.tendsto_ofReal (q.const_mul _)).congr'
  filter_upwards [q.eventually (lt_mem_nhds h.width_pos)] with x hx
  rw [← F.nib_air (Finset.mem_insert_self i A) x, (h.vary hx).gap_nib h.fresh h.mem,
      h.rate_vary]

theorem gap_fin (a) : gap (F.box A d) (F.nib (insert i A) d A a) ≠ ⊤ := by
  rw [h.gap_nib h.fresh h.mem]
  exact ENNReal.ofReal_ne_top

theorem clear : (⨅ a, F.nib (insert i A) d A a) = ⊥ :=
  le_bot_iff.mp ((iInf_mono fun _ => F.nib_more (Finset.subset_insert ..)).trans h.active.clear.le)

/-- Tightness at the given width, from below. -/
theorem tight (q : Submodule F.target.R F.Y) (f : F.Y →ₗ[F.target.R] F.Y)
    (keeps : ∀ a, F.nib (insert i A) d A a ≤ (F.nib (insert i A) d A a).comap f)
    (below : ∀ x < 0, 0 < F.girth d i + x → ∀ a,
      F.box A (d+F.air i x) ⊓ (q ⊔ F.nib (insert i A) d A a) ≤
        (F.nib (insert i A) d A a).comap f) :
    F.box A d ⊓ q ≤ f.ker := by
  change _ ≤ Submodule.comap f ⊥
  rw [← h.clear, Submodule.comap_iInf]
  apply le_iInf
  intro a
  have s := (h.active.solid_nib A a).shut.comap f
  refine (inf_le_inf le_rfl le_sup_left).trans
    (width_left _ _ _ _ s (𝓝[<] 0) _
      ((h.gap_limit a).mono_left nhdsWithin_le_nhds) (h.gap_fin a) (keeps a) ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (neg_lt_zero.mpr h.width_pos))] with x hx hx'
  refine ⟨F.box_mono le_rfl (.of_forall fun _ => add_le_of_nonpos_right ?_),
    below x hx (neg_lt_iff_pos_add'.mp hx') a⟩
  have : x < 0 := hx
  simpa using F.air_mono (i := i) this.le _

theorem cover (q : Submodule F.target.R F.Y) (hq : Shut q)
    (above : ∀ x : ℝ, 0 < x →
      F.box (insert i A) d ≤ F.box A (d+F.air i x) ⊔ q) :
    F.box (insert i A) d ≤ F.box A d ⊔ q := by
  have hs : Shut (F.box A d ⊔ q) := by rw [sup_comm]; exact hq.sup h.solid
  apply h.active.approx hs
  intro a
  refine le_trans ?_ (sup_le_sup le_rfl (F.nib_more (Finset.subset_insert _ A)))
  have ss := hs.sup (h.active.solid_nib A a)
  rw [sup_assoc] at ss ⊢
  refine width_right _ _ _ _ le_sup_right ss (𝓝[>] 0) _
    ((h.gap_limit a).mono_left nhdsWithin_le_nhds) (h.gap_fin a) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : 0 < x := hx
  exact ⟨F.box_plus (.of_forall (F.air_nonneg this.le)),
    (above x hx).trans (sup_le_sup le_rfl le_sup_left)⟩

end Opening

namespace Opening

variable (h : F.Opening A i d)
include h

/-- Spending a leaf, below its cost — one pocket at a time. -/
theorem low {x m} (t : F.Twig A i c) (ht : F.Price i c m)
    (xp : 0 < F.girth d i + x) (hx : F.girth d i + x < m) (a) :
    F.box A (d+F.air i x) ⊓ F.claw A i d c a ≤ F.nib (insert i A) d A a := by
  have w := (h.vary xp).wide h.fresh
  rw [h.girth_vary] at w
  have low := (F.twig_token t a).tight (h.vary xp) h.mem
    ((Tendsto.eventually_lt w ht hx).mono fun _ h => h.le)
  rw [claw, F.nib_air (Finset.mem_insert_self ..),
      add_sub_right_comm, F.box_air (Finset.mem_insert_self ..)] at low
  exact low.trans (by
    rw [← F.nib_air (Finset.mem_insert_self i A) (d := d) x]
    exact F.nib_mono (Finset.subset_insert ..) (EventuallyLE.refl ..) le_rfl le_rfl)

/-- Spending a leaf above its cost. -/
theorem high {x m} (t : F.Twig A i c) (ht : F.Price i c m)
    (xp : 0 < F.girth d i + x) (hx : m < F.girth d i + x) :
    F.box (insert i A) d ≤ F.box A (d+F.air i x) ⊔ F.box (insert i A) (d-c) := by
  have solid := (h.active.less (t.pass h.active.sub)).solid
  apply h.active.approx ((h.vary xp).solid.sup solid).shut
  intro a
  have w := (h.vary xp).wide h.fresh
  rw [h.girth_vary] at w
  have high := (F.twig_token t a).cover (h.vary xp) h.mem
    ((Tendsto.eventually_lt ht w hx).mono fun _ h => h.le)
  rw [claw, F.nib_air (Finset.mem_insert_self ..),
      F.box_air (Finset.mem_insert_self ..), add_sub_right_comm,
      F.box_air (Finset.mem_insert_self ..), ← sup_assoc] at high
  exact high.trans (sup_le_sup le_rfl (F.nib_more (Finset.subset_insert ..)))

/-- Full opening: when a leaf costs exactly the width,
the two spaces are complementary. -/
theorem open_exact (t : F.Twig A i c) (ht : F.Price i c (F.girth d i)) :
    Disjoint (F.box A d) (F.box (insert i A) (d-c)) ∧
    F.box A d ⊔ F.box (insert i A) (d-c) = F.box (insert i A) d := by
  constructor
  · rw [disjoint_iff_inf_le]
    exact h.tight _ LinearMap.id (fun _ => le_rfl)
      (fun x xn xp => h.low t ht xp (add_lt_of_neg_right _ xn))
  refine le_antisymm (sup_le (F.box_widen (Finset.subset_insert ..)) (F.box_less t.nn))
    (h.cover _ (h.active.less (t.pass h.active.sub)).solid.shut fun x xp =>
      h.high t ht (add_pos h.width_pos xp) (lt_add_of_pos_right _ xp))

end Opening

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
