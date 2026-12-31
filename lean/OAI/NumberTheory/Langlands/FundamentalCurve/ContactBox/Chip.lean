module

public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Proj

/-!
# Chip algebra

Packet projections split cuts not using their chip.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

section
variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

lemma Proj.splits_rank (P : Proj L) (hz : rk (⊥ : L) = 0) (x) :
    P.Splits x ↔ rk (P.A ⊓ x) + rk (P.K ⊓ x) = rk x := by
  rw [P.splits_iff, ← rk_sup_add_rk_inf, inf_inf_inf_comm, P.compl.inf_eq_bot,
      bot_inf_eq, hz, add_zero]
  exact ⟨fun h => (congrArg rk h).symm,
    fun h => (eq_of_le_of_rk_ge (sup_le inf_le_right inf_le_right) h.ge).symm⟩

lemma Proj.splits_product (P : Proj L) (hz : rk (⊥ : L) = 0) (ho : rk (⊤ : L) = 1)
    {x} (ha : rk (P.A ⊓ x) = rk P.A * rk x)
    (hk : rk (P.K ⊓ x) = rk P.K * rk x) :
    P.Splits x := by
  rw [P.splits_rank hz, ha, hk, ← add_mul, ← rk_sup_add_rk_inf, P.compl.inf_eq_bot,
    P.compl.sup_eq_top, ho, hz, add_zero, one_mul]

end

namespace Stage

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K]
  {I C : Type} {X : Stage K I C} {s s' : Set I} {t t' : Set C}
  {x : X.L}

lemma seed_mono {g : Seed K I C} (hs : s ⊆ s') (ht : t ⊆ t')
    (hg : g.In s t) : g.In s' t' := by
  cases g
  · exact hs hg
  · exact ht hg
  · exact ⟨hs hg.1, ht hg.2⟩

lemma Built.mono (hs : s ⊆ s') (ht : t ⊆ t') (hx : X.Built s t x) :
    X.Built s' t' x := by
  induction hx with
  | bot => exact .bot
  | top => exact .top
  | lit hg => exact .lit (seed_mono hs ht hg)
  | inf _ _ p q => exact p.inf q
  | sup _ _ p q => exact p.sup q

lemma built_axis {i} (hi : i ∈ s) (a) : X.Built s t (X.axis i a) := .lit hi

lemma built_packet {i c} (hi : i ∈ s) (hc : c ∈ t) (A) :
    X.Built s t (X.packet i c A) := .lit ⟨hi,hc⟩

lemma built_rail {c} (hc : c ∈ t) (p a) : X.Built s t (X.rail c p a) := .lit hc

lemma built_inf {D : Type*} {u : Finset D} {f} (h : ∀ d ∈ u, X.Built s t (f d)) :
    X.Built s t (u.inf f) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact .top
  | @insert d u _ ih =>
    rw [Finset.inf_insert]
    exact .inf (h _ (Finset.mem_insert_self ..)) (ih fun _ hu => h _ (Finset.mem_insert_of_mem hu))

namespace Basic

variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]
    {w : Shape I} {v : Magazine C} (b : X.Basic w v)
    {c : C} {A : Light K}
include b

lemma rail_product (hc : c ∉ t) (hx : X.Built s t x) (p a) :
    rk (X.rail c p a ⊓ x) = rk (X.rail c p a) * rk x :=
  b.product (s := ∅) (t := {c}) (by simp) (by simpa) (built_rail (Set.mem_singleton c) _ _) hx

def proj (i : I) (h : A.mass ≤ v c) (p : Bool) : Proj X.L :=
  ⟨_,_, b.compl i c A h p⟩

lemma splits (hc : c ∉ t) (hx : X.Built s t x) (i) (h : A.mass ≤ v c) (p) :
    (b.proj i h p).Splits x := by
  induction hx with
  | bot => exact End.fix_bot _
  | top => exact End.fix_top _
  | inf _ _ u v => exact u.inf v
  | sup _ _ u v => exact u.sup v
  | lit hg =>
    apply Proj.splits_product _ b.zero b.one
    · exact b.shared _ _ _ h _ (seed_mono (Set.subset_univ _)
        (fun d hd he => hc (he ▸ hd)) hg)
    · exact b.rail_product hc (.lit hg) ..

lemma packet_product (hc : c ∉ t) (hx : X.Built s t x) (i) (h : A.mass ≤ v c) :
    rk (X.packet i c A ⊓ x) = A.mass / v c * rk x := by
  have e := (Proj.splits_rank _ b.zero _).mp (b.splits hc hx i h true)
  simp only [proj] at e
  rw [b.rail_product hc hx, b.rk_rail _ _ _ (show 0 ≤ A.mass from A.pr.mass_nonneg) h, sub_div,
    div_self (v.pos _).ne', sub_mul, one_mul] at e
  linarith only [e]

end Basic

end Stage

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
