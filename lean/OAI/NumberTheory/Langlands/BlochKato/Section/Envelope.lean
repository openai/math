module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Upper relaxation

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {s : Set X} {f g : X → EReal} {x : X}

/-- Upper envelope from a domain. -/
def envelope (s : Set X) (f : X → EReal) (x : X) := limsup f (𝓝[s] x)

theorem le_envelope (f : X → EReal) (hx : x ∈ s) : f x ≤ envelope s f x := by
  by_contra! h
  exact (lt_irrefl _) ((eventually_nhdsWithin_iff.mp
    (eventually_lt_of_limsup_lt h)).self_of_nhds hx)

theorem envelope_le (h : ∀ y ∈ s, f y ≤ g y) (usc : UpperSemicontinuousAt g x) :
    envelope s f x ≤ g x :=
  (limsup_le_limsup (eventually_nhdsWithin_iff.mpr (.of_forall h))).trans
    (usc.upperSemicontinuousWithinAt s).limsup_le

theorem envelope_usc : UpperSemicontinuous (envelope s f) := by
  intro x a ha
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have e := eventually_nhdsWithin_iff.mp (eventually_lt_of_limsup_lt hb)
  filter_upwards [e.eventually_nhds] with y hy
  exact (limsup_le_of_le (h := (eventually_nhdsWithin_iff.mpr hy).mono
    (fun _ h => h.le))).trans_lt hba

theorem envelope_seq [FirstCountableTopology X] (hs : Dense s)
    (f : X → EReal) (x : X) :
    ∃ y : ℕ → X, (∀ n, y n ∈ s) ∧ Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => f (y n)) atTop (𝓝 (envelope s f x)) := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hs x)
  obtain ⟨y,l,t⟩ := exists_seq_tendsto_limsup (f := 𝓝[s] x) (u := f)
  obtain ⟨t,e⟩ := tendsto_nhdsWithin_iff.mp t
  obtain ⟨k,h⟩ := eventually_atTop.mp e
  exact ⟨fun n => y (n+k), fun n => h (n+k) le_add_self,
    t.comp (tendsto_add_atTop_nat k), l.comp (tendsto_add_atTop_nat k)⟩

theorem usc_bound {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → X} {v : ι → EReal} {b : EReal}
    (usc : UpperSemicontinuousAt f x) (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 b))
    (h : ∀ i, v i ≤ f (u i)) :
    b ≤ f x := by
  by_contra! hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨i,hi,hi'⟩ := ((hu.eventually (usc _ ha)).and (hv.eventually_const_lt hab)).exists
  exact hi.not_ge (hi'.le.trans (h i))

theorem envelope_add_cont_le {p : X → ℝ} (hp : ContinuousAt p x)
    (h : ∀ y ∈ s, f y ≤ g y + ↑(p y)) :
    envelope s f x ≤ envelope s g x + ↑(p x) :=
  envelope_le (g := fun y => envelope s g y + ↑(p y))
    (fun y hy => (h y hy).trans (add_le_add (le_envelope _ hy) le_rfl))
    (UpperSemicontinuousAt.add' (f := envelope s g) (g := fun y => ↑(p y))
      (envelope_usc (s := s) (f := g) x)
      (continuous_coe_real_ereal.continuousAt.comp hp).upperSemicontinuousAt
      (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))))

theorem envelope_add_cont {p : X → ℝ} (hp : ContinuousAt p x)
    (h : ∀ y ∈ s, f y = g y + ↑(p y)) :
    envelope s f x = envelope s g x + ↑(p x) := by
  refine le_antisymm (envelope_add_cont_le hp (fun y hy => (h y hy).le)) ?_
  have k : envelope s g x ≤ envelope s f x + ↑(-p x) :=
    envelope_add_cont_le hp.neg (fun y hy => by
      rw [h y hy, add_assoc]
      simp only [Pi.neg_apply, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,add_zero,le_refl])
  exact (add_le_add_left k _).trans (by rw [add_assoc, ← EReal.coe_add]; simp)

theorem envelope_super [FirstCountableTopology X] [Lattice X]
    (sup_ : Continuous (fun z : X × X => z.1 ⊔ z.2))
    (inf_ : Continuous (fun z : X × X => z.1 ⊓ z.2))
    (hs : Dense s)
    (join : ∀ a ∈ s, ∀ b ∈ s, a ⊔ b ∈ s)
    (meet : ∀ a ∈ s, ∀ b ∈ s, a ⊓ b ∈ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b))
    (fin : ∀ x, envelope s f x ≠ ⊤)
    (x y) :
    envelope s f x + envelope s f y ≤ envelope s f (x ⊔ y) + envelope s f (x ⊓ y) := by
  have usc : UpperSemicontinuous (fun z : X × X =>
      envelope s f (z.1 ⊔ z.2) + envelope s f (z.1 ⊓ z.2)) :=
    (envelope_usc.comp sup_).add' (envelope_usc.comp inf_)
      (fun _ => EReal.continuousAt_add (.inl (fin _)) (.inr (fin _)))
  obtain ⟨u,mu,tu,lu⟩ := envelope_seq hs f x
  obtain ⟨v,mv,tv,lv⟩ := envelope_seq hs f y
  have lim : Tendsto (fun n => f (u n) + f (v n)) atTop
      (𝓝 (envelope s f x + envelope s f y)) :=
    (EReal.continuousAt_add (p := (envelope s f x, envelope s f y))
      (.inl (fin _)) (.inr (fin _))).tendsto.comp (lu.prodMk_nhds lv)
  let G (z : X × X) := envelope s f (z.1 ⊔ z.2) + envelope s f (z.1 ⊓ z.2)
  have H (n) : f (u n) + f (v n) ≤ G (u n, v n) := by
    change _ ≤ envelope s f _ + envelope s f _
    exact (h _ (mu n) _ (mv n)).trans (add_le_add
      (le_envelope _ (join _ (mu n) _ (mv n))) (le_envelope _ (meet _ (mu n) _ (mv n))))
  exact usc_bound (x := (x,y)) (f := G) (usc (x,y)) (tu.prodMk_nhds tv) lim H

end OAI.NumberTheory.Langlands.BlochKato.Section
