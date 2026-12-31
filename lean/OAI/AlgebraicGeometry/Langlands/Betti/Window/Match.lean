module

public import OAI.AlgebraicGeometry.Langlands.Betti.Glue

/-!
Matching forms across a window.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Set Filter Topology

namespace Window

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {e : Window X Y} {x : X} {a : Form X} {b : Form Y}

/-- The forms agree through this window. No support condition. -/
def Match (e : Window X Y) (a : Form X) (b : Form Y) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, p z ∈ e.source → Plot p z →
    a.ev p z = b.ev (e ∘ p) z

lemma match_iff :
    Match e a b ↔ ∀ x ∈ e.source, Raw.Agree a.raw (Raw.pull e b.raw) x :=
  ⟨by rintro h _ hx _ _ _ rfl hp; exact h hx hp,
   fun h _ _ _ hx hp => h _ hx rfl hp⟩

namespace Match

lemma flip (h : Match e a b) : Match e.flip b a := by
  intro _ p z hx hp
  change _ = a.ev (e.symm ∘ p) z
  rw [h (e.map_target hx) ((e.holoAt_symm hx).plot hp)]
  exact b.ev_congr hp (EventuallyEq.symm
    (hp.continuousAt.eventually (e.eventually_right_inverse hx)))

lemma d (h : Match e a b) : Match e a.d b.d := by
  intro _ p z hx hp
  rw [Form.ev_d _ hp, Form.ev_d _ ((e.holoAt hx).plot hp)]
  apply Blade.δ_congr
  filter_upwards [hp.continuousAt (e.open_source.mem_nhds hx), hp.eventually]
    with _ hy hp'
  exact h hy hp'

lemma paint (h : Match e a b) (f : ℕ → ℕ → ℂ) :
    Match e (Form.paint f a) (Form.paint f b) :=
  fun _ _ _ hx hp => by rw [Form.ev_paint, Form.ev_paint, h hx hp]

lemma cc (h : Match e a b) : Match e a.cc b.cc :=
  fun _ _ _ hx hp => by rw [Form.ev_cc, Form.ev_cc, h hx hp]

lemma smul (h : Match e a b) (r : ℂ) : Match e (r • a) (r • b) :=
  fun _ _ _ hx hp => by rw [Form.ev_smul, Form.ev_smul, h hx hp]

variable {a' : Form X} {b' : Form Y}

lemma add (h : Match e a b) (g : Match e a' b') :
    Match e (a+a') (b+b') :=
  fun _ _ _ hx hp => by rw [Form.ev_add, Form.ev_add, h hx hp, g hx hp]

lemma mul (h : Match e a b) (g : Match e a' b') :
    Match e (a*a') (b*b') :=
  fun _ _ _ hx hp => by rw [Form.ev_mul, Form.ev_mul, h hx hp, g hx hp]

lemma unique (h : Match e a b) (g : Match e a' b)
    (ha : a.supp ⊆ e.source) (ha' : a'.supp ⊆ e.source) :
    a = a' := by
  apply Form.ext
  intro _ p z hp
  by_cases hx : p z ∈ e.source
  · exact (h hx hp).trans (g hx hp).symm
  rw [Form.ev_zero_off hp (mt (@ha _) hx), Form.ev_zero_off hp (mt (@ha' _) hx)]

lemma mem_band (h : Match e a b) (ha : a.supp ⊆ e.source)
    {P : ℕ → ℕ → Prop} (hb : b ∈ Form.band Y P) :
    a ∈ Form.band X P := by
  intro _ p z hp
  by_cases hx : p z ∈ e.source
  · rw [h hx hp]
    exact Form.mem_band.mp hb ((e.holoAt hx).plot hp)
  rw [Form.ev_zero_off hp (mt (@ha _) hx)]
  exact Submodule.zero_mem _

lemma mem_supp (h : Match e a b) (hx : x ∈ e.source)
    (ha : x ∈ a.supp) : e x ∈ b.supp := by
  by_contra hn
  have hev : ∀ᶠ y in 𝓝 x, Form.Agree a 0 y := by
    filter_upwards [e.open_source.mem_nhds hx,
      (e.holoAt hx).continuousAt (b.closed_supp.isOpen_compl.mem_nhds hn)]
      with y hy hny
    rintro _ _ _ rfl hp
    rw [h hy hp, Form.ev_zero_off ((e.holoAt hy).plot hp) hny, Form.ev_zero]
  rcases mem_closure_iff_nhds.mp ha {y | Form.Agree a 0 y} hev with ⟨_, hy, hy'⟩
  exact hy' hy

lemma mem_supp_iff (h : Match e a b) (hx : x ∈ e.source) :
    x ∈ a.supp ↔ e x ∈ b.supp := by
  refine ⟨h.mem_supp hx, fun hb => ?_⟩
  rw [← e.left_inv hx]
  exact h.flip.mem_supp (e.map_source hx) hb

end Match

/-- When the relevant part of b's support fits in a relatively closed
subset whose preimage is closed, transport and extend by zero. -/
lemma exists_match (e : Window X Y) (b : Form Y) {K : Set X}
    (hc : IsClosed K) (hs : K ⊆ e.source)
    (h : ∀ x ∈ e.source, e x ∈ b.supp → x ∈ K) :
    ∃ a, Match e a b ∧ a.supp ⊆ K := by
  obtain ⟨a, ha, he⟩ := Raw.extension (Raw.pull e b.raw) e.open_source hc hs
    (fun _ hx => (b.regular _).pull (e.holoAt hx)) (by
      rintro _ hx hK _ p z rfl hp
      exact Form.ev_zero_off ((e.holoAt hx).plot hp) (mt (h _ hx) hK))
  exact ⟨a, match_iff.mpr he, ha⟩

lemma transport [T2Space X] (e : Window X Y)
    (hb : b.Compactly) (hs : b.supp ⊆ e.target) :
    ∃ a, Match e a b ∧ a.Compactly ∧ a.supp ⊆ e.source := by
  have hc := IsCompact.image_of_continuousOn hb (e.symm.continuousOn.mono hs)
  have hK : e.symm '' b.supp ⊆ e.source :=
    image_subset_iff.mpr fun _ hy => e.map_target (hs hy)
  obtain ⟨a, ha, h⟩ := e.exists_match b hc.isClosed hK
    (fun _ hx hy => ⟨_, hy, e.left_inv hx⟩)
  exact ⟨a, ha, .of_subset hc h, h.trans hK⟩

lemma match_patch {n} {e : Patch Y n} {a : Form (V n)} :
    Match e a b ↔ ∀ z ∈ e.source, a.ev id z = b.ev e z := by
  refine ⟨fun h z hz => h hz (plot_id z), fun h => ?_⟩
  intro _ p z hx hp
  rw [a.coord_rule hp, h _ hx]
  exact (b.rule (e.plot hx) hp.analyticAt EventuallyEq.rfl).symm

lemma match_inclusion {s : Set Y} [Nonempty s] (hs : IsOpen s) {a : Form s} :
    Match (inclusion hs) a b ↔ a = Form.pull holo_val b :=
  ⟨fun h => Form.ext fun _ _ _ hp =>
    (h trivial hp).trans (Form.ev_pull holo_val b hp).symm,
   fun h => by
    rw [h]
    exact fun _ _ _ _ hp => Form.ev_pull holo_val b hp⟩

end Window
end OAI.AlgebraicGeometry.Langlands.Betti
