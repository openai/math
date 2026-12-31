module

public import OAI.AlgebraicGeometry.Langlands.Betti.Scalar
public import OAI.AlgebraicGeometry.Langlands.Betti.Local

/-!
Pointwise agreement and locality for forms. On manifolds, agreement
is detected in any patch at that point.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {m n : ℕ} {x : X} {p : V n → X} {z : V n}

namespace Raw
variable {a b d : Raw X}

lemma agree_refl (a : Raw X) (x) : Agree a a x :=
  fun _ _ _ _ _ => rfl

lemma Agree.symm (h : Agree a b x) : Agree b a x :=
  fun _ _ _ e hp => (h e hp).symm

lemma Agree.trans (h : Agree a b x) (g : Agree b d x) : Agree a d x :=
  fun _ _ _ e hp => (h e hp).trans (g e hp)

lemma Regular.ev_congr (ha : a.Regular (p z)) {q : V n → X}
    (hp : Plot p z) (hq : p =ᶠ[𝓝 z] q) :
    a n p z = a n q z := by
  rw [ha.rule (h := id) rfl hp analyticAt_id hq.symm,
    fderiv_id, Blade.pull_id, id_eq]

lemma pull_congr {f g : X → Y} (hf : HoloAt f x) (h : f =ᶠ[𝓝 x] g)
    {a : Raw Y} (ha : a.Regular (f x)) :
    Agree (pull f a) (pull g a) x := by
  rintro _ p z rfl hp
  exact ha.ev_congr (hf.plot hp) (hp.continuousAt.eventually h)

lemma agree_pull_window {e : Window X Y} (hx : x ∈ e.source)
    {a b : Raw Y} (ha : a.Regular (e x)) (hb : b.Regular (e x)) :
    Agree (pull e a) (pull e b) x ↔ Agree a b (e x) := by
  refine ⟨fun h => ?_, fun h => h.pull (e.holoAt hx)⟩
  have he : (id : Y → Y) =ᶠ[𝓝 (e x)] e ∘ e.symm :=
    EventuallyEq.symm (e.eventually_right_inverse (e.map_source hx))
  refine (pull_congr holo_id.holoAt he ha).trans
    (Agree.trans ?_ (pull_congr holo_id.holoAt he hb).symm)
  have h' : Agree (pull e a) (pull e b) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact h
  exact h'.pull (e.holoAt_symm (e.map_source hx))

lemma agree_pull_iso {f : X → Y} (hf : IsoAt f x)
    {a b : Raw Y} (ha : a.Regular (f x)) (hb : b.Regular (f x)) :
    Agree (pull f a) (pull f b) x ↔ Agree a b (f x) := by
  have h := hf.holoAt
  refine ⟨fun g => ?_, fun g => g.pull h⟩
  obtain ⟨e, hx, he⟩ := hf
  have ge := (pull_congr h he ha).symm.trans (g.trans (pull_congr h he hb))
  rw [he.self_of_nhds] at ha hb ⊢
  exact (agree_pull_window hx ha hb).mp ge

lemma Regular.patch (ha : a.Regular (p z)) (hp : Plot p z)
    {q : Patch X m} (hx : p z ∈ q.target) :
    a n p z = Blade.pull (fderiv ℝ (q.symm ∘ p) z) (a m q (q.symm (p z))) := by
  have hh : Plot (q.symm ∘ p) z := (q.holoAt_symm hx).plot hp
  refine ha.rule (q.right_inv hx) (q.plot (q.map_target hx)) hh.analyticAt ?_
  exact EventuallyEq.symm (hp.continuousAt.eventually (q.eventually_right_inverse hx))

lemma agree_patch (ha : a.Regular x) (hb : b.Regular x)
    {q : Patch X m} (hx : x ∈ q.target) :
    Agree a b x ↔ a m q (q.symm x) = b m q (q.symm x) := by
  refine ⟨fun h => h (q.right_inv hx) (q.plot (q.map_target hx)), fun h => ?_⟩
  rintro _ p z rfl hp
  rw [ha.patch hp hx, hb.patch hp hx, h]

end Raw

namespace Form

/-- Pointwise agreement. -/
def Agree (a b : Form X) (x : X) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, p z = x → Plot p z →
    a.ev p z = b.ev p z

variable {a b a' b' : Form X}

lemma Agree.raw (h : Agree a b x) : Raw.Agree a.raw b.raw x := h

lemma agree_refl (a : Form X) (x) : Agree a a x := Raw.agree_refl a.raw x

lemma Agree.symm (h : Agree a b x) : Agree b a x := h.raw.symm

lemma Agree.trans (h : Agree a b x) (g : Agree b a' x) : Agree a a' x :=
  h.raw.trans g.raw

lemma eq_of_agree (h : ∀ x, Agree a b x) : a = b :=
  ext fun _ _ _ hp => h _ rfl hp

lemma Agree.add (h : Agree a b x) (h' : Agree a' b' x) :
    Agree (a+a') (b+b') x :=
  fun _ _ _ e hp => by rw [ev_add, ev_add, h e hp, h' e hp]

lemma Agree.sub (h : Agree a b x) (h' : Agree a' b' x) :
    Agree (a-a') (b-b') x :=
  fun _ _ _ e hp => by rw [ev_sub, ev_sub, h e hp, h' e hp]

lemma Agree.mul (h : Agree a b x) (h' : Agree a' b' x) :
    Agree (a*a') (b*b') x :=
  fun _ _ _ e hp => by rw [ev_mul, ev_mul, h e hp, h' e hp]

lemma Agree.smul (r : ℂ) (h : Agree a b x) :
    Agree (r • a) (r • b) x :=
  fun _ _ _ e hp => by rw [ev_smul, ev_smul, h e hp]

lemma Agree.paint (h : Agree a b x) (f : ℕ → ℕ → ℂ) :
    Agree (paint f a) (paint f b) x :=
  fun _ _ _ e hp => by rw [ev_paint, ev_paint, h e hp]

lemma Agree.cc (h : Agree a b x) : Agree (cc a) (cc b) x :=
  fun _ _ _ e hp => by rw [ev_cc, ev_cc, h e hp]

lemma agree_ev_eventually (hp : Plot p z)
    (h : ∀ᶠ x in 𝓝 (p z), Agree a b x) :
    a.ev p =ᶠ[𝓝 z] b.ev p := by
  filter_upwards [hp.continuousAt.eventually h, hp.eventually] with _ h' hp'
  exact h' rfl hp'

lemma agree_d (h : ∀ᶠ y in 𝓝 x, Agree a b y) :
    Agree (d a) (d b) x := by
  rintro _ _ _ rfl hp
  rw [ev_d _ hp, ev_d _ hp]
  exact Blade.δ_congr _ (agree_ev_eventually hp h)

lemma agree_c {f g : X → ℂ} (hf : PSmooth f) (hg : PSmooth g)
    (h : f x = g x) : Agree (c hf) (c hg) x :=
  fun _ _ _ e _ => by rw [ev_c, ev_c, e, h]

lemma patch (a : Form X) (hp : Plot p z)
    {q : Patch X m} (hx : p z ∈ q.target) :
    a.ev p z = Blade.pull (fderiv ℝ (q.symm ∘ p) z) (a.ev q (q.symm (p z))) :=
  (a.regular _).patch hp hx

lemma agree_patch {q : Patch X m} (hx : x ∈ q.target) :
    Agree a b x ↔ a.ev q (q.symm x) = b.ev q (q.symm x) :=
  Raw.agree_patch (a.regular _) (b.regular _) hx

lemma agree_patch' {q : Patch X m} {w} (hw : w ∈ q.source) :
    Agree a b (q w) ↔ a.ev q w = b.ev q w := by
  rw [agree_patch (q.map_source hw), q.left_inv hw]

lemma agree_coord {a b : Form (V n)} :
    Agree a b z ↔ a.ev id z = b.ev id z :=
  agree_patch' (q := Window.refl (V n)) (w := z) trivial

section Pull
variable {f : X → Y} {a b : Form Y}

lemma Agree.pull (hf : Holo f) (h : Agree a b (f x)) :
    Agree (pull hf a) (pull hf b) x := by
  rintro _ _ _ rfl hp
  rw [ev_pull _ _ hp, ev_pull _ _ hp]
  exact h rfl (hf.plot hp)

lemma agree_pull (hf : Holo f) (hi : IsoAt f x) :
    Agree (pull hf a) (pull hf b) x ↔ Agree a b (f x) := by
  refine ⟨fun h => ?_, fun h => h.pull hf⟩
  apply (Raw.agree_pull_iso hi (a.regular _) (b.regular _)).mp
  intro _ p z e hp
  have he := h e hp
  rw [ev_pull _ _ hp, ev_pull _ _ hp] at he
  exact he

lemma eq_pull (hf : Holo f) (hi : LocalIso f) :
    pull hf a = pull hf b ↔ ∀ x, Agree a b (f x) := by
  simp only [← agree_pull hf hi.isoAt]
  exact ⟨fun e x => by rw [e]; exact agree_refl _ x, eq_of_agree⟩

end Pull

lemma eq_restrict {s : Set X} (hs : IsOpen s) :
    pull (holo_val (P := fun x => x ∈ s)) a = pull holo_val b ↔
      ∀ x ∈ s, Agree a b x := by
  rw [eq_pull _ (localIso_val hs)]
  exact Subtype.forall

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
