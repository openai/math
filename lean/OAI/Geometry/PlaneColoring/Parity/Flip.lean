module

public import OAI.Geometry.PlaneColoring.Parity.Tests
import OAI.Geometry.PlaneColoring.Parity.AnchorNormalization
import OAI.Geometry.PlaneColoring.Parity.Records
import OAI.Geometry.PlaneColoring.Parity.Centers

/-!
# Changes of parity in Case U

An oriented flip has firm parity on the left and a sample of the opposite parity on
the right. If the right cluster also has firm parity, the flip satisfies the
isolated test.

Otherwise, further flips occur arbitrarily close to the right, with firm left parity
opposite to the parity of the first flip. Choose an ordinary flip with minimal
stamp. Closedness implies that stamps can only shrink nearby, so the minimum stamp
stays constant along these further flips.
-/

noncomputable section
namespace OAI.Geometry.PlaneColoring.Parity

open Words Set Filter _root_.Topology

def PureSide (H : Cover) (x : ℂ) (θ : ℝ) (t b : Bool) : Prop :=
  ∀ w ∈ (H.plot x).cl θ t, Stripe b w

def Flip (H : Cover) (x : ℂ) (θ : ℝ) (b : Bool) : Prop :=
  PureSide H x θ false b ∧ ¬ PureSide H x θ true b

variable {H : Cover} {x : ℂ} {θ : ℝ} {t b : Bool} {u : Word}

lemma exists_flip (hs : AllStriped H x) : ∃ θ b, Flip H x θ b := by
  obtain ⟨θ,u,hu⟩ := (H.plot x).dense.nonempty
  obtain ⟨b,hb⟩ := hs θ u hu
  have hr := (H.plot_add_one ..).mpr hu
  have hn : ¬ Stripe b (rho 1 u) := by
    simpa [show parity 1 = true from rfl] using (hb.rot 1).opposite
  obtain ⟨p,hp,_,_,left,right⟩ := exit_shot (Stripe b)
    (show θ < θ + 1 by linarith)
    ((H.plot x).mem_cl hu true) ((H.plot x).mem_cl hr false) hb hn
  exact ⟨p.α,b,left,fun h => right (h _ (hp true))⟩

lemma other_parity (hs : AllStriped H x) (h : ¬ PureSide H x θ t b) :
    ∃ u ∈ (H.plot x).cl θ t, Stripe (!b) u := by
  unfold PureSide at h
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  obtain ⟨c,hc⟩ := hs.cluster hu
  exact ⟨u,hu,by cases b <;> cases c <;> first | exact hc | exact (hn hc).elim⟩

lemma choose_shortest {α : Type*} {P : α → Prop} (Q : α → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → Q x → Q y := by
  by_cases hall : ∀ y, P y → Q y
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,fun y hy _ => hall y hy⟩
  · push Not at hall
    obtain ⟨x,hx,n⟩ := hall
    exact ⟨x,hx,fun _ _ h => (n h).elim⟩

section Successor

variable (T : Tests) [H.Good] (hx : Five H x) (hs : AllStriped H x)
include T hx hs

-- Isolated case, possibly reflective normalization.
lemma isolated_shot {p : Shot} (hp : Valid H x p)
    (hl : Firm H x p false b) (hr : Firm H x p true (!b)) :
    False := by
  by_cases count : FullStripe b (p.w false) → FullStripe (!b) (p.w true)
  · exact T.no_anchor hx hs hp ⟨hl,hr.sample hp,count⟩ (.inl hr)
  · push Not at count
    apply T.no_anchor (b := !b) hx.reflect hs.reflect hp.reflect
    · refine ⟨hr.reflect, ?_, ?_⟩
      · rw [Bool.not_not]
        exact hl.reflect.sample hp.reflect
      · intro _
        dsimp only [Shot.reflect]
        rw [Bool.not_not, fullStripe_reflect]
        exact count.1
    · rw [Bool.not_not]
      exact .inl hl.reflect

lemma flip_next (hf : Flip H x θ b) :
    ∃ᶠ β in germ θ true, Flip H x β (!b) := by
  have impure : ¬ PureSide H x θ true (!b) := by
    intro hr
    obtain ⟨u,hu,humin⟩ := choose_shortest (FullStripe b) ((H.plot x).nonempty_cl θ false)
    obtain ⟨v,hv,hvmin⟩ := choose_shortest (FullStripe (!b)) ((H.plot x).nonempty_cl θ true)
    exact isolated_shot T hx hs (valid_shot hu hv)
      (fun w hw => ⟨hf.1 w hw,humin w hw⟩)
      (fun w hw => ⟨hr w hw,hvmin w hw⟩)
  obtain ⟨u,hu,hus⟩ := other_parity hs hf.2
  unfold PureSide at impure
  push Not at impure
  obtain ⟨v,hv,hvs⟩ := impure
  intro hn
  obtain ⟨p,hp,no,left,right⟩ := exit_near (Stripe (!b)) hu hv hus hvs hn
  exact no ⟨left,fun h => right (h _ (hp true))⟩

end Successor

abbrev Stamp :=
  Set Word × (Hex → Palette × Set (Color × Color) × Set Palette)

def stamp (H : Cover) (x : ℂ) (θ : ℝ) : Stamp :=
  ((H.plot x).cl θ false ∪ (H.plot x).cl θ true, fun k => record H (tip x θ k))

lemma stamp_words_near (H : Cover) (x : ℂ) (θ : ℝ) :
    ∀ᶠ β in germ θ true, (stamp H x β).1 ⊆ (H.plot x).cl θ true :=
  ((H.plot x).eventually_cl_subset θ true).mono fun _ h => union_subset (h _) (h _)

lemma stamp_near (H : Cover) (x : ℂ) (θ : ℝ) :
    ∀ᶠ β in germ θ true, stamp H x β ≤ stamp H x θ := by
  filter_upwards [stamp_words_near H x θ,eventually_tip_le H x θ true] with β hu ht
  exact ⟨hu.trans subset_union_right,ht⟩

structure Site (H : Cover) (x : ℂ) (d : Stamp) (θ : ℝ) (b : Bool) : Prop where
  flip : Flip H x θ b
  ordinary : H.Ordinary x θ
  data : stamp H x θ = d

def Seen (H : Cover) (x : ℂ) (d : Stamp) : Prop := ∃ θ b, Site H x d θ b

section Selection

variable (T : Tests) [H.Good] (hx : Five H x) (hs : AllStriped H x)
include T hx hs

lemma exists_best : ∃ d, Minimal (Seen H x) d := by
  apply (Set.toFinite {d | Seen H x d}).exists_minimal
  obtain ⟨θ,b,hf⟩ := exists_flip hs
  obtain ⟨β,g,o⟩ := ((flip_next T hx hs hf).and_eventually
    (H.eventually_ordinary_germ x θ true)).exists
  exact ⟨stamp H x β, β, !b, ⟨g,o,rfl⟩⟩

variable {d : Stamp} (best : Minimal (Seen H x) d)
include best

lemma site_next (h : Site H x d θ b) :
    ∃ᶠ β in germ θ true, Site H x d β (!b) := by
  refine ((flip_next T hx hs h.flip).and_eventually
    ((H.eventually_ordinary_germ x θ true).and (stamp_near H x θ))).mono ?_
  rintro β ⟨hf,ho,hle⟩
  exact ⟨hf,ho,best.eq_of_le ⟨β,!b,⟨hf,ho,rfl⟩⟩ (hle.trans h.data.le)⟩

lemma site_words (h : Site H x d θ b) : (H.plot x).cl θ true = d.1 := by
  refine Subset.antisymm (by rw [← h.data]; exact subset_union_right) ?_
  obtain ⟨β,g,ge⟩ := ((site_next T hx hs best h).and_eventually
    (stamp_words_near H x θ)).exists
  exact g.data ▸ ge

lemma site_recurring (h : Site H x d θ b) : Recurring H x θ := by
  refine ⟨h.ordinary, ?_, ?_⟩
  · rw [site_words T hx hs best h, ← h.data]
    exact subset_union_left
  · intro k c hc
    apply tip_tangent
    refine (site_next T hx hs best h).mono fun β g => ?_
    exact (h.data.trans g.data.symm).le.2 k |>.1 hc

-- Pick a mate to the right, within the required gap.
lemma site_mate (h : Site H x d θ b) :
    ∃ β, Site H x d β (!b) ∧ θ < β ∧ β < θ + 1 :=
  ((site_next T hx hs best h).and_eventually
    (show ∀ᶠ β in germ θ true, θ < β ∧ β < θ + 1 from
      Ioo_mem_nhdsGT (by linarith))).exists

end Selection

-- Among all sites in our stamp choose the anchor, minimizing
-- the F count of the left sample.
lemma site_anchor {d : Stamp} (seen : Seen H x d) :
    ∃ θ b u, Site H x d θ b ∧ u ∈ (H.plot x).cl θ false ∧
      ∀ {β c v}, Site H x d β c → v ∈ (H.plot x).cl β false →
      FullStripe b u → FullStripe c v := by
  let P (p : ℝ × Bool × Word) :=
    Site H x d p.1 p.2.1 ∧ p.2.2 ∈ (H.plot x).cl p.1 false
  have hex : ∃ p, P p := by
    obtain ⟨θ,b,h⟩ := seen
    obtain ⟨u,hu⟩ := (H.plot x).nonempty_cl θ false
    exact ⟨(θ,b,u),h,hu⟩
  obtain ⟨p,⟨h,hu⟩,good⟩ := choose_shortest (fun p => FullStripe p.2.1 p.2.2) hex
  exact ⟨_,_,_,h,hu,fun {β c v} g hv => good (β,c,v) ⟨g,hv⟩⟩

/-- There is no Case U. -/
public lemma Tests.no_striped (T : Tests) [H.Good] (hx : Five H x) (hs : AllStriped H x) :
    False := by
  obtain ⟨d,best⟩ := exists_best T hx hs
  obtain ⟨θ,b,u,h,hu,humin⟩ := site_anchor best.1
  obtain ⟨β,g,gap⟩ := site_mate T hx hs best h
  obtain ⟨v,hv,hvmin⟩ := choose_shortest (FullStripe (!b)) ((H.plot x).nonempty_cl β false)

  have rh := site_recurring T hx hs best h
  have rg := site_recurring T hx hs best g
  have both := (site_words T hx hs best h).trans (site_words T hx hs best g).symm

  refine T.no_anchor (p := shot θ u v) (b := b) hx hs (valid_shot hu ?_)
    ⟨?_,g.flip.1 v hv,humin g hv⟩ (.inr ⟨shot β v u,valid_shot hv ?_,?_⟩)
  · rw [both]
    exact rg.repeat_words hv
  · exact fun w hw => ⟨h.flip.1 w hw,humin h hw⟩
  · rw [← both]
    exact rh.repeat_words hu
  · refine ⟨gap,rh,rg,?_,?_,both,?_⟩
    · exact fun w hw => ⟨g.flip.1 w hw,hvmin w hw⟩
    · rintro (_|_) <;> rfl
    · intro k
      exact congrArg (fun d => d.2 k) (h.data.trans g.data.symm)

end OAI.Geometry.PlaneColoring.Parity
