module

public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.UFrame.BrewDist
import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-!
Changing representing films.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires Filter
open scoped Topology

namespace Slide

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {P : Pod B D}
variable {U : UFrame I}
variable {J : Type} {W : UFrame J}

local notation "Low" => U.brew fun _ => B
local notation "see" => U.pass fun _ => B

variable {X : (U.brew fun _ => B).N} {d : ℝ}

/-- Uniform equivalence on all endpoints. -/
def Seam (s : Band D) (f g : Film D X d) : Prop :=
  ∀ ε > 0, ∀ᶠ i in U.f, ∀ z : s.End, (len B.C).sbDist (f i z) (g i z) < ε

omit [Serre.Available.{0}] [Brew] [Blend] in
private lemma eventually_uniform {α β : Type*} [Nonempty β] {F : Filter α} {Q : α → β → Prop}
    (h : ∀ y : α → β, ∀ᶠ i in F, Q i (y i)) : ∀ᶠ i in F, ∀ x, Q i x := by
  classical
  filter_upwards [h (fun i ↦ Classical.epsilon fun x ↦ ¬ Q i x)] with i hi x
  exact not_not.mp (fun hx ↦ Classical.epsilon_spec (p := fun x ↦ ¬ Q i x) ⟨x,hx⟩ hi)

omit [Blend] in
lemma seam_iff {f g : Film D X d} :
    Seam a f g ↔ ∀ z : a.Ends I,
      U.bsub _ d X (fun i => f i (z i)) = U.bsub _ d X (fun i => g i (z i)) := by
  simp only [UFrame.bsub_eq_iff]
  constructor
  · intro h z
    exact tendsto_order.2 ⟨fun _ hl => Eventually.of_forall fun _ =>
      hl.trans_le (UFrame.sbDist_nonneg ..),
      fun _ hu => (h _ hu).mono fun i hi => hi (z i)⟩
  · intro h ε he
    exact eventually_uniform fun z => (h z).eventually (gt_mem_nhds he)

lemma Seam.reindex {f g : Film D X d} (h : Seam a f g) (r : W.Reindex U) :
    Seam a (X := (r.brook _).F X) (d := d) (fun j => f (r j)) (fun j => g (r j)) :=
  fun _ he => r.tendsto.eventually (h _ he)

variable [ExtensionKit.{0,0}] [U.CI] [W.CI] {Lid : Slide S a}
variable {p : Sb ((Lid.rig U).actor.W.eval d X)} {f g : Film D X d}

lemma Represents.seam (hf : Lid.Represents p f) (hg : Lid.Represents p g) :
    Seam a f g :=
  seam_iff.mpr fun z => (hf.ep z).symm.trans (hg.ep z)

lemma Represents.change (hf : Lid.Represents p f) (h : Seam a f g) : Lid.Represents p g := by
  refine ⟨fun z => (hf.ep z).trans (seam_iff.mp h z), hf.ambient.trans ?_⟩
  apply (U.bsub_eq_iff _ d ((U.tint B a.g).F X) _ _).mpr
  refine tendsto_order.2 ⟨fun _ hl => Eventually.of_forall fun _ =>
    hl.trans_le (UFrame.sbDist_nonneg ..), ?_⟩
  intro ε he
  filter_upwards [h (ε/2) (half_pos he)] with i hi
  exact lt_of_le_of_lt (le_of_tendsto
    (a.g.bsub_dist (fun _ => B) d (a.g.bconst B (see i X)) (f i) (g i))
    (a.ae.mono fun z hz => (hi ⟨z,hz⟩).le)) (half_lt_self he)

variable [B.Central]

variable {m : License B D}

omit [U.CI] [W.CI] [ExtensionKit.{0,0}] [B.Central] in
lemma Licensed.reindex
    {X : (Low).N} {d} {f : Slide.Film D X d} (hf : Slide.Licensed m f)
    (r : W.Reindex U) :
    Slide.Licensed m (X := (r.brook _).F X) (d := d) (fun j => f (r j)) := by
  obtain ⟨ε, he, hm⟩ := hf
  exact ⟨ε ∘ r, he.comp r.tendsto, r.tendsto.eventually hm⟩

lemma Valid.represents_reindex (h : Lid.Valid P) (hm : Lid.Saturated m)
    {d X} {p : Sb ((Lid.rig U).actor.W.eval d X)}
    {f} (hp : Lid.Represents p f) (hf : Slide.Licensed m f)
    (r : W.Reindex U) :
    Lid.Represents ((Lid.incl r).sub p) (fun j => f (r j)) := by
  obtain ⟨q, hq⟩ := hm.of_film _ (hf.reindex r)
  have e : (Lid.incl r).sub p = q := by
    apply (Lid.rig W).ambient.sub_injective
    rw [(h.reindex r).ambient, hp.ambient, hq.ambient]
    exact r.brook_bsub _ d ((U.tint B a.g).F X) _
  rw [e]; exact hq

lemma Valid.repr_reindex (h : Lid.Valid P) (hp : Lid.Represents p f) (r : W.Reindex U) :
    Lid.Represents ((Lid.incl r).sub p) (fun j => f (r j)) := by
  obtain ⟨_,hm⟩ := h.saturation
  obtain ⟨_,hg,lic⟩ := hm.of_cut p
  exact (h.represents_reindex hm hg lic r).change ((hg.seam hp).reindex r)

lemma Valid.repr_iff (h : Lid.Valid P) :
    Lid.Represents p f ↔ ∀ z : a.Ends I, ((Lid.rig U).ep z).sp p =
      U.bsub _ d X (fun i => f i (z i)) := by
  refine ⟨fun e => e.ep, fun he => ?_⟩
  obtain ⟨_,hm⟩ := h.saturation
  obtain ⟨_,hg,_⟩ := hm.of_cut p
  exact hg.change (seam_iff.mpr fun z => (hg.ep z).symm.trans (he z))

end Slide
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
