module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Plot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

/-!
# PP carpet on a grid

Tuples of wires represented by a subobject of a common wire.
Rank here is exact for every pen if the underlying scalar action on
the space is represented (at each wire).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

open scoped Ac
open Spike

variable {C : Ac.{0}} [Abel C] [Measured C] {P : Type} [SemilatticeSup P] [Nonempty P]
  {K : Type} [CommRing K]
variable (g : Grid C P) [Module K g.Space]

/-- A carpet respects PP rank on wire subobjects. -/
structure Physical (a : Carpet K g.Space) : Prop where
  good_iff {I : Type} [Finite I] {s : Set (I → g.Space)} :
    a.Good s ↔ ∃ (p : P) (S : Dot I (g.obj p)), s = plot (g.incl p) S
  rank {I : Type} [Finite I] {p : P} (S : Dot I (g.obj p)) :
    a.rank (plot (g.incl p) S) = rk S

namespace Physical

variable {I : Type} [Finite I]
variable {g} {p : P} {a : Carpet K g.Space} (h : g.Physical a)
include h

lemma good (S : Dot I (g.obj p)) : a.Good (plot (g.incl p) S) :=
  h.good_iff.mpr ⟨_, _, rfl⟩

lemma solo_nice (S : Sb (g.obj p)) : a.Nice (soloAt (g.incl p) S) := by
  simpa [Carpet.Nice, ← plot.solo_eq] using h.good (dotSolo S)

lemma solo_size (S : Sb (g.obj p)) : a.size (soloAt (g.incl p) S) = rk S := by
  rw [Carpet.size, ← plot.solo_eq, h.rank, rk_dotSolo]

omit [Measured C] h in
lemma solo_top (g : Grid C P) (p : P) : soloAt (g.incl p) ⊤ = g.wire p := by
  ext x
  change (∃ _, _ ∧ _) ↔ _
  simp [mem_wire]

lemma wire_nice (p) : a.Nice (g.wire p) := by
  rw [← solo_top]
  exact h.solo_nice _

lemma wire_size (p) : a.size (g.wire p) = len C (g.obj p) := by
  rw [← solo_top, h.solo_size, Sb.rk_top]

lemma actor (u : g.Actor) (hu : Function.Injective u)
    {S : AddSubgroup g.Space} (hs : a.Nice S) :
    a.Nice (S.map u.act) ∧ a.size (S.map u.act) = a.size S := by
  obtain ⟨p, T, hT⟩ := h.good_iff.mp hs
  obtain ⟨q, f, hf⟩ := u.isActor p
  have m : f.Monic := fun x y e => g.incl_injective p (hu (by rw [←hf, ←hf, e]))
  have he : solo (S.map u.act : Set g.Space) = plot (g.incl q) ((dotMap _ f).push T) := by
    rw [plot.map f (j := u.act.comp (g.incl p)) hf]
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨t, ht, e⟩ : (fun _ => y) ∈ plot (g.incl p) T := hT ▸ hy
      exact ⟨_, ht, by
        funext ⟨⟩
        change u (showAt _ _ _) = _
        rw [e]
        exact hyx⟩
    · rintro ⟨t, ht, rfl⟩
      have e : showAt (g.incl p) t ∈ solo (S : Set g.Space) := hT ▸ ⟨_, ht, rfl⟩
      exact ⟨_, e, rfl⟩
  rw [Carpet.size, Carpet.size, Carpet.Nice, he, hT, h.rank, h.rank, Sb.rk_eq,
      Length.sb_push_monic _ (dotMap_monic m)]
  exact ⟨h.good _, rfl⟩

end Physical

open Filter
namespace MakeCarpet
variable {I : Type} [Finite I] {g} {s : Set (I → g.Space)}

private def OK (s : Set (I → g.Space)) : Prop :=
  ∃ (p : P) (S : Dot I (g.obj p)), s = plot (g.incl p) S

private def tag (s : Set (I → g.Space)) : ℝ := by
  classical
  exact if h : OK s then rk h.choose_spec.choose else 0

private theorem eventual {p : P} (S : Dot I (g.obj p)) :
    ∀ᶠ q in atTop, ∃ T, plot (g.incl p) S = plot (g.incl q) T ∧ rk S = rk T := by
  filter_upwards [eventually_ge_atTop p] with q h
  exact ⟨_, (plot.map _ (g.incl_inc h) _).symm,
    ((len C).sb_push_monic (dotMap_monic (g.monic h)) _).symm⟩

private theorem OK.eventual' (h : OK s) :
    ∀ᶠ q in atTop, ∃ T, s = plot (g.incl q) T ∧ tag s = rk T := by
  simp_rw [tag, dite_eq_left h]
  filter_upwards [eventual h.choose_spec.choose] with q hq
  obtain ⟨T, hT, e⟩ := hq
  exact ⟨T, h.choose_spec.choose_spec.trans hT, e⟩

private theorem tag_plot {p : P} (S : Dot I (g.obj p)) :
    tag (plot (g.incl p) S) = rk S := by
  have h : OK (plot (g.incl p) S) := ⟨_, _, rfl⟩
  obtain ⟨q, ⟨T, hT, rT⟩, U, hU, rU⟩ := (h.eventual'.and (eventual S)).exists
  rw [rT, rU, plot.injective (g.incl_injective q) (hT.symm.trans hU)]

private theorem bund {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Finite (T i)]
    {s : (i : ι) → Set (T i → g.Space)} (h : ∀ i, OK (s i)) :
    OK (bundleSet s) ∧ tag (bundleSet s) = ∑ i, tag (s i) := by
  obtain ⟨q, hq⟩ := (eventually_all.mpr fun i => (h i).eventual').exists
  choose S hS htag using hq
  rw [funext hS, ← plot.bundle]
  exact ⟨⟨_, _, rfl⟩, by simp [tag_plot, rk_dotBundle]⟩

end MakeCarpet

open MakeCarpet

theorem exists_physical (hand : ∀ p, ∃ v : K → Mor (g.obj p) (g.obj p), Hands (g.incl p) v) :
    ∃ a : Carpet K g.Space, g.Physical a := by
  let a : Carpet K g.Space := {
    Good := OK
    rank := tag
    zero_mem := by rintro _ _ _ ⟨_, _, rfl⟩; exact plot.zero
    sub_mem := by rintro _ _ _ ⟨_, _, rfl⟩; exact plot.sub
    strict := by
      intro I _ s t hs ht hst
      obtain ⟨q, ⟨S, rfl, rS⟩, T, rfl, rT⟩ := (hs.eventual'.and ht.eventual').exists
      rw [rS, rT]
      exact rk_strictMono <| lt_of_le_of_ne ((plot.le (g.incl_injective q)).mp hst.1)
        (by rintro rfl; exact hst.2 Set.Subset.rfl)
    good_zero := by intro I _; exact ⟨Classical.ofNonempty, ⊥, plot.bot.symm⟩
    bundle := by
      intro ι _ T _ s h
      let := Fintype.ofFinite ι
      exact (bund h).1
    bundle_rank := fun h => (bund h).2
    exact_write := by
      rintro I J _ _ _ d ⟨p, S, rfl⟩
      obtain ⟨v, hv⟩ := hand p
      rw [← hv.push, ← hv.kernel (g.incl_injective p), tag_plot, tag_plot, tag_plot]
      exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, (len C).sb_push_add ..⟩ }
  exact ⟨a, ⟨Iff.rfl, tag_plot⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
