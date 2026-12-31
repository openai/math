module

public import OAI.CategoryTheory.Langlands.Skew.Action
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Projection families for Paper 1 splitting

The construction by local limit has a diagonal functor, and
produces a `Light` in the enlarged model. We keep here just the
diagonal properties we will need (in particular for passage to
generic fibers). The maximal-rank estimates work even for inputs
already in the enlarged model.

The adaptive projections `Tracks` will be available when using
Dirac components in the limit; they address the problem of how
to retract chains with nonconstant evaluated ranks.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

/-- A diagonal embedding between window categories. The intended
applications are literal diagonal embeddings into a local limit. -/
structure Diag (M N : Model) where
  F : AF M.C N.C
  exact : F.Exact
  depth (X : M.C) (t : ℝ) : F.sub (D t X) = D t (F X)
  length (X : M.C) : len N.C (F X) = len M.C X
  point : N.w.Ω → M.w.Ω
  trace (e : N.w.Ω) (X : M.C) : N.w.ev e (F X) = M.w.ev (point e) X

variable {M N : Model}

namespace Diag

variable (j : Diag M N) (e : N.w.Ω)

theorem sb {X : M.C} (S : Sb X) : (N.w.ev e).sb (j.F.sub S) =
    (M.w.ev (j.point e)).sb S :=
  ((N.w.ev e).rk_monic (j.exact.map_monic S.incl_monic)).trans (j.trace _ _)

theorem h (X : M.C) (t : ℝ) :
    (N.w.ev e).h (j.F X) t = (M.w.ev (j.point e)).h X t := by
  have hd := j.sb e (D t X)
  rw [j.depth, Length.sb_D, Length.sb_D, j.trace] at hd
  exact sub_right_inj.mp hd

theorem profile (X : M.C) (t : ℝ) :
    (N.w.ev e).profile (j.F X) t = (M.w.ev (j.point e)).profile X t := by
  simp only [Length.profile, j.h]

theorem see_sub {X : M.C} (S : Sb X) (t : ℝ) :
    see e (j.F.sub S) t = see (j.point e) S t :=
  (see_range e (j.exact.map_monic S.incl_monic) t).trans (j.profile e S.obj t)

/-- Apply the diagonal objectwise to a bundle. -/
@[instance_reducible]
def objects (X : Bundle M) : Bundle N :=
  bundle (levels (fun d => j.F (win d X)) (fun h => j.F.map (down X h))) (by
    refine Flows.form_ker ⟨?_, ?_⟩ (bulk X) ?_ ?_
    · intro d b c h k
      change j.F.map (down X k) ≫ₐ j.F.map (down X h) = j.F.map (down X (h.trans k))
      rw [← j.F.map_seq, down_seq]
    · exact fun h => j.exact.map_epic (down_epic X h)
    · intro d b h
      change (j.F.map (down X h)).ker = D d (j.F (win b X))
      rw [← j.exact.sub_ker, down_ker, j.depth]
    · exact fun d => (j.length _).trans (length_win X d))

/-- Diagonal embedding of formal bundles. -/
@[instance_reducible]
def B : AF (Bundle M) (Bundle N) where
  obj := j.objects
  map {X Y} f := assemble (fun d => j.F.map ((win d).map f)) (by
    intro d b h
    change j.F.map ((win b).map f) ≫ₐ j.F.map (down Y h) =
      j.F.map (down X h) ≫ₐ j.F.map ((win d).map f)
    rw [← j.F.map_seq, ← j.F.map_seq, natural])
  map_aid X := win_ext fun d => j.F.map_aid (win d X)
  map_seq f g := win_ext fun d => j.F.map_seq ((win d).map f) ((win d).map g)
  map_add f g := win_ext fun d => j.F.map_add ((win d).map f) ((win d).map g)

theorem win_B (X : Bundle M) (d : ℝ≥0) : win d (j.B X) = j.F (win d X) := rfl

theorem map_B {X Y : Bundle M} (f : Mor X Y) (d : ℝ≥0) :
    (win d).map (j.B.map f) = j.F.map ((win d).map f) := rfl

theorem size_B (X : Bundle M) : size e (j.B X) = size (j.point e) X := j.trace e _

end Diag

variable {X C : Bundle M}

/-- A projection whose image has pointwise maximal profile against
all window cuts. -/
structure Works (p : Mor (X ⊗ₒ C) (X ⊗ₒ C)) (cap : M.w.Ω → ℝ) : Prop where
  idem : p ≫ₐ p = p
  nonneg (e) : 0 ≤ cap e
  le (e) : cap e ≤ size e X
  profile (e : M.w.Ω) (d : ℝ≥0) (S : Sb (win d X)) (t : ℝ) (ht : 0 ≤ t) :
    see e (screen p S) t = min (see e S t) (cap e)

abbrev part (s : Set ℝ) : ℝ := (volume.restrict (Set.Ioc (0 : ℝ) 1)).real s

/-- Display of a meter and the projection estimate on the enlargement. -/
structure Light (X : Bundle M) (r : ℝ) where
  pos : 0 < r
  size_X (e : M.w.Ω) : size e X = r
  aux : Bundle M
  size_aux (e : M.w.Ω) : size e aux = 1
  slice : Set ℝ → Mor (X ⊗ₒ aux) (X ⊗ₒ aux)
  univ : slice Set.univ = aid _
  inter : ∀ s t, MeasurableSet s → MeasurableSet t →
    slice (s ∩ t) = slice s ≫ₐ slice t
  compl : ∀ s, MeasurableSet s → slice sᶜ = aid _ - slice s
  works : ∀ s, MeasurableSet s → Works (slice s) (fun _ => part s * r)

/-- Adaptive additional projections. This is useful for retracting even
cuts of nonconstant rank. -/
structure Tracks {r : ℝ} (l : Light X r) where
  select : Sb (win 1 X) → Mor (X ⊗ₒ l.aux) (X ⊗ₒ l.aux)
  works (U) : Works (select U) (fun e => (M.w.ev e).sb U)
  initial {U} {z : ℝ} (h : ∀ e, (M.w.ev e).sb U = z) :
    select U = l.slice (Set.Iic (z / r))
  nested {U V} (h : ∀ e, (M.w.ev e).sb U ≤ (M.w.ev e).sb V) :
    (select U ≫ₐ select V = select U) ∧ (select V ≫ₐ select U = select U)

theorem Works.shift {p : Mor (X ⊗ₒ C) (X ⊗ₒ C)} {cap} (h : Works p cap)
    (s : Shift M) (e : M.w.Ω) (d : ℝ≥0) (S : Sb (s.F (win d X))) (t : ℝ) (ht : 0 ≤ t) :
    see e (s.screen p S) t = min (see e S t) (cap e) :=
  s.transport e p t (fun x y => y = min x (cap e)) (fun V => h.profile e d V t ht) S

theorem see_push {Y Z : M.C} (e : M.w.Ω) {f : Mor Y Z} (hf : f.Monic) (S : Sb Y) (t : ℝ) :
    see e (f.push S) t = see e S t := by
  conv_lhs => rw [← S.range_incl, ← Mor.range_seq]
  exact see_range e (S.incl_monic.seq hf) t

variable {r : ℝ} (j : Diag M N) (l : Light (j.B X) r)

theorem Light.old (s : Set ℝ) (hs : MeasurableSet s)
    (e : N.w.Ω) (d : ℝ≥0) (S : Sb (win d X)) (t : ℝ) (ht : 0 ≤ t) :
    see e (screen (d := d) (l.slice s) (j.F.sub S)) t =
      min (see (j.point e) S t) (part s * r) := by
  rw [(l.works s hs).profile e d _ t ht, j.see_sub]

theorem Light.old_shift (s : Set ℝ) (hs : MeasurableSet s)
    (e : N.w.Ω) (d : ℝ≥0) (s₀ : Shift M) (s₁ : Shift N)
    (link : IsoA (j.F (s₀.F (win d X))) (s₁.F (win d (j.B X))))
    (S : Sb (s₀.F (win d X))) (t : ℝ) (ht : 0 ≤ t) :
    see e (s₁.screen (l.slice s) (link.hom.push (j.F.sub S))) t =
      min (see (j.point e) S t) (part s * r) := by
  rw [(l.works s hs).shift s₁ e d _ t ht, see_push e link.hom_monic, j.see_sub]

end OAI.CategoryTheory.Langlands.Skew
