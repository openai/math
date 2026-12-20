module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Tile
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Stamp
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Cylinder
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-!
# Recognizing painted endpoints

A geometric lane is a fitting tile, multiplied by an external
coefficient cut. A pattern is a sum of such lanes with independent
external supports. The main lemma lifts the pattern as a blend,
establishing that the endpoints are painted.

The passive complementary slots may be empty. Instead of assuming
an evaluation law on no slots, we evaluate passive factors through
their cylinder lift.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Cut Ends

@[expose] public noncomputable section

/-- Attach external coefficient. -/
def Ends.withCut {G : Sheet} [G.Tensor] [G.Rectangle] (e : Ends G.Cut) (u : G.Cut) : Ends G.Cut :=
  e.map (· * u)

namespace Gallery

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)
variable {C D R Λ : Type} [Fintype C] [Fintype D] [Fintype R] [Nonempty R] [Fintype Λ]
  {a : D ↪ C} {y : Φ.Link} {p : Λ → R × Bool ≃ D} {w : Λ → ℝ}

/-- One fitting lane. -/
structure Patch (l : R × Bool ↪ C) (y : Φ.Link) (u : s.N.Cut) (e : Ends G.Cut) : Prop where
  le : u ≤ y.src.full
  fit : ∃ b : Bag C, b.Fits l ∧ e = (g.tile b).withCut (y.cut u)

/-- Family of geometric lanes. -/
structure Layout (l : Λ → R × Bool ↪ C) (y : Φ.Link)
    (w : Λ → ℝ) (u : Λ → s.N.Cut) (v : Λ → Ends G.Cut) : Prop where
  patch (i) : g.Patch (l i) y (u i) (v i)
  indep : Finset.univ.SupIndep u
  mass (i) : (v i).mass = w i

/-- Geometric certificate, forgetting individual lanes. -/
def Pattern (l : Λ → R × Bool ↪ C) (y : Φ.Link) (w : Λ → ℝ) (e : Ends G.Cut) : Prop :=
  ∃ u v, g.Layout l y w u v ∧ mix v = e

end Gallery

end -- exposed

namespace Root

variable {s : Kit} {C : Type} [Fintype C] (r : Root s) {Y : s.N.Ob}

private theorem ext_eval {u : s.N.Cut} (hu : u ≤ Y.full) (c : Ctx (r.geo.P.repeat C)) :
    (r.ext C Y u).eval c =
      (c.core s * (Finset.univ.ten fun _ : C => r.Cf).full) * u := by
  rw [ext, Term.eval_extCut, letter_def, inf_eq_left.mpr (mul_le_full le_rfl hu), mul_assoc]

private theorem ext_indep {Λ : Type} [Fintype Λ] {u : Λ → s.N.Cut}
    (h : Finset.univ.SupIndep u) (hu : ∀ i, u i ≤ Y.full) :
    Finset.univ.SupIndep (fun i => r.ext C Y (u i)) := by
  apply h.map_below _ (Finset.sup_le fun i _ => hu i)
  · exact Term.ext fun c => by rw [ext_eval _ bot_le, mul_bot_cut]; rfl
  · intro x y hx hy
    exact Term.ext fun c => by
      rw [ext_eval _ (sup_le hx hy), Term.eval_sup, ext_eval _ hx, ext_eval _ hy, mul_sup_cut]
  · intro x y hx hy
    exact Term.ext fun c => by
      rw [ext_eval _ (inf_le_of_left_le hx), Term.eval_inf, ext_eval _ hx, ext_eval _ hy,
        mul_inf_cut (mul_le_full (c.core_le s) le_rfl) hx hy]

private theorem coeff_monotone : Monotone (r.coeff (C := C) Y) := by
  intro x y h c
  simp only [coeff, amp, Term.eval_cast, Term.eval_amp]
  exact mul_le_mul_left (h c) _

end Root

namespace Gallery
attribute [local instance_reducible] Scale.raw Map.Splits.one

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)
variable {C D R Λ : Type} [Fintype C] [Fintype D] [Fintype R] [Nonempty R] [Fintype Λ]
  {a : D ↪ C} {y : Φ.Link} {p : Λ → R × Bool ≃ D} {w : Λ → ℝ}
variable {J : Type} [Fintype J]

public theorem eval_ext [Nonempty C] {u} (hu : u ≤ y.src.full) :
    g.eval y (g.d.r.ext C y.src u) = (g.base C).full * y.cut u := by
  rw [base, letter_def, mul_one]; exact g.natural.eval_ext C y hu

private theorem eval_coeff [Nonempty C] (y : Φ.Link) (t : g.Tpl C 1) :
    g.eval y (g.d.r.coeff y.src t) = g.eval 1 t * y.tgt.full :=
  g.natural.eval_coeff y t

/-- Attach a coefficient cut to a template. -/
private noncomputable def attach (y : Φ.Link) (u : s.N.Cut) (t : g.Tpl J 1) : g.Tpl J y :=
  g.d.r.coeff y.src t ⊓ g.d.r.ext J y.src u

private theorem attach_mono (y : Φ.Link) (u : s.N.Cut) :
    Monotone (g.attach (J := J) y u) :=
  fun _ _ h => inf_le_inf (g.d.r.coeff_monotone h) le_rfl

private theorem cyl_attach (k : J ↪ C) {u} (hu : u ≤ y.src.full) (t : g.Tpl J 1) :
    g.d.r.cyl k (g.attach y u t) = g.attach y u (g.d.r.cyl k t) := by
  rw [attach, attach, Root.cyl_inf, Root.cyl_coeff, g.d.r.cyl_ext k hu]

variable [Nonempty C] [G.PureRects]

private theorem eval_attach {u} (hu : u ≤ y.src.full) (t : g.Tpl C 1) :
    g.eval y (g.attach y u t) = g.eval 1 t * y.cut u := by
  rw [attach, g.eval_inf, g.eval_coeff, g.eval_ext hu]
  exact exchange (g.eval_le ..) (y.cut_le_full u)

private theorem eval_pair_attach {I : Type} [Fintype I] [Nonempty I] (e : I ⊕ J ≃ C)
    {u} (hu : u ≤ y.src.full)
    (t : g.Tpl I 1) (v : g.Tpl J 1)
    {V : G.Cut} (hV : V ≤ (g.base J).full) :
    let l := Function.Embedding.inl.trans e.toEmbedding
    let r := Function.Embedding.inr.trans e.toEmbedding
    g.eval 1 (g.d.r.cyl r v) = g.S.M.bloat r 1 V →
      g.eval y (g.d.r.pair l r t (g.attach y u v)) =
        (g.S.M.peel e 1 1).comap (g.eval 1 t * V) * y.cut u := by
  intro l r hv
  rw [Root.pair, g.cyl_attach r hu, g.eval_inf, g.eval_coeff, g.eval_attach hu,
    mul_inf_mul_cut (g.eval_le ..) (g.eval_le ..) le_rfl (y.cut_le_full u),
    inf_eq_right.mpr (y.cut_le_full u), hv, g.eval_cyl]
  have eq := comap_peel_pair e (g.eval_le 1 t) hV
  simp only [full_one, mul_one] at eq
  rw [eq]
  rfl

open Arr in
private theorem ends_tile_attach {I : Type} [Fintype I] [Nonempty I] (e : I ⊕ J ≃ C)
    {u} (hu : u ≤ y.src.full) (t : Ends (g.Tpl I 1)) (c : Bag J) :
    g.ends y (g.d.r.tile e t ((g.stamp c).map (g.attach y u))) =
      ((g.ends 1 t).peel (g.tile c) g.S.M e 1 1).withCut (y.cut u) := by
  have hs := g.cyl_stamp (Function.Embedding.inr.trans e.toEmbedding) c
  have hl (t) := g.eval_pair_attach e hu t (g.stamp c).lo
    (g.valid_tile c).lo (congrArg Ends.lo hs)
  have hh (t) := g.eval_pair_attach e hu t (g.stamp c).hi
    (g.valid_tile c).hi (congrArg Ends.hi hs)
  refine Ends.ext ?_ (hh t.hi)
  rw [ends_lo, Root.tile, box_lo, map_hi, map_lo, g.eval_sup, hh, hl, ← sup_mul_cut,
    ← (iso_peel ..).epi.comap_sup]
  rfl

variable [Nonempty D] [s.Law] [G.Ranked]

private theorem lift_patch (a : D ↪ C) (q : R × Bool ≃ D)
    {u e} (h : g.Patch (q.toEmbedding.trans a) y u e) :
    ∃ v : Ends (g.Tpl C y), g.d.Lane a q e.mass v ∧
      g.ends y v = e ∧ v.hi ≤ g.d.r.ext C y.src u := by
  obtain ⟨b,hb,rfl⟩ := h.fit
  let k := q.toEmbedding.trans a
  obtain ⟨c,rfl⟩ := hb.peel
  let t := (g.stamp c).map (g.attach y u)
  let v := g.d.r.tile (Rest.split k) (g.d.joint R).ends t
  rw [g.tile_join, ← g.joint_eq_tile, joint, ← g.ends_tile_attach _ h.le]
  refine ⟨v, ⟨(g.mass_ends a y v).symm, ?_⟩, rfl, ?_⟩
  · exact ⟨Rest k, inferInstance, Rest.split k, t, fun _ => rfl,
      g.attach_mono y u (g.stamp_le c), rfl⟩
  · unfold v t; rw [Root.tile, box_hi, map_hi, Root.pair, g.cyl_attach _ h.le]
    exact inf_le_of_right_le inf_le_right

public section
variable {g}

theorem Layout.lift {u v}
    (h : g.Layout (fun i => (p i).toEmbedding.trans a) y w u v) :
    ∃ t : Λ → Ends (g.Tpl C y), g.d.Blend a p w t ∧ ∀ i, g.ends y (t i) = v i := by
  choose t hl he hle using fun i => g.lift_patch a (p i) (h.patch i)
  refine ⟨t, ⟨?_, ?_⟩, he⟩
  · intro i; rw [← h.mass]; exact hl i
  · exact (g.d.r.ext_indep h.indep fun i => (h.patch i).le).mono fun i _ => hle i

theorem Pattern.paint {e}
    (h : g.Pattern (fun i => (p i).toEmbedding.trans a) y w e) :
    g.Paint a y p w e := by
  obtain ⟨u,v,h,rfl⟩ := h
  obtain ⟨t, ht, he⟩ := h.lift
  exact ⟨t, ht, by rw [g.ends_mix, funext he]⟩

end
end Gallery

end OAI.NumberTheory.BSD.RADCOM.C10
