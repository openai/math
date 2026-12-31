module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# An embedding criterion for wire systems

Besides endpoint and cylinder compatibilities, we need:
* a **one-sided** mapping property
* the overlap identity from each pair of inputs.

In particular, we need not check projected calculations individually.
We first recover lattice operations by strictness.
For split inclusions/projections the one-sided property implies full
mapping compatibility by additivity of length. Any arrow factors as
a split inclusion followed by a split projection.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open scoped NumberTheory.Langlands.Ac

namespace Scanner

open NumberTheory.Langlands

variable {C : Ac} [Tensor C] {S T : WireSys C}

structure Faithful (a : ∀ {X}, S.pred X → T.pred X) : Prop where
  top (X) : a (⊤ : S.pred X) = ⊤
  bot (X) : a (⊥ : S.pred X) = ⊥
  cyl (Y : C) {X} (x : S.pred X) : a (S.ten.cyl Y x) = T.ten.cyl Y (a x)
  map_lb {X Y} (f : Mor X Y) (x) : T.map f (a x) ≤ a (S.map f x)
  law {X} (x y : S.pred X) : T.len (a x ⊓ a y) = S.len (x ⊓ y)

namespace Faithful

variable {X Y : C} {a : ∀ {X}, S.pred X → T.pred X} (h : Faithful a)

include h

theorem rank (x : S.pred X) : T.len (a x) = S.len x := by simpa using h.law x x

theorem mono : Monotone (a (X := X)) := by
  intro x y l
  refine inf_eq_left.mp (T.strict.eq_of_le inf_le_left ?_)
  rw [h.law, h.rank, inf_eq_left.mpr l]

theorem meet (x y : S.pred X) : a (x ⊓ y) = a x ⊓ a y := by
  refine T.strict.eq_of_le (le_inf (h.mono inf_le_left) (h.mono inf_le_right)) ?_
  rw [h.law, h.rank]

theorem join (x y : S.pred X) : a (x ⊔ y) = a x ⊔ a y := by
  symm
  refine T.strict.eq_of_le (sup_le (h.mono le_sup_left) (h.mono le_sup_right)) ?_
  rw [h.rank]
  have t := T.len.sup_add_inf (a x) (a y)
  rw [h.rank, h.rank, h.law, ← S.len.sup_add_inf] at t
  exact (add_right_cancel t).ge

theorem pre_le (f : Mor X Y) (y) : a (S.pre f y) ≤ T.pre f (a y) :=
  (T.le_pre_map f _).trans (T.pre_mono f ((h.map_lb ..).trans (h.mono (S.map_pre_le ..))))

private theorem kernel (f : Mor X Y) (im : a (S.map f ⊤) = T.map f ⊤) :
    a (S.pre f ⊥) = T.pre f ⊥ := by
  have le := h.pre_le f ⊥
  rw [h.bot] at le
  refine T.strict.eq_of_le le (le_of_eq ?_)
  have t := T.len.add f ⊤
  rw [top_inf_eq, ← im, ← h.top X, h.rank, h.rank, S.len.add f ⊤, top_inf_eq] at t
  rw [h.rank]
  exact add_right_cancel t.symm

private theorem map_of_kernel (f : Mor X Y)
    (ker : a (S.pre f ⊥) = T.pre f ⊥) (x) :
    a (S.map f x) = T.map f (a x) := by
  symm
  refine T.strict.eq_of_le (h.map_lb f x) (le_of_eq ?_)
  have e := T.len.add f (a x)
  rw [← ker, ← h.meet, h.rank, h.rank, S.len.add f x] at e
  rw [h.rank]
  exact add_left_cancel e

omit h in
private theorem ker_split (S : WireSys C) {f : Mor X Y} {g : Mor Y X}
    (r : f ≫ₐ g = aid X) : S.pre f ⊥ = ⊥ := by
  apply bot_unique
  refine (S.pre_mono f (show ⊥ ≤ S.pre g ⊥ from bot_le)).trans ?_
  rw [← S.pre_seq, r, S.pre_aid]

omit h in
private theorem im_split (S : WireSys C) {f : Mor X Y} {g : Mor Y X}
    (r : f ≫ₐ g = aid X) : S.map g ⊤ = ⊤ := by
  apply top_unique
  refine le_trans ?_ (S.map_mono g (show S.map f ⊤ ≤ ⊤ from le_top))
  rw [← S.map_seq, r, S.map_aid]

theorem map (f : Mor X Y) (x) : a (S.map f x) = T.map f (a x) := by
  let u := bip.lift (aid X) f
  let v : Mor (bip X Y) Y := bip.snd
  have hu : u ≫ₐ bip.fst = aid X := bip.lift_fst ..
  have hv : bip.inr ≫ₐ v = aid Y := bip.inr_snd ..
  have ku : a (S.pre u ⊥) = T.pre u ⊥ := by rw [ker_split S hu, ker_split T hu, h.bot]
  have kv := h.kernel v (by rw [im_split S hv, im_split T hv, h.top])
  rw [← show u ≫ₐ v = f from bip.lift_snd ..,
    S.map_seq, h.map_of_kernel _ kv, h.map_of_kernel _ ku, ← T.map_seq]

theorem pre (f : Mor X Y) (y) : a (S.pre f y) = T.pre f (a y) := by
  refine T.strict.eq_of_le (h.pre_le f y) ?_
  have im := h.map f ⊤
  rw [h.top] at im
  rw [h.rank, T.len.pre, S.len.pre, ← h.kernel f im, ← im, ← h.meet, h.rank, h.rank]

end Faithful

theorem Faithful.exists_emb {a : ∀ {X}, S.pred X → T.pred X} (h : Faithful a) :
    ∃ f : S.Emb T, ∀ {X} (x : S.pred X), f x = a x :=
  ⟨⟨⟨a, h.top _, h.bot _, h.join, h.meet, h.map, h.pre⟩, h.cyl, h.rank⟩, fun _ => rfl⟩

end Scanner

end OAI.ArithmeticGeometry.Langlands.Viaduct
