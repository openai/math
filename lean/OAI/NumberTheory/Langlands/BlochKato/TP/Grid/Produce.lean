module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Patterns
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Wave

/-!
# Producing both waves by jaw substitution
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {X : World P S} {A : System X}

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {x y : ℕ} {d e f b : Plan P S I} {r : RowsOf I P} {g : Mesh I P}

def Space.canvas (s : Space P S) (x : ℕ) (d : Plan P S I) (g : Mesh I P) :
    Plan P S (Expand g) :=
  fun n j ↦ s.slim x j.m (d n j.i)

namespace System.OK

variable (ok : A.OK)
include ok
variable (hI : ∀ n, Finite (I n)) (h : x ≠ y) (w : RowsOf I ℝ)
include hI

omit [IsOrderedAddMonoid S] in
theorem canvas (x : ℕ) (hd : X.s.Tall d) :
    ∀ᶠ a in fresh P S, A.Screen x d (X.s.canvas x d (X.s.mesh w a)) := by
  filter_upwards [ok.setup hI x x w hd] with a ha
  exact ha _ (Eventually.of_forall fun n j ↦
    ⟨(ok.stage _).bridge_mono (ok.space.mesh_ready j).nonneg
      (.par Space.slim_par.symm) (add_nonneg (a n).pos.le (a n).pos.le),
      Space.slim_idem⟩)

include h

omit [IsOrderedAddMonoid S] in
theorem layer (d : Plan P S I) (he : X.s.Tall e) :
    ∀ᶠ a in fresh P S, ∀ p : RowsOf (Expand (X.s.mesh w a)) P,
      (∀ᶠ n in Scale.uf.f, ∀ j, ∃ ε ≤ (a n).ε + (a n).ε,
        (A.stage n).Bridge x y j.m (e n j.i) (d n j.i - mark y (p n j)) ε) →
      A.Screen x e (snip (X.s.canvas x d (X.s.mesh w a)) y p) := by
  filter_upwards [ok.setup hI x y w he] with a ha p hp
  refine ha _ (hp.mono fun n h' j ↦ ?_)
  obtain ⟨ε,le,b⟩ := h' j
  rw [snip, Space.canvas, ← Space.slim_cut h]
  exact ⟨(ok.stage _).bridge_mono (ok.space.mesh_ready j).nonneg (b.right Space.slim_par) le,
    Space.slim_idem⟩

theorem produce (hd : X.s.Tall d) (he : X.s.Tall e) (hf : X.s.Tall f)
    (hb : X.s.Tall b) (hr : X.s.Tall (snip d y r))
    (hp : ∀ᶠ n in Scale.uf.f, ∀ i, ∃ l k,
      X.s.Pattern x y (d n i) (e n i) (f n i) (b n i) (r n i) l k) :
    ∀ᶠ a in fresh P S, Nonempty (A.Wave x y d e f b r (X.s.mesh w a)) := by
  obtain ⟨l,hp⟩ := choose_rows hp
  obtain ⟨k,hp⟩ := choose_rows hp
  filter_upwards [fresh_seen hI l, fresh_seen hI k, fresh_avoid S hI r,
    ok.canvas hI w x hd, ok.layer hI h w d he, ok.layer hI h w d hf,
    ok.layer hI h w d hb, ok.layer hI h w d hr] with a hl hk hav top left right bot extra
  let vert (j : RowsOf I (Cut P S)) : RowsOf (Expand (X.s.mesh w a)) P :=
    fun n t ↦ X.s.vert (a n) t.m (j n t.i)
  have le n : (a n).ε ≤ (a n).ε + (a n).ε := le_add_of_nonneg_right (a n).pos.le
  refine ⟨h, _, vert l, vert k, top, ?_, left _ ?_, right _ ?_, bot _ ?_, extra _ ?_, ?_⟩
  · exact Eventually.of_forall fun _ _ ↦ Space.slim_par.around (by simp)
  · filter_upwards [hp] with n hp j
    rw [(hp _).left]
    exact ⟨_,le n,(ok.stage _).replace h (ok.space.mesh_ready j) (hl n _) (hp _).eff₁ _⟩
  · filter_upwards [hp] with n hp j
    rw [(hp _).right]
    exact ⟨_,le n,(ok.stage _).replace h (ok.space.mesh_ready j) (hk n _) (hp _).eff₂ _⟩
  · exact hp.mono fun n hp j ↦ ⟨_,le_rfl,(ok.stage _).replace_both
      h (ok.space.mesh_ready j) (hp _) (hl n _) (hk n _)⟩
  · exact Eventually.of_forall fun n _ ↦ ⟨0,(a n).pos.le.trans (le n),.par .refl⟩
  · exact hp.mono fun n hp j ↦
      (hp _).verts (hl n _) (hk n _) (hav n _) (ok.space.mesh_ready j)

end System.OK

namespace Gauge.RuleOn

variable {u : Gauge A}
variable (hu : u.Rule)
include hu
variable (ok : A.OK)
include ok

theorem contact (hd : X.s.Good d) (he : X.s.Tall e) (hf : X.s.Tall f)
    (hb : X.s.Tall b) (h : x ≠ y)
    (hm : ∀ᶠ n in Scale.uf.f, ∀ i, X.s.Matches x y (d n i) (e n i) (f n i) (b n i)) :
    u.halo d e ⊓ u.halo d f ≤ u.halo d b := by
  have ho := hm.mono fun _ hm i ↦ (hm i).order
  have bd : ∀ᶠ n in Scale.uf.f, b n ≤ d n :=
    ho.mono fun _ ho i ↦ (ho i).2.2.1.trans (ho i).1
  have be := ok.batch_mono hb he (ho.mono fun _ ho i ↦ (ho i).2.2.1)
  have bf := ok.batch_mono hb hf (ho.mono fun _ ho i ↦ (ho i).2.2.2)
  have ed := ok.batch_mono he hd.high (ho.mono fun _ ho i ↦ (ho i).1)

  -- View horizontally on a grid sized for b. After subtracting a section on
  -- b, we have a third representation with unary decrement the total grid.
  obtain ⟨a,⟨v⟩⟩ := (ok.produce hd.finite h (X.s.widths x b) hd.high he hf hb
    (r := 0) (by simpa [Space.Tall,snip] using hd.high)
    (hm.mono fun _ hm i ↦ (hm i).direct)).exists
  let g := X.s.net x b a
  have price : X.s.Exact x b g := ok.space.mesh_exact x hb a
  have cheap : X.s.Cheap x d g := (price.and bd).mono fun _ ⟨p,le⟩ i ↦
    (p i).le.trans (ok.space.bed.w_mono (le i) x)
  rintro z ⟨ze,zf⟩
  have zd := halo_le ed (hu.le hd) ze
  obtain ⟨t,ht,last⟩ := v.residual ok hu hd cheap (be.trans ed) price.cheap zd ze zf
  refine mem_halo.mpr ⟨t,ht,?_⟩

  -- Now view vertically on a full-size grid. All three representations
  -- become horizontal unary decrements, disjoint with prices summing to
  -- the horizontal width; so the residual is in the gauge.
  have high : X.s.Tall (snip d x (weightNet g)) :=
    (hd.high.and cheap).mono fun _ ⟨hd,le⟩ i ↦
      (hd i).cut (by simpa [weightNet,Space.pole_whole] using le i)
  obtain ⟨a',⟨v'⟩⟩ := (ok.produce hd.finite h.symm (X.s.widths y d) hd.high he hf hb high
    ((hm.and v.top.view.nets).mono fun _ ⟨hm,hg⟩ i ↦
      (hm i).reverse ok.space (hg i).whole_nonneg)).exists
  exact v'.endgame ok hu hd (ok.space.mesh_exact y hd.high a')
    (price.mono fun _ p i ↦ (Space.pole_whole _).trans (p i))
    (Submodule.sub_mem _ zd (ed (be ht)))
    (Submodule.sub_mem _ ze (w_halo (be ht)))
    (Submodule.sub_mem _ zf (w_halo (bf ht))) last

end Gauge.RuleOn

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
