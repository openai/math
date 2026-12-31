module

public import OAI.NumberTheory.Langlands.AddEnv.Motion
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.AFExact

/-! # Read actual reductions in the world from symbol plan -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

open Finsupp (single)

variable {I : Type} {n : I → ℝ} {R : AR n} {C : R.Stationary}
variable {P : ProtoAdd R.G} {W : World R.G}
variable {A : Stamp n P} {L : Plan C A}
variable {S : Atlas P W} {M : Game I W}

/-- Charted rows and a game; from this we can construct reduction reading. -/
structure Book (L : Plan C A) (S : Atlas P W) (M : Game I W) where
  motion : Motion S A M
  row : AF R.C W.C
  fiber : AI (row.seq W.η) R.gen
  chart (X) : S.Charts (fiber.app X) (L.core X)

namespace Book

lemma build (L : Plan C A) (h : Motion S A M) : Nonempty (Book L S M) := by
  let J : AF R.C P.B := {
    obj X := P.obj (L.core X)
    map f := ⟨_,L.arrow f⟩
    map_aid X := P.ext (R.gen.map_aid X)
    map_seq f g := P.ext (R.gen.map_seq f g)
    map_add f g := P.ext (R.gen.map_add f g)
  }
  exact ⟨⟨h,J.seq S.i,S.comp.pre J,fun X => S.charts_i (J X)⟩⟩

variable (B : Book L S M)

abbrev view (v : I) (X : R.C) (b : ℝ) :=
  lens M (single v b) (B.fiber.app X)

variable (v : I) (X : R.C) {a b : ℝ} (h : a ≤ b)

lemma chart_view (b) : S.Charts (B.view v X b) (A.t (L.core X) (single v b)) :=
  B.motion.viewed _ (B.chart X)

include h in
lemma chart_top :
    S.Charts (B.view v X b) (L.draw v (⊤ : Sb (R.win v X a b))) := by
  rw [L.draw_top v X h]; exact B.chart_view ..

lemma slice_bot :
    S.Slice (B.view v X b) (M.base v (B.row X) h) (L.draw v (⊥ : Sb (R.win v X a b))) := by
  rw [L.draw_bot]
  exact B.motion.rise_slice (Finsupp.single_le_single.mpr h) (B.chart X)

lemma iso :
    ∃ e : Sb (R.win v X a b) ≃o Set.Ici (M.base v (B.row X) h),
      ∀ z, S.Slice (B.view v X b) (e z).val (L.draw v z) := by
  have c := B.chart_top v X h
  have bot := B.slice_bot v X h
  have (z : Sb (R.win v X a b)) : ∃ U : Set.Ici (M.base v (B.row X) h),
      S.Slice (B.view v X b) U.val (L.draw v z) := by
    obtain ⟨U,s⟩ := Atlas.Slice.some_slice c ((L.aid_draw v z _).mpr le_top)
    exact ⟨⟨U,(bot.le_iff s c.bundle).mpr ((L.aid_draw ..).mpr bot_le)⟩,s⟩
  choose f hf using this
  have iff (z w) : f z ≤ f w ↔ z ≤ w :=
    ((hf z).le_iff (hf w) c.bundle).trans (L.aid_draw ..)
  have inj : Function.Injective f :=
    fun _ _ e => le_antisymm ((iff ..).mp e.le) ((iff ..).mp e.ge)
  have sur : Function.Surjective f := by
    intro U
    have full : W.η.sub U.val = ⊤ :=
      top_unique (bot.full.symm.trans_le (W.η.sub_mono U.property))
    obtain ⟨x,s⟩ := Atlas.Slice.some_symbol S (B.view v X b) c.bundle full
    obtain ⟨z,r⟩ := L.full v ((bot.le_iff s c.bundle).mp U.property) (s.intg c)
    exact ⟨z, Subtype.ext (((hf z).change_sym r).unique s c.bundle)⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj,sur⟩, iff _ _⟩,hf⟩

def read : Sb (R.win v X a b) ≃o Set.Ici (M.base v (B.row X) h) :=
  (B.iso v X h).choose

lemma slice (z : Sb (R.win v X a b)) :
    S.Slice (B.view v X b) (B.read v X h z).val (L.draw v z) :=
  (B.iso v X h).choose_spec z

lemma test (z : Sb (R.win v X a b)) (U : Sb (M.go v b (B.row X)))
    (p : ∀ w, U ≤ (B.read v X h w).val ↔ z ≤ w) :
    (B.read v X h z).val = M.base v (B.row X) h ⊔ U := by
  let T : Set.Ici (M.base v (B.row X) h) := ⟨M.base v (B.row X) h ⊔ U, Set.mem_Ici.mpr le_sup_left⟩
  refine le_antisymm ?_ (sup_le (B.read v X h z).property ((p z).mpr le_rfl))
  change B.read v X h z ≤ T
  obtain ⟨w,e⟩ := (B.read v X h).surjective T
  rw [← e, OrderIso.le_iff_le, ← p, e]
  exact le_sup_right

lemma push (Y : R.C) (f : Mor X Y) (z : Sb (R.win v X a b)) :
    (B.read v Y h ((((R.win v).map f).seg a b).push z)).val =
      M.base v (B.row Y) h ⊔ ((M.go v b).map (B.row.map f)).push (B.read v X h z).val := by
  have c : W.η.Carries (B.fiber.app X) (B.fiber.app Y) (B.row.map f) (R.gen.map f) :=
    B.fiber.natural f
  exact B.test v Y h _ _ fun w => ((B.slice v X h z).push_le (B.slice v Y h w)
    (B.chart_view ..).bundle (move_carries M _ c)).trans (L.push v f z w)

lemma change {c d} (k : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) (z : Sb (R.win v X a b)) :
    (B.read v X k (((R.win v X).ch a b c d).push z)).val =
      M.base v (B.row X) k ⊔ ((M.step v bd).app _).push (B.read v X h z).val :=
  B.test v X k _ _ fun w => ((B.slice v X h z).push_le (B.slice v X k w)
    (B.chart_view ..).bundle (B.motion.carries_rise (Finsupp.single_le_single.mpr bd) _)).trans
    (L.change v ac bd z w)

lemma volume (z : Sb (R.win v X a b)) :
    n v * rk z = W.degree (B.read v X h z).val.obj - W.degree (M.go v a (B.row X)) := by
  rw [(B.slice v X h z).degree, (B.chart_view v X a).degree, eq_sub_iff_add_eq',
    ← EReal.coe_eq_coe_iff, EReal.coe_add, P.coe_deg, P.coe_deg, L.volume, L.draw_bot]

lemma own (U : Sb (R.gen X)) :
    R.d X U = W.d (B.row X) ((B.fiber.app X).inv.push U) := by
  rw [(B.chart X).d, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push, L.d_core]

lemma specialize (U : Sb (R.gen X)) (V) (finite : R.d X U ≠ ⊥)
    (sat : W.Saturation ((B.fiber.app X).inv.push U) V) :
    (B.read v X h (R.sp v U a b)).val =
      M.base v (B.row X) h ⊔ (M.go v b).sub V := by
  have g : W.Saturation ((B.view v X b).inv.push U) ((M.go v b).sub V) :=
    B.motion.saturation _ sat
  apply B.test
  intro w
  rw [(B.slice v X h w).contains g, (B.chart_top v X h).d, ← Mor.seq_push,
    IsoA.inv_hom, Mor.aid_push, L.d_draw, L.d_draw, top_inf_eq,
    ← EReal.coe_toReal (R.d_ne_top _ _) finite, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff, add_right_inj, mul_right_inj' (R.n_pos v).ne', add_right_inj,
    ← inf_eq_right]
  exact ⟨fun e => eq_of_le_of_rk_ge inf_le_right e.ge, congrArg rk⟩

def ledger : Ledger R where
  W := W
  M := M
  row := B.row
  fiber := B.fiber
  read := B.read

lemma real (r : Regular P) : B.ledger.Real where
  coherent := S.coherent r
  valid := B.motion.toValid
  bundle X := (B.chart X).bundle
  total X := by
    change _ = (W.degree (B.row X) : EReal)
    rw [(B.chart X).degree, P.coe_deg, L.d_core]
  cut := B.own
  length v X _ _ h := B.volume v X h
  push v X Y f _ _ h := B.push v X h Y f
  change v X _ _ _ _ h := B.change v X h
  specialize v X _ _ h := B.specialize v X h

lemma clocked : B.ledger.Clocked C := by
  intro v X a b h t z
  have e := (Finsupp.single_add (a := v) (b₁ := b) (b₂ := t)).symm
  have s := B.slice v X (add_le_add_left h _) ((C.clock v X).move t z)
  rw [L.move] at s
  exact s.unique (B.motion.advance _ _ _ e (B.slice v X h z)) (B.chart_view ..).bundle

end Book

theorem realize_plan [ExRegAPI] (L : Plan C A) (r : Regular P) (sat : P.Saturated) :
    ∃ K : Ledger R, K.Real ∧ K.Clocked C := by
  obtain ⟨W,⟨S⟩⟩ := Atlas.build sat
  obtain ⟨M,h⟩ := exists_motion S A R.n_pos
  obtain ⟨B⟩ := Book.build L h
  exact ⟨_, B.real r, B.clocked⟩

end OAI.NumberTheory.Langlands.AddEnv
