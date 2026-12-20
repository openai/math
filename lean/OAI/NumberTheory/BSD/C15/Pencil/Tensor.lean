module

public import OAI.NumberTheory.BSD.C15.Pencil.Rect
public import OAI.NumberTheory.BSD.C15.PK.Test
import OAI.NumberTheory.BSD.Central.Point.RegularTensor

/-!
# Power kernels on rectangles

At points (even non-flat), if a shrinking multiplier acts on just one shape,
its dual kernel on the external product is the cylinder of its unary dual kernel.
In particular, if it kills a cut, then it kills rectangles with arbitrary spectators.

In the generic case, we additionally use the tensor-product vanishing criterion:
a product multiplier kills the rectangle iff one of the two unary multiplier tests
holds. (For strictly one-sided tests remember to consider vanishing of the spectator.)
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.BSD Mixed C15.PK

variable {X : Case} {S : ArithSys} (F : Bank X S)
    {s t r s' t' r' : Shape} {a b : Width} {f g : MarkVal} {u : ℚ}
    {P : S.A.Point} {q : Option Nat.Primes}

variable [SplitAPI] [TestAPI]

namespace OAI.NumberTheory.BSD.Mixed.Bank

/-! ## Compatibility of powers with the splitting -/

section Two

variable (h : s.Join t r) (h' : s'.Join t' r')
    (hs : s'.Step s (u • a)) (ht : t'.Step t (u • b))
include h h' hs ht

omit [SplitAPI] [TestAPI] in
private theorem step_prod : r'.Step r (u • (a + b)) := by
  rw [smul_add]
  exact h'.step h hs ht

theorem split_actPow (hf : (sectionsPK X.E s.z none).Sec a f)
    (hg : (sectionsPK X.E t.z none).Sec b g) (hu : 0 ≤ u) :
    (F.split s t r).fiber ∘ₒ F.actPow r' r (f * g) u =
      F.actPow s' s f u ⊗ₕ F.actPow t' t g u ∘ₒ (F.split s' t' r').fiber := by
  obtain ⟨_, hf, _⟩ := hf.okAt hu
  obtain ⟨_, hg, _⟩ := hg.okAt hu
  unfold actPow
  rw [Lit.mul_power]
  exact F.splitLaw.mul h' h hs ht hf hg

theorem split_powHom (hp : PlaceOK S P q)
    (hf : (sectionsPK X.E s.z q).Sec a f)
    (hg : (sectionsPK X.E t.z q).Sec b g) (hu : 0 ≤ u) :
    P.map (F.split s t r) ∘ₒ F.powHom P r' r (f * g) u =
      P.tensHom (F.powHom P s' s f u) (F.powHom P t' t g u) ∘ₒ
        P.map (F.split s' t' r') := by
  have L := (P.sync_map (F.split s t r)).comp
    (F.actPow_sync hp (step_prod h h' hs ht)
      ((hf.mono h.z_left).mul (hg.mono h.z_right)) hu)
  rw [F.split_actPow h h' hs ht hf.gen hg.gen hu] at L
  exact L.unique (((F.actPow_sync hp hs hf hu).tens (F.actPow_sync hp ht hg hu)).comp
    (P.sync_map (F.split s' t' r')))

theorem actPow_dmap_rect (hf : (sectionsPK X.E s.z none).Sec a f)
    (hg : (sectionsPK X.E t.z none).Sec b g) (hu : 0 ≤ u)
    (U : (F.obj s).DCut) (V : (F.obj t).DCut) :
    (F.actPow r' r (f * g) u).dmap (F.rect s t r U V) =
      F.rect s' t' r' ((F.actPow s' s f u).dmap U) ((F.actPow t' t g u).dmap V) :=
  F.dmap_rect (F.split_actPow h h' hs ht hf hg hu) ..

end Two

omit [SplitAPI] [TestAPI] in
private theorem unit_step (h : s.Valid) (u : ℚ) :
    s.Step s (u • (0 : Width)) := by
  rw [smul_zero]; exact .refl h

section Left

variable (h : s.Join t r) (h' : s'.Join t r') (hs : s'.Step s (u • a))
include h h' hs

theorem split_actPow_left (hf : (sectionsPK X.E s.z none).Sec a f) (hu : 0 ≤ u) :
    (F.split s t r).fiber ∘ₒ F.actPow r' r f u =
      F.actPow s' s f u ⊗ₕ (F.obj t).fiber.id ∘ₒ (F.split s' t r').fiber := by
  simpa only [mul_one, F.actPow_one h.right] using
    F.split_actPow h h' hs (unit_step h.right u) hf (Sections.one _) hu

theorem split_powHom_left (hp : PlaceOK S P q)
    (hf : (sectionsPK X.E s.z q).Sec a f) (hu : 0 ≤ u) :
    P.map (F.split s t r) ∘ₒ F.powHom P r' r f u =
      P.tensHom (F.powHom P s' s f u) (P.obj (F.obj t)).id ∘ₒ P.map (F.split s' t r') := by
  simpa only [mul_one, F.powHom_one P h.right] using
    F.split_powHom h h' hs (unit_step h.right u) hp hf (Sections.one _) hu

theorem actPow_dmap_rect_left (hf : (sectionsPK X.E s.z none).Sec a f) (hu : 0 ≤ u)
    (U : (F.obj s).DCut) (V : (F.obj t).DCut) :
    (F.actPow r' r f u).dmap (F.rect s t r U V) =
      F.rect s' t r' ((F.actPow s' s f u).dmap U) V := by
  rw [F.dmap_rect (F.split_actPow_left h h' hs hf hu), Hom.id_dmap]

theorem actPow_dker_left (hf : (sectionsPK X.E s.z none).Sec a f) (hu : 0 ≤ u) :
    (F.actPow r' r f u).dker =
      F.rect s t r (F.actPow s' s f u).dker ⊤ :=
  F.dker_eq_rect_left h' h (F.split_actPow_left h h' hs hf hu)

theorem powHom_dker_left (hp : PlaceOK S P q)
    (hf : (sectionsPK X.E s.z q).Sec a f) (hu : 0 ≤ u) :
    (F.powHom P r' r f u).dker =
      F.prect P s t r (F.powHom P s' s f u).dker ⊤ :=
  F.dker_eq_prect_left P h' h (F.split_powHom_left h h' hs hp hf hu)

end Left

section Right

variable (h : s.Join t r) (h' : s.Join t' r') (ht : t'.Step t (u • b))
include h h' ht

theorem actPow_dmap_rect_right (hg : (sectionsPK X.E t.z none).Sec b g) (hu : 0 ≤ u)
    (U : (F.obj s).DCut) (V : (F.obj t).DCut) :
    (F.actPow r' r g u).dmap (F.rect s t r U V) =
      F.rect s t' r' U ((F.actPow t' t g u).dmap V) := by
  rw [F.rect_comm h, F.rect_comm h']
  exact F.actPow_dmap_rect_left h.symm h'.symm ht hg hu ..

theorem actPow_dker_right (hg : (sectionsPK X.E t.z none).Sec b g) (hu : 0 ≤ u) :
    (F.actPow r' r g u).dker =
      F.rect s t r ⊤ (F.actPow t' t g u).dker := by
  rw [F.rect_comm h]
  exact F.actPow_dker_left h.symm h'.symm ht hg hu

theorem powHom_dker_right (hp : PlaceOK S P q)
    (hg : (sectionsPK X.E t.z q).Sec b g) (hu : 0 ≤ u) :
    (F.powHom P r' r g u).dker =
      F.prect P s t r ⊤ (F.powHom P t' t g u).dker := by
  rw [F.prect_comm P h]
  exact F.powHom_dker_left h.symm h'.symm ht hp hg hu

end Right

/-! ## Vanishing tests -/

theorem kill_rect_mul_iff (h : s.Join t r)
    (hf : (sectionsPK X.E s.z none).Sec a f)
    (hg : (sectionsPK X.E t.z none).Sec b g) (hu : 0 < u)
    (U : (F.obj s).DCut) (V : (F.obj t).DCut) :
    (F.gen r (F.rect s t r U V)).Kill (a + b) (f * g) u ↔
      (F.gen s U).Kill a f u ∨ (F.gen t V).Kill b g u := by
  have hs := hf.step h.left u
  have ht := hg.step h.right u
  have h' := h.step_add hs ht
  rw [F.kill_gen_iff (step_prod h h' hs ht)
        ((hf.mono h.z_left).mul (hg.mono h.z_right)) hu,
      F.kill_gen_iff hs hf hu, F.kill_gen_iff ht hg hu]
  simp only [← Hom.dmap_eq_bot, F.actPow_dmap_rect h h' hs ht hf hg hu.le, F.rect_eq_bot h']

theorem kill_prect_left_iff (hp : PlaceOK S P q) (h : s.Join t r)
    (hf : (sectionsPK X.E s.z q).Sec a f) (hu : 0 < u)
    (U : (P.obj (F.obj s)).DCut) {V : (F.obj t).DCut} (hv : V ≠ ⊥) :
    (F.test P q r (F.prect P s t r U (P.dspec (F.obj t) V))).Kill a f u ↔
      (F.test P q s U).Kill a f u := by
  have hs := hf.step h.left u
  have h' := h.step_left_add hs
  have pos : 0 < HeckeWeil.AR.len V :=
    (DCut.len_nonneg V).lt_of_ne (Ne.symm (mt HeckeWeil.AR.len_eq_zero.mp hv))
  rw [F.kill_iff hp (h.step_left h' hs) (hf.mono h.z_left) hu,
      F.kill_iff hp hs hf hu,
      F.powHom_dker_left h h' hs hp hf hu.le]
  rw [← (F.stretch_prect_dspec_right P h V).le_iff pos (x := U) (y := Hom.dker _)]
  simp only [← inf_eq_left, ← F.prect_inf P h, inf_top_eq, inf_idem]

theorem kill_rect_left_iff (h : s.Join t r)
    (hf : (sectionsPK X.E s.z none).Sec a f) (hu : 0 < u)
    (U : (F.obj s).DCut) {V : (F.obj t).DCut} (hv : V ≠ ⊥) :
    (F.gen r (F.rect s t r U V)).Kill a f u ↔ (F.gen s U).Kill a f u :=
  F.kill_prect_left_iff (placeOK_gen S) h hf hu U hv

end OAI.NumberTheory.BSD.Mixed.Bank

namespace OAI.NumberTheory.BSD.C15.PK.Test.Kill

variable {F}

theorem prect_left {U : (P.obj (F.obj s)).DCut}
    (hk : (F.test P q s U).Kill a f u)
    (hp : PlaceOK S P q) (h : s.Join t r) (V : (P.obj (F.obj t)).DCut) :
    (F.test P q r (F.prect P s t r U V)).Kill a f u := by
  have hf := hk.sec
  have hs := hf.step h.left u
  have h' := h.step_left_add hs
  rw [F.kill_iff hp (h.step_left h' hs) (hf.mono h.z_left) hk.pos,
      F.powHom_dker_left h h' hs hp hf hk.pos.le]
  exact F.prect_mono P s t r (hk.le_dker hp hs) le_top

theorem prect_right {V : (P.obj (F.obj t)).DCut}
    (hk : (F.test P q t V).Kill a f u)
    (hp : PlaceOK S P q) (h : s.Join t r) (U : (P.obj (F.obj s)).DCut) :
    (F.test P q r (F.prect P s t r U V)).Kill a f u := by
  rw [F.prect_comm P h]
  exact hk.prect_left hp h.symm U

theorem rect_left {U : (F.obj s).DCut} (hk : (F.gen s U).Kill a f u)
    (h : s.Join t r) (V : (F.obj t).DCut) :
    (F.gen r (F.rect s t r U V)).Kill a f u :=
  hk.prect_left (placeOK_gen S) h V

theorem rect_right {V : (F.obj t).DCut} (hk : (F.gen t V).Kill a f u)
    (h : s.Join t r) (U : (F.obj s).DCut) :
    (F.gen r (F.rect s t r U V)).Kill a f u :=
  hk.prect_right (placeOK_gen S) h U

end OAI.NumberTheory.BSD.C15.PK.Test.Kill
