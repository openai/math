module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
public import OAI.NumberTheory.Langlands.BlochKato.Square.Inside
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Concrete readings at all internal posts

Browse (integral) families after rewiring external supports into the
user lane. Obtain pointwise lattice operations on sections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Viewer

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space} {B : Surface G}
variable {A : Slots G ι S} {F : Fam B.D} [Scene F]
variable (V : Viewer A F) {P : Post G ι} {x y : F}

/-- Read integral families on internal posts. -/
def browse (P : Post G ι) (x : F) : Cut S :=
  V.eval P (user.act x)

theorem has_browse (P : Post G ι) (x) : (P.box A).Has (V.browse P x) :=
  V.has ..

private lemma browse_fixed (hx : ∀ g : Sym, g • x = x) :
    V.browse P x = V.eval P x := by
  have k : Sent user 1 x := Sent.fixed hx
  rw [browse, k.act, one_smul]

theorem browse_bot (P) : V.browse P ⊥ = (P.box A).hi := by
  rw [V.browse_fixed (fun g => (F.ren g).iso.map_bot), eval_bot]

theorem browse_free (P) : V.browse P (F.scalar 0) = (P.box A).lo := by
  rw [V.browse_fixed (fun g => smul_scalar ..), eval_free]

theorem browse_slot (P i X) : V.browse P (V.slot i X) = P.slot A i X := by
  rw [V.browse_fixed (fun g => V.smul_slot g i X), eval_slot]

private theorem browser_inf_aux (hx : Supported x) (hy : Supported y) (hp : Inside P) :
    V.browse P (x ⊓ y) = V.browse P x ⊔ V.browse P y := by
  have e : user.act (x ⊓ y) = user.act x ⊓ user.act y := by
    simpa only [user.act_prod hx hy] using
      user.act_map (hx.prod hy) (fun z => z.1 ⊓ z.2)
        (fun g => ((F.ren g).iso.map_inf x y).symm)
  unfold browse
  rw [e, V.eval_inf (hp.apart_user hx) (hp.apart_user hy)]

/-- Literal external constraint on sections. -/
theorem browse_ext (hp : Inside P) (u : S.pred Mat.one) :
    V.browse P (F.scalar 0 ⊓ V.ext.inc (OrderDual.toDual u)) =
      (P.box A).hi.tensor (Cut.place (.single 0) (user.act u)) ⊔ (P.box A).lo := by
  have hx : Supported (F.scalar 0) := ⟨∅, .empty, .of_fixed (fun g => smul_scalar ..)⟩
  have hu : Supported u := S.exists_local u
  let f := fun c : S.pred Mat.one => V.ext.inc (OrderDual.toDual c)
  have hm (g : Sym) : f (g • u) = g • f u := V.ext.inc_smul ..
  change V.browse P (_ ⊓ f u) = _
  rw [V.browser_inf_aux hx (hu.map f hm) hp, browse_free,
    sup_of_le_right (V.has_browse P (f u)).1, browse,
    user.act_map hu f hm]
  exact V.eval_ext (hp.apart_user hu)

variable (hf : F.Focused)
include hf

private lemma brSupported (ix : x ≤ F.scalar 0) : Supported x :=
  hf ((F.small_scalar 0).mono ix)

private lemma act_le_free (ix : x ≤ F.scalar 0) : user.act x ≤ F.scalar 0 := by
  obtain ⟨g,e⟩ := user.exists_act_eq (brSupported hf ix)
  rw [e, ← smul_scalar F g 0]
  exact (F.ren g).iso.monotone ix

variable (hp : Inside P)
include hp

theorem browse_sup (ix : x ≤ F.scalar 0) (iy : y ≤ F.scalar 0) :
    V.browse P (x ⊔ y) = V.browse P x ⊓ V.browse P y := by
  have hx := brSupported hf ix
  have hy := brSupported hf iy
  have e : user.act (x ⊔ y) = user.act x ⊔ user.act y := by
    simpa only [user.act_prod hx hy] using
      user.act_map (hx.prod hy) (fun z => z.1 ⊔ z.2)
        (fun g => ((F.ren g).iso.map_sup x y).symm)
  unfold browse
  rw [e]
  exact V.eval_sup (hp.apart_user hx) (hp.apart_user hy)
    (act_le_free hf ix) (act_le_free hf iy)

theorem browse_inf (ix : x ≤ F.scalar 0) (iy : y ≤ F.scalar 0) :
    V.browse P (x ⊓ y) = V.browse P x ⊔ V.browse P y :=
  V.browser_inf_aux (brSupported hf ix) (brSupported hf iy) hp

theorem browse_anti (iy : y ≤ F.scalar 0) (h : x ≤ y) :
    V.browse P y ≤ V.browse P x := by
  have e := V.browse_inf hf hp iy (h.trans iy)
  rw [inf_of_le_right h] at e
  exact sup_eq_right.mp e.symm

/-- All lengths. -/
theorem browse_ell (ix : x ≤ F.scalar 0) (iy : y ≤ F.scalar 0) :
    F.ell P.w x y = ENNReal.ofReal ((V.browse P y).gap (V.browse P x)) := by
  have hx := brSupported hf ix
  have hy := brSupported hf iy
  unfold browse
  rw [← V.ell (hp.apart_user hx) (hp.apart_user hy)
    (act_le_free hf ix) (act_le_free hf iy)]
  obtain ⟨g,a,b⟩ := user.exists_act_eq_pair hx hy
  rw [a,b,ell_smul]

variable {K : Type*} {f : K → F} {z : Cut S}

/-- All integral joins are read as joins of sections
(meets in the box). -/
theorem le_browse_iSup (hi : ∀ k, f k ≤ F.scalar 0) (hz : (P.box A).Has z) :
    z ≤ V.browse P (⨆ k, f k) ↔ ∀ k, z ≤ V.browse P (f k) := by
  refine ⟨fun h k => h.trans (V.browse_anti hf hp (iSup_le hi) (le_iSup f k)), fun h => ?_⟩
  let L := {x : F // x ≤ F.scalar 0 ∧ z ≤ V.browse P x}
  have d : Directed (· ≤ ·) (fun x : L => x.val) := by
    intro x y
    refine ⟨⟨x.val ⊔ y.val, sup_le x.property.1 y.property.1, ?_⟩, le_sup_left, le_sup_right⟩
    rw [V.browse_sup hf hp x.property.1 y.property.1]
    exact le_inf x.property.2 y.property.2
  let t := ⨆ x : L, x.val
  have it : t ≤ F.scalar 0 := iSup_le fun x => x.property.1
  have st : (⨆ k, f k) ≤ t :=
    iSup_le fun k => le_iSup (fun x : L => x.val) ⟨_, hi k, h k⟩
  refine le_trans ?_ (V.browse_anti hf hp it st)
  have b := V.browse_anti hf hp it (bot_le (a := t))
  have c : z ⊔ V.browse P t ≤ V.browse P ⊥ := sup_le (by rw [browse_bot]; exact hz.2) b
  have e : (V.browse P ⊥).gap (V.browse P t) ≤
      (V.browse P ⊥).gap (z ⊔ V.browse P t) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Cut.gap_nonneg ..)).mp
    rw [← V.browse_ell hf hp it bot_le]
    refine (F.lower P.w d ⊥).le.trans (iSup_le ?_)
    intro x
    rw [V.browse_ell hf hp x.property.1 bot_le]
    have r := V.browse_anti hf hp it (le_iSup (fun x : L => x.val) x)
    exact ENNReal.ofReal_le_ofReal (Cut.gap_anti_right (sup_le x.property.2 r) _)
  rw [Cut.gap_of_ge b, Cut.gap_of_ge c] at e
  rw [← Cut.gap_nonpos, Cut.gap_eq]
  exact sub_nonpos.mpr (by linarith only [e])

/-- All nonempty integral meets are read as meets of sections.
Use `browse_free` for empty meet (in the integral interval). -/
theorem browse_iInf_le [Nonempty K] (hi : ∀ k, f k ≤ F.scalar 0) (hz : (P.box A).Has z) :
    V.browse P (⨅ k, f k) ≤ z ↔ ∀ k, V.browse P (f k) ≤ z := by
  refine ⟨fun h k => (V.browse_anti hf hp (hi k) (iInf_le f k)).trans h, fun h => ?_⟩
  let L := {x : F // x ≤ F.scalar 0 ∧ V.browse P x ≤ z}
  have d : Directed (· ≥ ·) (fun x : L => x.val) := by
    intro x y
    refine ⟨⟨x.val ⊓ y.val, inf_le_of_left_le x.property.1, ?_⟩, inf_le_left, inf_le_right⟩
    rw [V.browse_inf hf hp x.property.1 y.property.1]
    exact sup_le x.property.2 y.property.2
  let t := ⨅ x : L, x.val
  have ts : t ≤ ⨅ k, f k :=
    le_iInf fun k => iInf_le (fun x : L => x.val) ⟨_, hi k, h k⟩
  obtain ⟨k⟩ := ‹Nonempty K›
  have i := (iInf_le f k).trans (hi k)
  have it := ts.trans i
  refine (V.browse_anti hf hp i ts).trans ?_
  have b := V.browse_anti hf hp le_rfl it
  have c : V.browse P (F.scalar 0) ≤ V.browse P t ⊓ z :=
    le_inf b (by rw [browse_free]; exact hz.1)
  have e : (V.browse P t).gap (V.browse P (F.scalar 0)) ≤
      (V.browse P t ⊓ z).gap (V.browse P (F.scalar 0)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Cut.gap_nonneg ..)).mp
    rw [← V.browse_ell hf hp le_rfl it]
    refine (F.upper P.w d (F.scalar 0)).le.trans (iSup_le ?_)
    intro x
    rw [V.browse_ell hf hp le_rfl x.property.1]
    have r := V.browse_anti hf hp x.property.1 (iInf_le (fun x : L => x.val) x)
    exact ENNReal.ofReal_le_ofReal (Cut.gap_mono_left (le_inf r x.property.2) _)
  rw [Cut.gap_of_ge b, Cut.gap_of_ge c] at e
  rw [← Cut.gap_nonpos, Cut.gap_def]
  exact sub_nonpos.mpr (by linarith only [e])

end OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
