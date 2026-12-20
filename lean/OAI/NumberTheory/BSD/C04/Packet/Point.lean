module
public import OAI.NumberTheory.BSD.C04.Panel.Rect
public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.Central.Point.Good
import OAI.NumberTheory.BSD.Central.Point.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Panel laws after specialization

The local test `LocalPanel.spread` ensures packets give a genuine
panel also locally, and at arbitrary good points via rigidity. Stable
cuts then specialize together with any one packet of the panel.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

namespace Panel

variable {G L M : Type*} [RankLat L]

section

variable [ValLat M] [BoundedOrder M]

/-- A homogeneity and spanning test for panel specialization.
Includes normalization for length in case the lattice isn't complete. -/
structure Spread (P : Panel L G) (f : L → M) (c : ℝ) : Prop where
  mono : Monotone f
  map_len (x) : len (f x) = c * len x
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  spans (s : Finset G) (d : G → ℝ) (h : (∑ g ∈ s, max (d g) 0) = P.width) :
    (s.sup fun g => f (P.pkt g (d g))) = ⊤

namespace Spread

variable {P : Panel L G} {f : L → M} {c : ℝ} (h : P.Spread f c)
include h

theorem len_bot : len (⊥ : M) = 0 := by rw [← h.bot, h.map_len]; simp

theorem spans_of_le (s : Finset G) (d : G → ℝ)
    (hs : P.width ≤ ∑ g ∈ s, max (d g) 0) :
    (s.sup fun g => f (P.pkt g (d g))) = ⊤ := by
  let r := P.width / ∑ g ∈ s, max (d g) 0
  have hp := P.pos.trans_le hs
  have hr : 0 ≤ r := div_nonneg P.pos.le hp.le
  have hr' : r ≤ 1 := (div_le_one hp).mpr hs
  let e := fun g => r * max (d g) 0
  have he : (∑ g ∈ s, max (e g) 0) = P.width := by
    have h0 (g) : max (e g) 0 = r * max (d g) 0 :=
      max_eq_left (mul_nonneg hr (le_max_right ..))
    simp_rw [h0]
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hp.ne'
  apply top_unique
  rw [← h.spans s e he]
  refine Finset.sup_mono_fun fun g _ => h.mono ?_
  rcases le_total (d g) 0 with hd|hd
  · simp [e, max_eq_right hd]
  · apply P.mono
    unfold e
    rw [max_eq_left hd]
    exact mul_le_of_le_one_left hd hr'

variable [Infinite G] [HeckeWeil.AR.Strict M]

theorem map_span (s : Finset G) (d : G → ℝ) :
    f (s.sup fun g => P.pkt g (d g)) = s.sup fun g => f (P.pkt g (d g)) := by
  classical
  obtain ⟨g,hg⟩ := Infinite.exists_notMem_finset s
  let t := P.width - ∑ i ∈ s, max (d i) 0
  let e := Function.update d g t
  have eg : e g = t := Function.update_self ..
  have ei i (hi : i ∈ s) : e i = d i :=
    Function.update_of_ne (by rintro rfl; contradiction) ..
  let x := P.pkt g t
  let y := s.sup fun i => P.pkt i (d i)
  let z := s.sup fun i => f (P.pkt i (d i))
  have xy : IsCompl y x := P.isCompl_span d hg
  have hz : z ≤ f y :=
    Finset.sup_le fun i hi => h.mono (Finset.le_sup (f := fun i => P.pkt i (d i)) hi)
  have xz : f x ⊔ z = ⊤ := by
    have he : P.width ≤ ∑ i ∈ insert g s, max (e i) 0 := by
      have : (∑ i ∈ s, max (e i) 0) = ∑ i ∈ s, max (d i) 0 :=
        Finset.sum_congr rfl fun i hi => by rw [ei i hi]
      rw [Finset.sum_insert hg, eg, this]
      exact sub_le_iff_le_add.mp (le_max_left t 0)
    have := h.spans_of_le _ _ he
    have h' : (s.sup fun i => f (P.pkt i (e i))) = z :=
      Finset.sup_congr rfl fun i hi => by rw [ei i hi]
    rwa [Finset.sup_insert, eg, h'] at this
  symm
  apply eq_of_len hz
  have h₁ : len (f x) + len (f y) = len (⊤ : M) := by
    rw [h.map_len, h.map_len, ← h.top, h.map_len, ← mul_add]
    rw [← len_val, xy.symm.inf_eq_bot, xy.symm.sup_eq_top, P.len_bot, zero_add]
  have h₂ := len_val (f x) z
  rw [xz] at h₂
  cash only [h₁, h₂, h.len_bot.symm.trans_le (len_mono (bot_le : ⊥ ≤ f x ⊓ z))]

/-- Specialized panel. -/
def panel (h : P.Spread f c) : Panel M G where
  width := P.width
  pos := P.pos
  pkt g d := f (P.pkt g d)
  mono g := h.mono.comp (P.mono g)
  law s d := by rw [← h.map_span, h.map_len, P.law, ← h.top, h.map_len, mul_assoc]

@[simp] theorem panel_width : h.panel.width = P.width := rfl

@[simp] theorem panel_pkt (g : G) (d : ℝ) : h.panel.pkt g d = f (P.pkt g d) := rfl

end Spread
end

namespace Spread

variable [Infinite G] [RankLat M] {P : Panel L G} {f : L → M} {c : ℝ}
    (h : P.Spread f c)

theorem stable {x} (hx : P.Stable x) : h.panel.Stable (f x) := by
  apply stable_of_le
  intro g d
  rw [panel_width, panel_pkt, h.map_len, mul_assoc, ← hx.len_inf_pkt, ← h.map_len]
  exact len_mono (le_inf (h.mono inf_le_left) (h.mono inf_le_right))

theorem map_inf_pkt {x} (hx : P.Stable x) (g : G) (d : ℝ) :
    f (x ⊓ P.pkt g d) = f x ⊓ h.panel.pkt g d := by
  apply eq_of_len_eq (le_inf (h.mono inf_le_left) (h.mono inf_le_right))
  change len _ = len (f x ⊓ h.panel.pkt g d)
  rw [h.map_len, hx.len_inf_pkt, (h.stable hx).len_inf_pkt, h.map_len, panel_width, mul_assoc]

theorem comm {H : Type*} [Infinite H] {Q : Panel L H} {c'}
    (k : Q.Spread f c') (hc : P.Comm Q) : h.panel.Comm k.panel :=
  fun g d => h.stable (hc g d)

end Spread

variable [ValLat M] [BoundedOrder M] [HeckeWeil.AR.Strict M]

omit [BoundedOrder M] in
theorem sup_iff_inf_of_homogeneous (f : L → M) (hf : Monotone f)
    {c : ℝ} (hlen : ∀ x, len (f x) = c * len x) (x y : L) :
    f (x ⊔ y) = f x ⊔ f y ↔ f (x ⊓ y) = f x ⊓ f y := by
  have he : len (f (x ⊓ y)) + len (f (x ⊔ y)) =
      len (f x ⊓ f y) + len (f x ⊔ f y) := by
    rw [len_val, hlen, hlen, hlen, hlen, ← mul_add, len_val, mul_add]
  constructor
  · intro h
    exact eq_of_len_eq (le_inf (hf inf_le_left) (hf inf_le_right))
      (by simpa [h] using he)
  · intro h
    symm
    exact eq_of_len_eq (sup_le (hf le_sup_left) (hf le_sup_right))
      (by simpa [h] using he.symm)

end Panel

open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {P : A.Point}

theorem AC.Point.Good.dspec_sup_of_places (hP : P.Good V.place)
    {B : A.Bundle} {x y : B.DCut}
    (h : ∀ (p : pr) (t : ℝ), 0 < t →
      (V.place p).dspec t B (x ⊔ y) =
        (V.place p).dspec t B x ⊔ (V.place p).dspec t B y) :
    P.dspec B (x ⊔ y) = P.dspec B x ⊔ P.dspec B y := by
  suffices P.Rigid B (ofDual x) (ofDual y) from congrArg toDual this.spec_inf
  apply hP
  intro p t ht
  let v := V.place p
  apply (v.wrapR t B).injective
  rw [map_sup]
  have e := (Panel.sup_iff_inf_of_homogeneous _
    (v.dspec_mono t B) (v.len_dspec t B) x y).mp (h p t ht)
  exact congrArg ofDual e.symm

namespace LocalPanel

variable {B : A.Bundle} {G : Type*} {a : ℝ} {y : G → ℝ → B.DCut}
    (h : LocalPanel V B a y)

theorem place_spread (p : pr) (t : ℝ) :
    h.panel.Spread ((V.place p).dspec t B) (max t 0) where
  mono := (V.place p).dspec_mono t B
  map_len := (V.place p).len_dspec t B
  bot := (V.place p).dspec_bot t B
  top := (V.place p).dspec_top t B
  spans s d hd := by
    let v := V.place p
    rcases lt_or_ge 0 t with ht|ht
    · have he := congrArg (v.dwrapR t B) (h.spread p ht s d hd)
      rw [map_finset_sup, map_top] at he
      exact he
    · have hz : (⊥ : (v.RL t B).DCut) = ⊤ := by
        apply eq_of_len_eq bot_le
        rw [← v.dspec_top t B, ← v.dspec_bot t B]
        simp [max_eq_right ht]
      exact top_unique (hz ▸ bot_le)

variable [Infinite G]

/-- Panel on the duration-`t` reduction. -/
def place (h : LocalPanel V B a y) (p : pr) (t : ℝ) :
    Panel ((V.place p).RL t B).DCut G :=
  (h.place_spread p t).panel

@[simp] theorem place_pkt (p : pr) (t : ℝ) (g : G) (d : ℝ) :
    (h.place p t).pkt g d = (V.place p).dspec t B (y g d) := rfl

@[simp] theorem place_width (p : pr) (t : ℝ) : (h.place p t).width = a := rfl

include h in
private theorem point_span (hP : P.Good V.place) (s : Finset G) (d : G → ℝ) :
    P.dspec B (s.sup fun g => y g (d g)) =
      s.sup fun g => P.dspec B (y g (d g)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty]
    exact congrArg toDual (P.spec_top B)
  | @insert g s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    apply hP.dspec_sup_of_places
    intro p t _
    have he := (h.place_spread p t).map_span (insert g s) d
    rw [Finset.sup_insert, Finset.sup_insert, ← (h.place_spread p t).map_span] at he
    exact he

theorem point_spread (hP : P.Good V.place) :
    h.panel.Spread (P.dspec B) 1 where
  mono := fun _ _ h => P.spec_mono B h
  map_len x := by simp
  bot := congrArg toDual (P.spec_top B)
  top := congrArg toDual (P.spec_bot B)
  spans s d hd := by
    have he : (s.sup fun g => y g (d g)) = ⊤ := h.panel.span hd.ge
    rw [show h.panel.pkt = y from rfl, ← h.point_span hP, he]
    exact congrArg toDual (P.spec_bot B)

/-- Panel on a good point. -/
def point (h : LocalPanel V B a y) (hP : P.Good V.place) :
    Panel (P.obj B).DCut G :=
  (h.point_spread hP).panel

@[simp] theorem point_pkt (hP : P.Good V.place) (g : G) (d : ℝ) :
    (h.point hP).pkt g d = P.dspec B (y g d) := rfl

@[simp] theorem point_width (hP : P.Good V.place) : (h.point hP).width = a := rfl

theorem point_gen (hP : A.genPoint.Good V.place) :
    h.point hP = h.panel := rfl

theorem point_stable (hP : P.Good V.place) {x} (hx : h.panel.Stable x) :
    (h.point hP).Stable (P.dspec B x) :=
  (h.point_spread hP).stable hx

theorem point_inf (hP : P.Good V.place) {x} (hx : h.panel.Stable x) (g : G) (d : ℝ) :
    P.dspec B (x ⊓ y g d) = P.dspec B x ⊓ P.dspec B (y g d) :=
  (h.point_spread hP).map_inf_pkt hx g d

variable [A.TorsionComplete]

theorem place_stable (p : pr) (t : ℝ) {x} (hx : h.panel.Stable x) :
    (h.place p t).Stable ((V.place p).dspec t B x) :=
  (h.place_spread p t).stable hx

theorem place_inf (p : pr) (t : ℝ) {x} (hx : h.panel.Stable x) (g : G) (d : ℝ) :
    (V.place p).dspec t B (x ⊓ y g d) =
      (V.place p).dspec t B x ⊓ (V.place p).dspec t B (y g d) :=
  (h.place_spread p t).map_inf_pkt hx g d

end LocalPanel

namespace PacketLaw

variable {ι : Type*} {rel : Relabel V} {R : RDiag A pr}
    {a : ι → ℝ} {y : PacketData ι R} (h : PacketLaw V rel ι R a y)

theorem comm (B : Box) (w : ℝ) {i j : ι} (hne : i ≠ j) :
    (h.panel B w i).Comm (h.panel B w j) := by
  intro g d
  apply Panel.stable_of_le
  intro g' d'
  simp only [pkt, width, h.len_pkt]
  exact h.pair B w hne.symm g g' d d'

section

variable (hP : P.Good V.place)

/-- Packet panels on good point. -/
def point (h : PacketLaw V rel ι R a y) (hP : P.Good V.place)
    (B : Box) (w : ℝ) (i : ι) : Panel (P.obj (R.slot B w)).DCut Dyad :=
  (h.law B w i).point hP

@[simp] theorem point_width (B : Box) (w : ℝ) (i : ι) :
    (h.point hP B w i).width = a i := rfl

@[simp] theorem point_pkt (B : Box) (w : ℝ) (i : ι) (g : Dyad) (d : ℝ) :
    (h.point hP B w i).pkt g d = P.dspec (R.slot B w) (y B w i g d) := rfl

theorem point_comm (B : Box) (w : ℝ) {i j : ι} (hne : i ≠ j) :
    (h.point hP B w i).Comm (h.point hP B w j) :=
  ((h.law B w i).point_spread hP).comm ((h.law B w j).point_spread hP) (h.comm B w hne)

end

theorem point_gen (hP : A.genPoint.Good V.place) :
    h.point hP = h.panel := rfl

variable (p : pr) (t : ℝ)

/-- Packet panels on reductions. -/
def place (h : PacketLaw V rel ι R a y) (p : pr) (t : ℝ)
    (B : Box) (w : ℝ) (i : ι) : Panel ((V.place p).RL t (R.slot B w)).DCut Dyad :=
  (h.law B w i).place p t

@[simp] theorem place_width (B : Box) (w : ℝ) (i : ι) :
    (h.place p t B w i).width = a i := rfl

@[simp] theorem place_pkt (B : Box) (w : ℝ) (i : ι) (g : Dyad) (d : ℝ) :
    (h.place p t B w i).pkt g d = (V.place p).dspec t (R.slot B w) (y B w i g d) := rfl

theorem place_comm [A.TorsionComplete] (B : Box) (w : ℝ) {i j : ι} (hne : i ≠ j) :
    (h.place p t B w i).Comm (h.place p t B w j) :=
  ((h.law B w i).place_spread p t).comm ((h.law B w j).place_spread p t) (h.comm B w hne)

theorem pairwise (B : Box) (w : ℝ) :
    Pairwise fun i j => (h.panel B w i).Comm (h.panel B w j) :=
  fun _ _ => h.comm B w

theorem point_pairwise (hP : P.Good V.place) (B : Box) (w : ℝ) :
    Pairwise fun i j => (h.point hP B w i).Comm (h.point hP B w j) :=
  fun _ _ => h.point_comm hP B w

theorem place_pairwise [A.TorsionComplete] (B : Box) (w : ℝ) :
    Pairwise fun i j => (h.place p t B w i).Comm (h.place p t B w j) :=
  fun _ _ => h.place_comm p t B w

variable [Finite ι]

theorem point_inf_rect (hP : P.Good V.place) {B : Box} {w : ℝ} {x}
    (hx : ∀ i, (h.panel B w i).Stable x) (g : ι → Dyad) (d : ι → ℝ) :
    P.dspec (R.slot B w) (x ⊓ Panel.rect (h.panel B w) g d) =
      P.dspec (R.slot B w) x ⊓ Panel.rect (h.point hP B w) g d := by
  apply eq_of_len_eq
  · have m : Monotone (P.dspec (R.slot B w)) := fun _ _ e => P.spec_mono _ e
    exact le_inf (m inf_le_left)
      (le_iInf fun i => m (inf_le_right.trans (Panel.rect_le _ _ _ i)))
  · have := Fintype.ofFinite ι
    rw [P.len_dspec, Panel.len_inf_rect (h.pairwise B w) hx,
      Panel.len_inf_rect (h.point_pairwise hP B w) (fun i => (h.law B w i).point_stable hP (hx i)),
      P.len_dspec]
    rfl

theorem point_rect (hP : P.Good V.place) (B : Box) (w : ℝ) (g : ι → Dyad) (d : ι → ℝ) :
    P.dspec (R.slot B w) (Panel.rect (h.panel B w) g d) =
      Panel.rect (h.point hP B w) g d := by
  have he : P.dspec (R.slot B w) ⊤ = ⊤ := congrArg toDual (P.spec_bot _)
  simpa only [he, top_inf_eq] using
    h.point_inf_rect hP (fun i => (h.panel B w i).stable_top) g d

variable [A.TorsionComplete]

theorem place_inf_rect {B : Box} {w : ℝ} {x}
    (hx : ∀ i, (h.panel B w i).Stable x) (g : ι → Dyad) (d : ι → ℝ) :
    (V.place p).dspec t (R.slot B w) (x ⊓ Panel.rect (h.panel B w) g d) =
      (V.place p).dspec t (R.slot B w) x ⊓ Panel.rect (h.place p t B w) g d := by
  apply eq_of_len_eq
  · have m := (V.place p).dspec_mono t (R.slot B w)
    exact le_inf (m inf_le_left)
      (le_iInf fun i => m (inf_le_right.trans (Panel.rect_le _ _ _ i)))
  · have := Fintype.ofFinite ι
    rw [Place.len_dspec, Panel.len_inf_rect (h.pairwise B w) hx,
      Panel.len_inf_rect (h.place_pairwise p t B w)
        (fun i => (h.law B w i).place_stable p t (hx i)), Place.len_dspec, mul_assoc]
    rfl

theorem place_rect (B : Box) (w : ℝ) (g : ι → Dyad) (d : ι → ℝ) :
    (V.place p).dspec t (R.slot B w) (Panel.rect (h.panel B w) g d) =
      Panel.rect (h.place p t B w) g d := by
  simpa only [Place.dspec_top, top_inf_eq] using
    h.place_inf_rect p t (fun i => (h.panel B w i).stable_top) g d

end PacketLaw

end OAI.NumberTheory.BSD
