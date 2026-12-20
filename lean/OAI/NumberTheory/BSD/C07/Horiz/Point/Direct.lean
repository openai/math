module

public import OAI.NumberTheory.BSD.C07.Horiz.Point.API
public import OAI.NumberTheory.BSD.C07.Horiz.WallAPI
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C07.Horiz.Point.Shortening
import OAI.NumberTheory.BSD.C07.Horiz.Point.Pencil
import OAI.NumberTheory.BSD.C07.Horiz.Point.Column
import OAI.NumberTheory.BSD.C07.Horiz.Point.Binary
import OAI.NumberTheory.BSD.C07.Horiz.Action
import OAI.NumberTheory.BSD.C07.Horiz.WallRow
import OAI.NumberTheory.BSD.Central.Point.RegularTensor
import OAI.NumberTheory.BSD.Central.Point.Flat
import OAI.NumberTheory.BSD.C14.Dual.TensorFlat
import OAI.NumberTheory.BSD.C14.Tape.DMap
import OAI.NumberTheory.BSD.C14.Box.Point
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.FMat.Det
import OAI.NumberTheory.BSD.C04.Indep

noncomputable section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen ComplexOrder

namespace OAI.NumberTheory.BSD.Horiz.Binary
open AC Function FMat Lit

/-! ## Generic wall API

For readability, we abbreviate `O` for the bundle, `w` the
packet, and `sh` the shortening map, at widths on the binary
scope `J` (axes `x` and `y`). `split` identifies a diagonal
such bundle with a tensor, y first.
-/

lemma wx : WallRow J .E x.row := WallRow.axis hx
lemma wy : WallRow J .E y.row := WallRow.axis hy
lemma wd : WallRow J .E δ := by
  obtain ⟨_,h,e⟩ := changedRow; exact e ▸ wx.vecMul h

lemma valid_row {v} (hv : WallRow J .E v) (b : ℚ) :
    Valid J (b • outer v) :=
  ⟨hJ, hv.smul hJ.allDiv b⟩

section
variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)

abbrev O := obj C E J

abbrev sh (U V : Width) := shorten C E J U V .E
abbrev w (U : Width) := wall C E J U .E

abbrev act := (plain C E J).act

def rect (U : Width) (g : Dyad) (b d : ℚ) :=
  w C E U x.row g b ⊓ w C E U y.row g d

variable [PlainAPI] [UnaryAPI]

def split (a c : ℚ) :
    O C E (W a c 0) ≅ᵦ Z C c ⊗ᵦ Z C a :=
  (split₂Iso C E (parts a c)).trans
    ((unaryIso C E (unary_sq rfl c)).tens (unaryIso C E (unary_sq rfl a)))

/-- Repackage the generic wall API we will use at a Point. -/
structure Bridge : Prop where
  integral {U V v} {b : ℚ} (h : Step J U V (b • outer v))
      (hv : WallRow J .E v) (g : Dyad) (hb : 0 ≤ b) :
    (O C E U).Integral
      (C.tw ((b : ℝ) • logSlack E) (O C E V)) (sh C E U V v g b)
  mono {U V v} {b : ℚ} (h : Step J U V (b • outer v))
      (hv : WallRow J .E v) (g : Dyad) (hb : 0 ≤ b) :
    Injective (sh C E U V v g b)
  act_sh {U V} {b : ℚ} (h : Step J U V (b • x.sq))
      (g : Dyad) (hb : 0 ≤ b)
      {D s} (hD : Valid J D) (hs : s ∈ marks E D) :
    (act C E V (V+D) s).fiber ∘ₒ sh C E U V x.row g b =
    sh C E (U+D) (V+D) x.row g b ∘ₒ (act C E U (U+D) s).fiber

  sh_wall {U V v} {b : ℚ} (h : Step J U V (b • outer v))
      (hv : WallRow J .E v) (g : Dyad) (hb : 0 ≤ b)
      {v' d} (hv' : WallRow J .E v') (i : Dyad) (hd : 0 ≤ d) :
    (sh C E U V v g b).dmap (w C E V v' i d) ≤ w C E U v' i d
  triangle {U} {b d l : ℚ} (i : Dyad) (hb : 0 ≤ b) (hd : 0 ≤ d)
      (hl : b + d ≤ l) (h : Valid J U)
      (hp : Pos J (U - b • x.sq - d • y.sq)) :
    rect C E U i b d ≤ w C E U δ 0 l

  split_sh {a a' b : ℚ} (ha : a' - a = b) (c : ℚ) (g : Dyad) (hb : 0 ≤ b) :
    (split C E a' c).hom.fiber ∘ₒ sh C E (W a c 0) (W a' c 0) x.row g b =
    (Z C c).fiber.id ⊗ₕ Zshorten C E x a a' g ∘ₒ (split C E a c).hom.fiber
  split_rect (a c : ℚ) (i : Dyad) {b d : ℚ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (split C E a c).hom.fiber.dmap (pkt C E c i d ⊗ᵈ pkt C E a i b) =
      rect C E (W a c 0) i b d

  change_sh {M : Width} (he : M.vecMul δ = x.row)
      {U V U' V'} (hU : Changed J J U U' M) (hV : Changed J J V V' M)
      {b : ℚ} (h : Step J U V (b • outer δ)) (g : Dyad) (hb : 0 ≤ b) :
    (changeIso C E hV).hom.fiber ∘ₒ sh C E U V δ g b =
    sh C E U' V' x.row g b ∘ₒ (changeIso C E hU).hom.fiber
  change_wall {M : Width} (he : M.vecMul δ = x.row)
      {V V'} (hV : Changed J J V V' M)
      (i : Dyad) {l : ℚ} (hl : 0 ≤ l) :
    (changeIso C E hV).hom.fiber.dmap (w C E V' x.row i l) =
      w C E V δ i l

end

end OAI.NumberTheory.BSD.Horiz.Binary

namespace OAI.NumberTheory.BSD.Horiz.Binary
open AC Function FMat

variable (S : ArithSys) (E : Geo) (P : S.A.Point)

/-! ## X packets

We work after specialization (generic or special):
`ps` for the shortening map, `j` for the packet (specialization
of w), `aop` marker action.
-/

abbrev ps (U V : Width) (v) (g : Dyad) (b : ℚ) :=
  P.rhom _ _ (sh S.coord E U V v g b)

abbrev j (U : Width) (v) (g : Dyad) (b : ℚ) :=
  P.dspec _ (w S.coord E U v g b)

abbrev aop (U V : Width) (t : MarkVal) :=
  P.map (act S.coord E U V t)

structure Setup [PlainAPI] [UnaryAPI] : Prop where
  good : P.Good (fun p : goodPrimes E => S.place p)
  generic : Bridge S.coord E

theorem iso_dmap_dker {C : Stage} {X X' Y Y' : C.Obj}
    {f : X ⟶ₒ Y} {g : X' ⟶ₒ Y'} (e : X ≅ₒ X') (i : Y ≅ₒ Y')
    (h : i.hom ∘ₒ f = g ∘ₒ e.hom) :
    i.hom.dmap g.dker = f.dker :=
  dmap_dker_eq h e.surjective i.injective

section

variable {U V D : Width} {v : MarkRow} {b d : ℚ}

lemma nn (v : MarkRow) (hb : 0 ≤ b) : 0 ≤ b • outer v := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_nonneg (Rat.cast_nonneg.mpr hb) (outer_nonneg v)

lemma sub_of_step (h : Step J U V D) : V - D = U := by rw [← h.add_eq, add_sub_cancel_right]

lemma add_of_diag {a c} (h : Step J (W a c 0) V (b • x.sq)) :
    V = W (a+b) c 0 := by
  rw [← h.add_eq]
  unfold W
  rw [add_smul]
  abel

lemma validX (d : ℚ) : Valid J (d • x.sq) := valid_row wx d

lemma sub_pos_mono (h : Pos J (V - b • x.sq)) (hle : d ≤ b) :
    Pos J (V - d • x.sq) := by
  convert h.add_nonneg (validX (b-d)) (nn _ (sub_nonneg.mpr hle)) using 1
  rw [sub_smul]
  abel

lemma pos_of_sub (h : Pos J (V - b • x.sq)) (hb : 0 ≤ b) : Pos J V := by
  simpa using sub_pos_mono h hb

lemma Bridge.len_w {A : AC} [A.Tensor] [PlainAPI] [UnaryAPI]
    {C : A.Coord ⊤} {E : Geo} (B : Bridge C E)
    (h : Step J U V (b • outer v)) (hu : Pos J U)
    (hv : WallRow J .E v) (g : Dyad) (hb : 0 ≤ b) :
    len (w C E V v g b) = (V.det J).re - (U.det J).re := by
  rw [← (plainLaws C E).rank hu, ← (plainLaws C E).rank (h.pos hu (nn v hb)),
      w, wall_eq_dker _ _ (sub_of_step h), DCut.len_def]
  change _ - len ((sh C E U V v g b).map ⊤) = _
  rw [Hom.len_map_of_injective (B.mono h hv g hb)]
  rfl

lemma diff_det (h : Step J U V (b • x.sq)) (d : ℚ) :
    V.det J - (V - d • x.sq).det J =
      U.det J - (U - d • x.sq).det J := by
  rw [← h.add_eq, add_sub_assoc, ← sub_smul, sub_eq_add_neg U, ← neg_smul,
      Axis.sq, det_add_smul_outer, det_add_smul_outer, det_add_smul_outer, sub_smul, neg_smul]
  abel

theorem by_pencils [MarkAPI] (E : Geo) (p : Width → Prop)
    (base : ∀ q : ℚ, 0 < q → p (W q q 0))
    (move : ∀ T, Pos J T → ∀ D, Valid J D → 0 ≤ D →
      ∀ s ∈ marks E D, ∀ t ∈ marks E D, NoBase s t → p (T+D) → p T)
    (hU : Pos J U) :
    p U := by
  refine by_squares p base ?_ hU
  intro T hT _ v hv a ha
  obtain ⟨s,hs,t,ht,h⟩ := exists_row_pencil E hv.1 ha
  exact move T hT _ ((Valid.mk hJ hv.outer).smul _) (nn v ha.le) s hs t ht h

end

lemma len_dker_sup {C : Stage} {X Y : C.Obj} (f : X ⟶ₒ Y) (y : Y.DCut) :
    len (f.dker ⊔ y) = len f.dker + len (f.dmap y) := by
  conv_rhs => rw [← sup_bot_eq (a := f.dmap y), sup_comm,
    ← (Hom.dmap_eq_bot ..).mpr (le_refl f.dker), ← Hom.dmap_sup]
  rw [Hom.len_dmap, gap_eq, inf_of_le_right le_sup_left, add_sub_cancel]

namespace Setup

variable {S E P} [PlainAPI] [UnaryAPI] (B : Setup S E P)
  {U V D : Width} {b d : ℚ}

section
include B

theorem sync {v} (h : Step J U V (b • outer v))
    (hv : WallRow J .E v) (g : Dyad) (hb : 0 ≤ b) :
    P.Sync _ _ (sh S.coord E U V v g b) (ps S E P U V v g b) := by
  refine (regular_tw S P B.good ?_ (B.generic.integral h hv g hb)).sync
  intro p h w hw
  simp [logSlack_good h hw]

theorem sq (h : Step J U V (b • x.sq)) (g : Dyad) (hb : 0 ≤ b)
    (hD : Valid J D) {s} (hs : s ∈ marks E D) :
    aop S E P V (V+D) s ∘ₒ ps S E P U V x.row g b =
    ps S E P (U+D) (V+D) x.row g b ∘ₒ aop S E P U (U+D) s := by
  unfold aop
  rw [← ((P.sync_map _).comp (B.sync h wx g hb)).rhom_eq,
      ← ((B.sync (h.shift hD) wx g hb).comp (P.sync_map _)).rhom_eq,
      B.generic.act_sh h g hb hD hs]

end

omit [PlainAPI] [UnaryAPI] in
theorem step_diag {a a' c b : ℚ} (e : a' - a = b) :
    Step J (W a c 0) (W a' c 0) (b • x.sq) :=
  ⟨valid .., valid .., by rw [← e, sub_smul]; simp [W]⟩

include B in
theorem len_j_eq (h : Step J U V (b • x.sq)) (hr : Pos J (U - d • x.sq))
    (i : Dyad) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    len (j S E P V x.row i d) = len (j S E P U x.row i d) := by
  have hr' := (h.shift_sub (validX d)).pos hr (nn _ hb)
  unfold j
  rw [P.len_dspec, P.len_dspec,
      B.generic.len_w (h.tgt.step_sub (validX d)) hr' wx _ hd,
      B.generic.len_w (h.src.step_sub (validX d)) hr wx _ hd,
      ← Complex.sub_re, ← Complex.sub_re, diff_det h]

variable [TorsAPI]

/-! ### Diagonal width

X shortening is Z shortening on the right tensor factor. It is injective,
and its dual map thus has kernel `j` (by specialization). Here we need
only rational-depth shortening.
The `j` cuts are thus cylinders, and so also transported onto their
counterparts under dual shortening at *different* labels (along same x).
-/
section Split

abbrev splitP (S : ArithSys) (E : Geo) (P : S.A.Point) (a c : ℚ) :=
  (P.mapIso (split S.coord E a c)).trans (P.tensIso _ _)

include B

theorem splitP_sh {a a' : ℚ} (e : a' - a = b) (c : ℚ) (g : Dyad) (hb : 0 ≤ b) :
    (splitP S E P a' c).hom ∘ₒ ps S E P (W a c 0) (W a' c 0) x.row g b =
    (P.obj (Z S.coord c)).id ⊗ₕ Zsh S E P x a a' g ∘ₒ (splitP S E P a c).hom := by
  have h := sync_Zsh S E P (z := x) rfl B.good (sub_nonneg.mp (e ▸ hb)) g
  simp only [splitP, Iso.trans_hom, Point.mapIso_hom]
  rw [← Hom.assoc ((P.obj _).id ⊗ₕ _), ← P.tensIso_tensHom, Hom.assoc, Hom.assoc,
      ← ((P.sync_map _).comp (B.sync (step_diag e) wx g hb)).rhom_eq,
      ← (((P.sync_id _).tens h).comp (P.sync_map _)).rhom_eq,
      B.generic.split_sh e c g hb]

variable [ZshortAPI]

theorem diag_mono {a a' : ℚ} (e : a' - a = b) (c : ℚ) (g : Dyad) (hb : 0 ≤ b) :
    Injective (ps S E P (W a c 0) (W a' c 0) x.row g b) := by
  suffices Injective ((splitP S E P a' c).hom ∘ₒ ps S E P (W a c 0) (W a' c 0) x.row g b) from
    fun _ _ e => this (congrArg (splitP S E P a' c).hom e)
  rw [B.splitP_sh e c g hb]
  exact (Hom.id_tens_injective
    (Zsh_injective S E P (z := x) rfl B.good (sub_nonneg.mp (e ▸ hb)) g) (P.flat_obj (Z _ c))).comp
      (splitP ..).injective

theorem diag_w (a c : ℚ) (g : Dyad) (hb : 0 ≤ b) :
    j S E P (W a c 0) x.row g b =
    (splitP S E P a c).hom.dmap (⊤ ⊗ᵈ Zjet S E P a g b) := by
  have e : a - (a-b) = b := sub_sub_cancel ..
  unfold j w
  rw [wall_eq_dker _ _ (sub_x a c 0 b),
      dspec_dker (B.sync (step_diag e) wx g hb) (B.diag_mono e c g hb),
      ← iso_dmap_dker _ _ (B.splitP_sh e c g hb), Hom.dker_id_tens,
      dker_Zsh' S E P (z := x) rfl B.good (sub_le_self a hb) g e]
  rfl

variable [OKAPI] [PktAPI] [PktPanelAPI]

theorem diag_dmap {a a' : ℚ} (e : a' - a = b) (c : ℚ)
    {g i : Dyad} (hne : g ≠ i) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (ps S E P (W a c 0) (W a' c 0) x.row g b).dmap
      (j S E P (W a' c 0) x.row i d) = j S E P (W a c 0) x.row i d := by
  rw [B.diag_w _ _ _ hd, B.diag_w _ _ _ hd, ← Hom.comp_dmap,
      B.splitP_sh e c g hb, Hom.comp_dmap, Hom.dmap_tens_id_tens_of_flat]
  · exact congrArg (fun u => (splitP S E P a c).hom.dmap (⊤ ⊗ᵈ u))
      (Zsh_dmap_ne S E P (z := x) rfl B.good (sub_nonneg.mp (e ▸ hb)) hne d)
  · simpa using P.flat_quot (Z _ c) ⊥

end Split

/-! ### Propagation to positive widths

First descend injectivity: by pencil column injective,
as shortening commutes. This lets us identify j as dual kernel,
and prove a column preimage law using a diagram of two pencils
linked by the now injective shortening verticals. Thus the
packet image equality for another site descends as well.

Length as expected by specialization (generic computation).
-/

variable [ZshortAPI] [MarkAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]

omit [UnaryAPI] [TorsAPI] [ZshortAPI] [MarkAPI] in
theorem seq (S : ArithSys) (P : S.A.Point)
    (hu : Pos J U) (hD : Valid J D) {s t}
    (hs : s ∈ marks E D) (ht : t ∈ marks E D) (hn : NoBase s t) :
    ((aop S E P U (U+D) s).prod (aop S E P U (U+D) t)).LExact
      ((-aop S E P (U+D) (U+D+D) t).desc (aop S E P (U+D) (U+D+D) s)) :=
  (P_plain_pencil S.coord P hu (hu.step_add hD)
    ((hu.toValid.add hD).step_add hD) hs ht hn).lexact

include B

theorem mono (h : Step J U V (b • x.sq)) (hu : Pos J U) (g : Dyad) (hb : 0 ≤ b) :
    Injective (ps S E P U V x.row g b) := by
  refine by_pencils E (fun U => ∀ {V}, Step J U V (b • x.sq) →
    Injective (ps S E P U V x.row g b)) ?_ ?_ hu h
  · intro q _ V h
    rw [add_of_diag h]
    exact B.diag_mono (by abel) _ _ hb
  · intro U hu D hD _ s hs t ht hn ih V h
    exact injective_col (B.sq h g hb hD hs) (B.sq h g hb hD ht)
      (seq S P hu hD hs ht hn).injective (ih (h.shift hD))

theorem dker (h : Step J U V (b • x.sq)) (hu : Pos J U) (g : Dyad) (hb : 0 ≤ b) :
    (ps S E P U V x.row g b).dker = j S E P V x.row g b := by
  unfold j w
  rw [wall_eq_dker _ _ (sub_of_step h)]
  exact (dspec_dker (B.sync h wx g hb) (B.mono h hu g hb)).symm

theorem col
    (h : Step J U V (b • x.sq)) (hu : Pos J U) (g : Dyad) (hb : 0 ≤ b)
    (hD : Valid J D) (hD0 : 0 ≤ D)
    {s t} (hs : s ∈ marks E D) (ht : t ∈ marks E D) (hn : NoBase s t) :
    (aop S E P V (V+D) s).dmap (j S E P (V+D) x.row g b) ⊔
      (aop S E P V (V+D) t).dmap (j S E P (V+D) x.row g b) =
    j S E P V x.row g b := by
  have hv := h.pos hu (nn _ hb)
  have h' := h.shift hD
  have hu' := hu.add_nonneg hD hD0
  rw [← B.dker h hu g hb, ← B.dker h' hu' g hb]
  exact dker_col (seq S P hu hD hs ht hn) (seq S P hv hD hs ht hn)
    (B.sq h g hb hD hs) (B.sq h g hb hD ht)
    (B.sq h' g hb hD hs) (B.sq h' g hb hD ht)
    (B.mono (h'.shift hD) (hu'.add_nonneg hD hD0) g hb)

variable [OKAPI] [PktAPI] [PktPanelAPI]

/-- Shortening along x maps another x wall onto the corresponding
wall, provided that the width left after subtracting both depths is PD. -/
theorem dmap (h : Step J U V (b • x.sq)) (hr : Pos J (U - d • x.sq))
    {g i : Dyad} (hne : g ≠ i) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (ps S E P U V x.row g b).dmap (j S E P V x.row i d) =
      j S E P U x.row i d := by
  refine by_pencils E (fun R => ∀ {U V}, Step J R U (d • x.sq) →
    Step J U V (b • x.sq) →
    (ps S E P U V x.row g b).dmap (j S E P V x.row i d) =
      j S E P U x.row i d) ?_ ?_ hr (h.src.step_sub (validX d)) h
  · intro q _ U V h' h
    obtain rfl := add_of_diag h'
    obtain rfl := add_of_diag h
    exact B.diag_dmap (by abel) _ hne hb hd
  · intro R hr D hD hD0 s hs t ht hn ih U V h' h
    have hr' : Pos J (V - d • x.sq) :=
      (h.shift_sub (validX d)).pos (by rwa [sub_of_step h']) (nn _ hb)
    exact dmap_descend (B.sq h g hb hD hs) (B.sq h g hb hD ht)
      (B.col h' hr i hd hD hD0 hs ht hn)
      (B.col (h.tgt.step_sub (validX d)) hr' i hd hD hD0 hs ht hn)
      (ih (h'.shift hD) (h.shift hD))

theorem disjoint (h : Step J U V (b • x.sq)) (hr : Pos J (U - d • x.sq))
    {g i : Dyad} (hne : g ≠ i) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    Disjoint (ps S E P U V x.row g b).dker (j S E P V x.row i d) := by
  have he := Hom.len_dmap (ps S E P U V x.row g b) (j S E P V x.row i d)
  rw [B.dmap h hr hne hb hd, ← B.len_j_eq h hr i hb hd, gap_eq] at he
  exact (disjoint_iff.mpr (len_eq_zero.mp (sub_eq_self.mp he.symm))).symm

/-- Direct sum of the x packets with strictly positive residual. -/
theorem span {s : Finset Dyad} {b : Dyad → ℚ}
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (hr : Pos J (V - (∑ i ∈ s, b i) • x.sq)) :
    len (s.sup fun i => j S E P V x.row i (b i)) =
      ∑ i ∈ s, len (j S E P V x.row i (b i)) := by
  classical
  induction s using Finset.induction_on generalizing V with
  | empty => simp
  | @insert g s hg ih =>
    rw [Finset.sum_insert hg, add_smul, ← sub_sub] at hr
    let U := V - b g • x.sq
    have bg := hb g (Finset.mem_insert_self ..)
    have bs : ∀ i ∈ s, 0 ≤ b i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hu : Pos J U := pos_of_sub hr (Finset.sum_nonneg bs)
    have hi (i) (hi : i ∈ s) : Pos J (U - b i • x.sq) :=
      sub_pos_mono hr (Finset.single_le_sum bs hi)
    have h : Step J U V (b g • x.sq) := (pos_of_sub hu bg).step_sub (validX _)
    rw [Finset.sum_insert hg, Finset.sup_insert, ← B.dker h hu g bg,
        len_dker_sup, Hom.dmap_finset_sup, add_right_inj]
    rw [Finset.sup_congr rfl (fun i h' => B.dmap h (hi i h') (ne_of_mem_of_not_mem h' hg).symm
          bg (bs i h')), ih bs hr]
    exact Finset.sum_congr rfl fun i h' => (B.len_j_eq h (hi i h') i bg (bs i h')).symm

end Setup
end OAI.NumberTheory.BSD.Horiz.Binary

namespace OAI.NumberTheory.BSD.Horiz.Binary
open AC FMat

section
variable {A : AC} [A.Tensor] [PlainAPI] [UnaryAPI] {C : A.Coord ⊤} {E : Geo}

/-! ## Rectangles -/

/-- Area lower bound generically from the x shortening map:
it maps y packet into the y packet at width residual upon the x shortening,
so overlap at least the length difference. Use determinant formula (in
the double residual PD range). -/
theorem Bridge.len_rect (B : Bridge C E) {a c t b d : ℚ}
    (i : Dyad) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : Pos J (W a c t - b • x.sq - d • y.sq)) :
    (b : ℝ) * d ≤ len (rect C E (W a c t) i b d) := by
  have h' : Pos J (W a c t - d • y.sq) :=
    pos_of_sub (by rwa [sub_right_comm]) hb
  have hx := (valid a c t).step_sub (validX b)
  have e := strictMono_len.monotone (B.sh_wall hx wx i hb wy i hd)
  rw [Hom.len_dmap, ← wall_eq_dker _ _ (sub_of_step hx), gap_eq, inf_comm] at e
  refine le_trans ?_ (sub_le_comm.mp e)
  rw [B.len_w (hx.tgt.step_sub (valid_row wy d)) h' wy i hd,
      B.len_w (hx.src.step_sub (valid_row wy d)) h wy i hd]
  simp only [sub_x, sub_y, re_det, Rat.cast_sub]
  exact le_of_eq (by ring)

end

variable (S : ArithSys) (E : Geo) (P : S.A.Point)

abbrev rectP (U : Width) (i : Dyad) (b d : ℚ) :=
  P.dspec _ (rect S.coord E U i b d)

namespace Setup

variable {S E P} [PlainAPI] [UnaryAPI] (B : Setup S E P)

include B

section

variable {U V : Width} {t : ℚ} (h : Step J U V (t • outer δ)) (g : Dyad) (ht : 0 ≤ t)
include h ht

/-- Transport rectangles into one another under difference shortening.
Uses generic inclusion, **not** an intersection formula at Points. -/
theorem ps_rect (i : Dyad) {b d : ℚ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (ps S E P U V δ g t).dmap (rectP S E P V i b d) ≤ rectP S E P U i b d := by
  rw [Hom.dmap_le_iff_le_dcomap]
  suffices (sh S.coord E U V δ g t).dmap (rect S.coord E V i b d) ≤
      rect S.coord E U i b d from
    (B.sync h wd g ht).respect (Hom.dmap_le_iff_le_dcomap.mp this)
  exact le_inf ((Hom.dmap_mono _ inf_le_left).trans (B.generic.sh_wall h wd g ht wx i hb))
    ((Hom.dmap_mono _ inf_le_right).trans (B.generic.sh_wall h wd g ht wy i hd))

end

variable [TorsAPI] [ZshortAPI] [MarkAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]
  [OKAPI] [PktAPI] [PktPanelAPI]

/-- Disjoint packet and dual kernel along difference row:
transport to x by unimodular substitution. -/
theorem disjointδ {U V : Width} {t l : ℚ} (h : Step J U V (t • outer δ))
    (hr : Pos J (U - l • outer δ))
    {g i : Dyad} (hne : g ≠ i) (ht : 0 ≤ t) (hl : 0 ≤ l) :
    Disjoint (ps S E P U V δ g t).dker (j S E P V δ i l) := by
  obtain ⟨M,hM,he⟩ : ∃ M : Width, IntegralUnimod J J M ∧ M.vecMul δ = x.row := by
    obtain ⟨N, ⟨M,hM⟩,e⟩ := changedRow
    exact ⟨M, hM.symm.unimod, e ▸ hM.inv_vecMul wx.support⟩
  have hu := h.src.changed hM hJ.allDiv
  have hv := h.tgt.changed hM hJ.allDiv
  have h' : Step J (pullW M U) (pullW M V) (t • x.sq) :=
    ⟨hu.tgt, hv.tgt, by rw [← pullW_sub, h.diff, pullW_smul, pullW_outer, he, Axis.sq]⟩
  have hr' := hr.pull hM hJ.allDiv
  rw [pullW_sub, pullW_smul, pullW_outer, he] at hr'
  let e := P.mapIso (changeIso S.coord E hu)
  let f := P.mapIso (changeIso S.coord E hv)
  have eqn : f.hom ∘ₒ ps S E P U V δ g t =
      ps S E P (pullW M U) (pullW M V) x.row g t ∘ₒ e.hom := by
    simp only [f, e, Point.mapIso_hom]
    rw [← ((P.sync_map _).comp (B.sync h wd g ht)).rhom_eq,
        ← ((B.sync h' wx g ht).comp (P.sync_map _)).rhom_eq,
        B.generic.change_sh he hu hv h g ht]
  have ew : f.hom.dmap (j S E P (pullW M V) x.row i l) = j S E P V δ i l := by
    simp only [f, Point.mapIso_hom, j]
    rw [P.dmap_dspec_iso, B.generic.change_wall he hv i hl]
  rw [← iso_dmap_dker e f eqn, ← ew]
  exact (B.disjoint h' hr' hne ht hl).map f.dmapIso

section

variable {a c : ℚ} (ha : 0 < a) (hc : 0 < c)
  {s : Finset Dyad} {b d : Dyad → ℚ}
  (hb : ∀ i ∈ s, 0 ≤ b i) (hd : ∀ i ∈ s, 0 ≤ d i)

include hb hd

/-- Lower bound at wide width, provided the residuals are strictly positive. -/
theorem wide_bound {t : ℚ}
    (hw : Pos J (W a c t - (∑ i ∈ s, b i) • x.sq))
    (hr : ∀ i ∈ s, Pos J (W a c t - b i • x.sq - d i • y.sq)) :
    ∑ i ∈ s, (b i : ℝ) * d i ≤
      len (s.sup fun i => rectP S E P (W a c t) i (b i) (d i)) := by
  have hx := Finset.supIndep_iff_len_sup.mpr (B.span hb hw)
  have hrct : s.SupIndep (fun i => rectP S E P (W a c t) i (b i) (d i)) :=
    hx.mono (fun _ _ => P.dspec_mono _ inf_le_left)
  rw [hrct.len_sup]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [rectP, P.len_dspec]
  exact B.generic.len_rect i (hb i hi) (hd i hi) (hr i hi)

/-- Shrink along the difference ray, at another site. -/
theorem shrink {U V : Width} {t l : ℚ} (ht : 0 ≤ t) (hl : 0 ≤ l)
    (hl' : ∀ i ∈ s, b i + d i ≤ l)
    (h : Step J U V (t • outer δ))
    (hu : Pos J (U - l • outer δ))
    (hr : ∀ i ∈ s, Pos J (V - b i • x.sq - d i • y.sq)) :
    len (s.sup fun i => rectP S E P V i (b i) (d i)) ≤
      len (s.sup fun i => rectP S E P U i (b i) (d i)) := by
  let R := s.sup fun i => rectP S E P V i (b i) (d i)
  have inc : R ≤ j S E P V δ 0 l :=
    Finset.sup_le fun i hi => P.dspec_mono _ (B.generic.triangle i
      (hb i hi) (hd i hi) (hl' i hi) h.tgt (hr i hi))
  obtain ⟨g,hg⟩ := exists_ne (0 : Dyad)
  have dis := (B.disjointδ h hu hg ht hl).symm.mono_left inc
  have e : len R = len ((ps S E P U V δ g t).dmap R) := by
    rw [Hom.len_dmap, gap_eq, dis.eq_bot, DCut.len_bot, sub_zero]
  refine e.le.trans (strictMono_len.monotone ?_)
  unfold R
  rw [Hom.dmap_finset_sup]
  exact Finset.sup_mono_fun fun i hi => B.ps_rect h g ht i (hb i hi) (hd i hi)

include ha hc

/-- Strict directness: widen along δ until x packets are direct,
then shrink back. -/
theorem direct
    (h : ∀ i ∈ s, (b i : ℝ) + d i < C07.harm a c)
    (hs : ∑ i ∈ s, b i < a + c) :
    ∑ i ∈ s, (b i : ℝ) * d i ≤
      len (s.sup fun i =>
        P.dspec (Z S.coord c ⊗ᵦ Z S.coord a)
          (pkt S.coord E c i (d i) ⊗ᵈ pkt S.coord E a i (b i))) := by
  rcases s.eq_empty_or_nonempty with rfl | hs'
  · simp
  obtain ⟨i, hi, hi'⟩ := s.exists_max_image (fun i => b i + d i) hs'
  have hl := add_nonneg (hb i hi) (hd i hi)
  have hl' : ((b i + d i : ℚ) : ℝ) < C07.harm a c := by
    rw [Rat.cast_add]; exact h i hi

  obtain ⟨t, ht, hw⟩ := wide (show 0 < (a - ∑ i ∈ s, b i) + c by
    rwa [sub_add_eq_add_sub, sub_pos])
  rw [← sub_x] at hw

  have ar := Rat.cast_pos (K := ℝ) |>.mpr ha
  have cr := Rat.cast_pos (K := ℝ) |>.mpr hc
  have hr : ∀ k ∈ s, Pos J (W a c t - b k • x.sq - d k • y.sq) := by
    intro k hk
    rw [sub_x, sub_y]
    refine pos (sub_pos.mpr ?_) (sub_pos.mpr ?_) ht
    · exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_right (Rat.cast_nonneg.mpr (hd k hk)))
        ((h k hk).trans (C07.harm_lt_left ar cr))
    · exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (Rat.cast_nonneg.mpr (hb k hk)))
        ((h k hk).trans (C07.harm_lt_right ar cr))

  have hu : Pos J (W a c 0 - (b i + d i) • outer δ) := by
    rw [sub_δ, zero_sub]
    exact pos_below ha hc hl'

  have lower := (B.wide_bound hb hd hw hr).trans (B.shrink hb hd ht hl hi' (step a c t) hu hr)

  rw [← (P.mapIso (split S.coord E a c)).len_dmap, Hom.dmap_finset_sup]
  apply le_trans lower
  refine strictMono_len.monotone (Finset.sup_mono_fun fun k hk => ?_)
  rw [Point.mapIso_hom, P.dmap_dspec_iso, B.generic.split_rect a c k (hb k hk) (hd k hk)]

end
end Setup
end OAI.NumberTheory.BSD.Horiz.Binary

namespace OAI.NumberTheory.BSD.Horiz.Binary
open AC FMat

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) [PlainAPI] [UnaryAPI]

lemma split_hom (a c : ℚ) :
    (split C E a c).hom.fiber =
      (unary C E y (c • y.sq) c).fiber ⊗ₕ (unary C E x (a • x.sq) a).fiber ∘ₒ
      (split₂ C E {y} {x} J (c • y.sq) (a • x.sq) (W a c 0)).fiber := rfl

variable [TorsAPI] [OKAPI] [WallAPI] [ZshortAPI]

theorem bridge : Bridge C E where
  integral h hv g hb := shorten_integral C E hv g hb h
  mono h hv g hb := shorten_injective C E hv g hb h
  act_sh {U V b} h g hb {D s} hD hs := by
    unfold act
    rw [act_fiber C (h.tgt.step_add hD) hs, act_fiber C (h.src.step_add hD) hs]
    have m := mul_shorten C (h.tgt.step_add hD) (hD.ok_pluck hs) wx g hb
    rw [sub_of_step h, sub_of_step (h.shift hD)] at m
    exact m
  sh_wall h hv g hb _ _ hv' i hd :=
    dmap_mul_wall C h (hv.ok_tors E g hb) hv' i hd
  triangle i hb hd hl h hp :=
    wall_triangle C E h wx wy wd 1 (-1) (by simp [δ, sub_eq_add_neg])
      (by simp) hb hd hl hp.pd
  split_sh {a a' b} ha c g hb := by
    have e : a' - b = a := by rw [← ha, sub_sub_cancel]
    have e' : a' • x.sq - b • outer x.row = a • x.sq := by rw [Axis.sq, ← sub_smul, e]
    have m := split₂_shorten_right C E (parts a' c)
      (WallRow.axis (Finset.mem_singleton_self x)) g hb
    have n := unary_shorten C E (unary_sq (i := x) rfl a') g hb
    rw [e', sub_x, e] at m
    rw [e', e] at n
    unfold sh
    rw [show Color.E = x.color from rfl]
    rw [split_hom, split_hom, Hom.assoc, m, ← Hom.assoc,
      ← Hom.assoc ((Z C c).fiber.id ⊗ₕ _), ← Hom.tens_comp,
      ← Hom.tens_comp, n, Hom.id_comp, Hom.comp_id]
  split_rect a c i _ _ hb hd := by
    have u := unary_sq (i := x) rfl a
    have v := unary_sq (i := y) rfl c
    let p := (split₂Iso C E (parts a c)).fiber
    erw [split_hom, Hom.comp_dmap, Hom.dmap_tens_epi
      (unaryIso C E v).fiber.surjective (unaryIso C E u).fiber.surjective,
      unary_wall C E v i hd, unary_wall C E u i hb, DCut.tens_eq_inf, inf_comm]
    refine (map_inf p.dmapIso _ _).trans (congrArg₂ (· ⊓ ·)
      (split₂_wall_right C E (parts a c) (WallRow.axis (Finset.mem_singleton_self x)) i hb)
      (split₂_wall_left C E (parts a c) (WallRow.axis (Finset.mem_singleton_self y)) i hd))
  change_sh {M} he {U V U' V'} hU hV {b} h g hb := by
    have e := change_shorten C E hV wd g hb
    have e' : V' - b • outer x.row = U' := by
      rw [← hU.pull, ← hV.pull, ← he, ← pullW_outer, ← pullW_smul,
          ← pullW_sub, sub_of_step h]
    rw [sub_of_step h, he, e'] at e
    exact e
  change_wall he _ _ hV i _ hl := by
    have e := Horiz.change_wall C E hV wd i hl
    rw [he] at e
    exact e

end OAI.NumberTheory.BSD.Horiz.Binary

namespace OAI.NumberTheory.BSD.Horiz

public theorem strictDirect
    [PlainAPI] [UnaryAPI] [TorsAPI] [OKAPI] [WallAPI] [ZshortAPI]
    [MarkAPI] [AG.EncodeAPI] [AG.stage.GradeAPI] [PktAPI] [PktPanelAPI] :
    StrictDirect where
  bound S E P hp _ _ ha hc _ _ _ hb hd h hs :=
    (show Binary.Setup S E P from ⟨hp, Binary.bridge ..⟩).direct ha hc hb hd h hs

end OAI.NumberTheory.BSD.Horiz
