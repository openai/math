module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GlobalDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MasksCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Splice.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Cage.Caging
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SyntheticRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.SubArrow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.ModClass


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Limits Box P3 Jets SharedCat P4 Masks Cage Splice Filter Bootstrap

variable (R : Realization) [R.World]

section
variable (x : ℝ) (m : ℕ) [NeZero m]

private lemma cross_read {L : Lens Pole} {q} (h : L.Fits q) :
    Cross (D := single x q) (E := single x L.top)
      (L.read (R.theatre x m).W.toFunctor q) := by
  have fit := h.sup L.fits_top
  obtain ⟨id,zero⟩ := Lens.project_spec (R.theatre x m).binary fit le_sup_right
  have ses := (Lens.duo (R.theatre x m).binary fit le_sup_right).symm.ses_of_iso _
    zero (by rw [id]; infer_instance)
  refine ⟨single x (q ⊔ L.top), R.single_mono x le_sup_left, R.single_mono x le_sup_right,
    _, id, ?_, rfl⟩
  erw [ses.kernel]
  exact known_image_incl (R.single_mono x (sub_le_self _ L.nonneg))

variable {v : Place ℚ} {S U : Pane v} {B : ℝ} {p : Pole}

private lemma display (m1 : 1 < m) {F : Level} {I : Cells U F → Type} [∀ i, Fintype (I i)]
    {a : LocallyConstant (PlaceOver v) (Masks.Operator (R.theatre x m))}
    {χ : ∀ i : Cells U F, Chart ((R.theatre x m).run (sector U i)) (I i)}
    {A : ∀ i, Set (I i)}
    (h : Show S p B χ A a)
    (known : ∀ (A) {d : ℝ}, 0 < d → ∀ L,
      Known (D := single x (room S U B p L)) (restraint S p χ A d (room S U B p L))) :
    Nonempty (Display (D := single x S.τ) (E := single x U.τ)
      (S.transport U a) (B / R.b)) := by
  have hb := h.budget
  have hd := R.b_pos
  have bm := bits_pos m m1
  let g (t : ℝ) := B * scale t
  have gm {t u} (ht : 4 ≤ t) (hu : t ≤ u) : g t ≤ g u := by
    exact mul_le_mul_of_nonneg_left (scale_mono (by linarith) hu) hb.le
  have gt {t} (ht : 4 ≤ t) : 2*B ≤ g t := by
    unfold g
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_scale (by linarith))) hb.le
  have gb {t} (ht : 4 ≤ t) : B ≤ g t := le_trans (by linarith) (gt ht)
  have gp {t} (ht : 4 ≤ t) := hb.trans_le (gb ht)
  let q (t : ℝ) := room S U B p (g t)
  have qm {t u} (ht : 4 ≤ t) (hu : t ≤ u) : q t ≤ q u :=
    room_mono _ _ _ _ (gm ht hu)
  let veil (C : ∀ i, Set (I i)) : Veil (fun t => single x (q t) : ℝ → R.Rect) m := {
    cut t u := restraint S p χ C (g t) (q u)
    known ht := known C (gp ht) _
    pull hu hv _ := restraint_pull (χ := χ) h.toFestival (gm hu hv)
    anti ht hu := restraint_anti h.toFestival h.positive (gp ht).le (gm ht hu)
  }
  have bill (z : Pole) :
      len (wt R m (single x z)) / bits m = z.width⁺ / R.b := by
    change len ((R.theatre x m).W.obj z) / _ = _
    rw [Theatre.len_obj, theatre_factor]
    field_simp
  refine ⟨{
    nonneg := div_nonneg hb.le hd.le
    W t := single x (q t)
    mono ht hu := R.single_mono x (qm ht hu)
    source t := R.single_mono x (h.le_room (g t))
    read t := out (R.theatre x m) S U B p (g t)
    cross t := cross_read R x m (h.below (g t)).fits.lens
    via ht hu _ := Pane.go_read (R.theatre x m).binary (h.below _).fits (qm ht hu)
    A := veil Aᶜ
    B := veil A
    showRep ht := h.exact_witness (gb ht)
    target := ?_
    room := ?_
    ambiguity := ?_
  }⟩
  · rw [bill, Pane.width_τ]
    exact div_le_div_of_nonneg_right (max_le h.output hb.le) hd.le
  · intro t ht
    unfold q
    rw [bill, width_room, max_eq_right (gt ht), posPart_eq_self.mpr (gp ht).le]
    exact (div_mul_eq_mul_div _ _ _).ge
  · intro t u ht
    refine (div_le_div_of_nonneg_right (h.ambiguity (gb ht) (g u)) bm.le).trans ?_
    rw [theatre_factor]
    have : 0 < scale t := lt_of_lt_of_le (by linarith) (le_scale (by linarith))
    unfold g
    exact le_of_eq (by field_simp)

private lemma restraint_known {F} (s : Cells U F → PencilSlot)
    (hs : ∀ i, (s i).P.Fit)
    {I : Cells U F → Type} [∀ i, Fintype (I i)] {T : ∀ i, Table (s i).P (s i).a (I i)}
    (pos : ∀ i j, 0 < (T i).dep j) (h : Festival S U p B F)
    (A : ∀ i, Set (I i)) {d : ℝ} (hd : 0 < d) (L) :
    Known (D := single x (room S U B p L)) (restraint S p
      (fun i => R.deckChart x m (s i) (hs i) (T i) (sector U i)) A d (room S U B p L)) := by
  have c := Classified.iInf fun i : Cells U F => Classified.iInf fun j : A i =>
    R.classified_modJet x ⟨s i,(T i).pt j⟩ (hs i) (pos i j) hd (h.pole i L)
  suffices cr : R.Classified (single x (room S U B p L)) (fun n _ => restraint S p
      (fun i => R.deckChart x n (s i) (hs i) (T i) (sector U i)) A d (room S U B p L)) from
    ⟨_, cr.low, cr.high, cr.put m⟩
  apply c.congr
  intro n hn
  refine iInf_congr fun i => ?_
  dsimp only
  rw [← Subobject.pull_iInf, ← Run.image_iInf_of_le]
  · simp only [Chart.modif, mul_one]
    rw [iInf_subtype]
    rfl
  · intro j
    exact Run.Jet.tail_le_mod _ _ _ (pos i _).le hd.le

variable {a : LocallyConstant (PlaceOver v) (R.Operator x)}

public structure MaskRequest (S U : Pane v) (a : LocallyConstant (PlaceOver v) (R.Operator x))
    (p : Pole) (B : ℝ) : Prop extends Budgeted S U p B where
  feeOK : ∀ y ∈ U.region, (a y).AtFee y.lab (p y.lab)
  choices : ∀ y ∈ U.region,
    ∃ (s : PencilSlot) (I : Type) (_ : Fintype I) (T : Table s.P s.a I) (A : Set I),
      s.P.Fit ∧ T.Valid ∧ a y = R.mask x s T A ∧
      ∀ C, (R.mask x s T C).AtFee y.lab (B - S.depth y.lab)

variable {R x}

public lemma MaskRequest.allows (h : R.MaskRequest x S U a p B) : S.Allows U a :=
  ⟨h.move.sub, fun y hy => (h.feeOK y hy).mono (h.move.le_room y hy)⟩

private lemma supply (h : R.MaskRequest x S U a p B) :
    ∀ᶠ F in atTop, ∀ i : Cells U F,
      ∃ (s : PencilSlot) (hs : s.P.Fit) (I : Type) (_ : Fintype I)
        (T : Table s.P s.a I) (A : Set I),
        Role (R.deckChart x m s hs T (sector U i)) A
          (R.testCue x m (a (pt U i))) (val p i) (B - dep S i) := by
  apply of_focus
  intro y hy
  obtain ⟨s,I,t,T,A,hs,vld,e,all⟩ := h.choices y hy
  have cheap := h.feeOK y hy
  rw [e] at cheap
  have cc : (R.mask x s T Aᶜ).AtFee y.lab (p y.lab) := by
    rw [R.mask_compl x s hs vld]
    exact (Motion.AtFee.one.mono (h.nonneg y.lab)).sub cheap
  have bd := (h.nonneg _).trans (le_sub_iff_add_le'.mpr (h.paid y hy))
  filter_upwards [R.focus_actual x m s hs U vld bd all,
    R.focus_mirrors x m U cheap, R.focus_mirrors x m U cc,
    focus_lc U y a, focus_val U y p, focus_val U y S.depth] with i prod mc md ea ep ed
  rw [ea,e,ep,dep,ed]
  refine ⟨s,hs,I,t,T,A,mc.costs,?_,?_,_,prod⟩
  · exact mc.range _ _ (R.mask_factors x s hs vld A m).hit
  · simpa only [R.mask_compl x s hs vld, map_sub, map_one, compl_compl] using
      md.range (R.deck_regular x m s hs T) _ (R.mask_factors x s hs vld Aᶜ m).hit

public theorem MaskRequest.cost (h : R.MaskRequest x S U a p B)
    (m1 : 1 < m) {r t : ℝ} (hr : 0 < r) (ht : 1 ≤ t) :
    R.digitCost (R.readLabel (S.transport U a).raw) m r (r * factor t) ≤
      ENNReal.ofReal (8000 * (B / R.b) / t) := by
  obtain ⟨F,⟨fest,res⟩,roles⟩ :=
    ((h.eventually_festival.and
      (eventually_resolves U (a.map (R.testCue x m)).isLocallyConstant)).and
      (supply m h)).exists
  choose s hs I fin T A roles using roles
  have pg : Show S p B
      (fun i => R.deckChart x m (s i) (hs i) (T i) (sector U i)) A
      (a.map (R.testCue x m)) := {
    fest with
    allowed := R.allows_testCue x m h.allows
    resolved := res
    role := roles
  }
  refine Display.digitCost m1 ?_ hr ht
  erw [R.bitTest_transport x m h.allows]
  exact display R x m m1 pg (restraint_known R x m s hs pg.positive fest)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
