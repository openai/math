module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LimitLit
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Outer
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
public import OAI.NumberTheory.BSD.RADCOM.C02.SepKeep
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Keep
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Compact
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TArr
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PartCharge
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Includes

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob Cut Filter

/-! ## Sector projections -/

section
variable (W : Coh) [W.Coords] {r : RP} {s : Zone r}
  (hs : s ≠ ⊥) {h : ℝ} (p : 0 ≤ h)

include hs

lemma includes_zone : (W.place r).Includes (W.lit.zonePlace s) := by
  intro t ht
  rw [W.lit.zonePlace_line s.over_all hs, ← W.lit_line]
  apply W.lit.monotone (by simp) (by simp)
  rw [← Zone.bill_top]
  exact smul_le_smul_of_nonpos_left (Zone.bill_mono le_top) (neg_nonpos.mpr ht)

include p

lemma power_tape :
    (W.project sᶜ ((W.place r).tape h)).im =
      (W.lit.zonePlace s).power h ((W.place r).tape h) := by
  rw [W.lit_agrees.project sᶜ p, compl_compl, ← W.lit.zonePlace_line s.over_all hs,
      ← (W.lit.zonePlace s).map_power_of_epi h
        ((W.place r).tapeProj_on h) ((W.place r).epi_tapeProj h),
      bandCut, Place.power, Place.incoming_one]
  rfl

lemma ker_reduce_zone (A) :
    (W.project sᶜ ((W.place r).red h A)).im =
      ((W.lit.zonePlace s).reduce h ((W.place r).red h A)).ker := by
  rw [Place.ker_reduce, Place.red, W.project_left sᶜ ((W.place r).killed_tape p).isLocal,
      im_mul, W.power_tape hs p, im_id,
      ← Place.power_one_mul, mul_assoc, ← full_mul, Place.power_one_mul]

lemma part_zone_gap {A U} (hu : U ≤ ((W.place r).red h A).full) :
    W.charge (W.part s ((W.place r).red h A) U) =
      W.charge (((W.lit.zonePlace s).reduce h ((W.place r).red h A)).map U) := by
  rw [part, Charge.map_eq_gap, Charge.map_eq_gap,
      W.ker_project s ((W.place r).local_red p A), W.ker_reduce_zone hs p] <;>
    simpa using hu

omit hs in
public theorem charge_part_sector {A X Y} {F : NF} (z : Sector F r)
    (x : W.Reg A X) (y : W.Reg A Y) :
    W.charge (W.part z.zone ((W.place r).red h A)
      ((W.place r).spec h A X ⊔ (W.place r).spec h A Y)) =
    W.charge ((W.lit.sectorPlace z).spec h A X ⊔ (W.lit.sectorPlace z).spec h A Y) := by
  have i := W.includes_zone z.zone_ne_bot
  rw [W.part_zone_gap z.zone_ne_bot p, Arr.map_sup, i.reduce_spec p x, i.reduce_spec p y]
  · rfl
  · exact sup_le ((x.dom _).spec_le p) ((y.dom _).spec_le p)

end

namespace Ultra

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W : ι → Coh} {V : Coh}
  (L : Ultra U W V) [L.BundleLaws] {r : RP}

/-! ## Twists in limits -/

section Twists

variable {g : ι → Ground} {R : ∀ i, (W i).Lit (g i)}
  {S : V.Lit ⊤}

@[expose] public def Twists (R : ∀ i, (W i).Lit (g i)) (S : V.Lit ⊤) : Prop :=
  ∀ d, L.Pass (fun i => (R i).line d) 1 (S.line d)

namespace Twists

variable {L} (T : L.Twists R S)
include T

lemma zonePlace {s : Zone r} (hs : s ≠ ⊥) (ho : ∀ᶠ i in U, s.Over (g i)) :
    L.Lines (fun i => (R i).zonePlace s) (S.zonePlace s) where
  weight := ho.mono fun i hi => ((R i).zonePlace_weight hi hs).trans
    (S.zonePlace_weight s.over_all hs).symm
  pass t := by
    rw [S.zonePlace_line s.over_all hs]
    exact (T _).congr (ho.mono fun i hi => ((R i).zonePlace_line hi hs t).symm)

public theorem sectorPlace (hg : Exhaust U g) {F : NF} (z : Sector F r) :
    L.Lines (fun i => (R i).sectorPlace z) (S.sectorPlace z) :=
  T.zonePlace z.zone_ne_bot ((hg F).mono fun _ hi => z.over_zone.mono hi)

end Twists

end Twists

/-! ## Parts in limits -/

variable [∀ i, (W i).Coords] [L.FractionLaws] [L.CutLaws] [L.ArrowLaws]

namespace Twists

variable [V.Coords] [L.Here]
  {L} (T : L.Twists (fun i => (W i).lit) V.lit)
  {h : ℝ} (p : 0 ≤ h) (a : L.BLink)

include T

lemma ker_zone {s : Zone r} (hs : s ≠ ⊥) :
    ((L.place r).red p a).Cut
      (fun i => (((W i).lit.zonePlace s).reduce h (((W i).place r).red h (a.src i))).ker)
      ((V.lit.zonePlace s).reduce h ((V.place r).red h a.tgt)).ker := by
  have zw := T.zonePlace hs (by simp)
  apply TLink.Arr.ker (y := zw.red p a)
  apply CutLaws.square (f := fun i => (a.src i).id) (f' := a.tgt.id)
  · simpa using BLink.Arr.id a
  · refine .of_forall fun i => ⟨((W i).includes_zone hs).reduce_on p _, ?_⟩
    simpa using ((W i).includes_zone hs).reduce_reduce p (a.src i)
  · exact (V.includes_zone hs).reduce_on p _
  · simpa using (V.includes_zone hs).reduce_reduce p a.tgt

lemma im_project (s : Zone r) :
    ((L.place r).red p a).Cut
      (fun i => ((W i).project s (((W i).place r).red h (a.src i))).im)
      (V.project s ((V.place r).red h a.tgt)).im := by
  by_cases hs : sᶜ = ⊥
  · have : s = ⊤ := by rw [← compl_compl s, hs, compl_bot]
    subst s
    simp_rw [project_top _ (Place.local_red _ p _), im_id]
    exact CutLaws.full _
  · simpa only [← ker_reduce_zone _ hs p, compl_compl] using T.ker_zone p a hs

lemma parts : L.Parts where
  cut_part {r} s {h p a} _ _ hx := by
    simp_rw [part_eq_inf _ _ (Place.local_red _ p _)]
    exact hx.inf (T.im_project p a s)

end Twists

public theorem exists_coords [CoordTheory] [V.Core] [L.PlaceLaws] :
    ∃ c : V.CoordsData, let := c.coords; ∃ _ : L.Here, L.Parts := by
  obtain ⟨d,hd⟩ := L.exists_here
  let := d.here
  have hd : L.Here := hd
  obtain ⟨S,T⟩ := L.exists_lit (fun i => (W i).lit) (fun _ => .of_forall fun _ => le_top)
  have hl r (t : ℝ) : S.line (t • Bill.atRP r) = (V.place r).line t := by
    apply BundleLaws.unique (T _) ((L.place r).pass t)
    exact .of_forall fun i => (W i).lit_line r t
  obtain ⟨e,he⟩ := CoordTheory.install S hl
  let := e.coords
  have he : V.lit = S := he
  subst S
  exact ⟨⟨d,e⟩, hd, Twists.parts T⟩

end Ultra
end OAI.NumberTheory.BSD.RADCOM.Coh

/-! ## Limits with all arithmetic structures -/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open Coh Sheet Filter
universe u

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
  (L : Limit U W V)

include L in
lemma scaled_target (scale : ∀ i, (W i).Scaled) : V.Scaled where
  exists_scale t ht := by
    choose A B f hA hB hA₁ on iso using fun i => (scale i).exists_scale t ht
    have hB₁ i : (W i).r (B i) = 1 / t := by
      rw [eq_div_iff ht.ne', mul_comm]
      simpa [hA₁] using (W i).r_iso (on i) (iso i)
    let a := L.bLink (.of_neutral (.of_forall hA) ⟨_,.of_forall fun i => (hA₁ i).le⟩)
    let b := L.bLink (.of_neutral (.of_forall hB) ⟨_,.of_forall fun i => (hB₁ i).le⟩)
    have h := Ultra.BundleLaws.arr (a * b) 1 (f := f) (.of_forall on)
    refine ⟨_, _, _, a.neutral (.of_forall hA), b.neutral (.of_forall hB),
      ?_, h.on, h.iso (.of_forall iso)⟩
    exact tendsto_nhds_unique a.r (tendsto_const_nhds.congr' (.of_forall fun i => (hA₁ i).symm))

variable [CoordTheory] [TrimTheory] [BookData.Compact.{u}] [BookData.Keep] [Sep.LimitKeep.{u}]
  [FreeUl U] [∀ i, (W i).C.Linear ℚ]
  (scale : ∀ i, (W i).Scaled) (book : ∀ i, (W i).Bookable)
  {D₀ : ℕ → ℕ} (sep : ∀ i, Sep.CatSep D₀ (W i).N)

section

include scale book sep

omit [CoordTheory] [TrimTheory] in
include L in
lemma litReady_trim
    {T : Coh} [T.Coords] [T.Dense] [T.Trimmed]
    (F : Strong T V) [F.Trim] :
    LitReady D₀ T where
  dense := inferInstance
  trimmed := inferInstance
  torComplete := F.trim_torComplete_iff.mp L.torComplete
  formComplete :=
    let := L.formComplete
    F.trim_formComplete
  scaled := F.trim_scaled_iff.mp (scaled_target L scale)
  bookable := BookData.Keep.trim F (BookData.Compact.limit L (.of_forall book))
  sep := by
    let := T.C.restrictLinear ℚ KB
    exact Sep.LimitKeep.limitTrim L F (.of_forall sep)

/-- Trim at the inner level. -/
public theorem inner_trim {g : ι → Ground}
    (hg : Ultra.Exhaust U g) (R : ∀ i, (W i).Lit (g i)) :
    ∃ (T : Coh) (_ : T.Coords) (_ : T.Dense) (_ : T.Trimmed)
      (F : Strong T V) (S : V.Lit ⊤),
      LitReady D₀ T ∧ F.Trim ∧ L.Twists R S ∧ F.PreservesLit T.lit S := by
  obtain ⟨S,hS⟩ := L.exists_lit R hg
  obtain ⟨T, _, _, _, F, _⟩ := TrimTheory.exists_trim V
  have : T.TorComplete := F.trim_torComplete_iff.mp L.torComplete
  obtain ⟨t, ht⟩ := CoordTheory.trim_lit F S
  obtain ⟨d, hd⟩ := CoordTheory.install_dense t
  let := d.coords
  have hd : T.lit = t := hd
  subst t
  exact ⟨T, d.coords, inferInstance, inferInstance, F, S, litReady_trim L scale book sep F,
    inferInstance, hS, ht⟩

end

omit [UPTheory] in
public theorem outer_service [Limit.Theory.{u}] : Outer.{u} where
  limit U _ W _ D h := by
    obtain ⟨V, _, ⟨L⟩⟩ := Limit.Theory.exists_limit U W
    obtain ⟨c, here, parts⟩ := L.exists_coords
    let := c.coords
    obtain ⟨T, _, _, _, F, _⟩ := TrimTheory.exists_trim V
    have : T.TorComplete := F.trim_torComplete_iff.mp L.torComplete
    obtain ⟨d, hd⟩ := CoordTheory.trim_coords F
    let := d.coords
    refine ⟨V, c.coords, L, here, parts, T, d.coords, inferInstance, inferInstance, F, ?_,
      inferInstance, hd⟩
    let : ∀ i, (W i).C.Linear ℚ := fun i => (W i).C.restrictLinear ℚ KB
    exact litReady_trim L (fun i => (h i).scaled) (fun i => (h i).bookable) (fun i => (h i).sep) F

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
