module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Shuttle
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Vertical
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Flat
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Width
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Submodule
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-!
# The cables of a vertical pin

For the vertical marker systems under test, freeze all but one
width. The positive-width box cable is represented by the slice
of the vertical pen, reduced. It has linear length by full-system
determinant scaling on the diagonal. Crossings and local masks are
cable maps: each step is a reduced mask-compatible RF morphism.
The depth-one packet cable at larger widths is represented via
`VMark.VerticalTheory`: use the quotient by the specialization of
the packet cut (on the packet tail), slicing at the same frozen
widths. These supply exactly `Strung` in the shuttle assembly.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid.Setup.Pin
open Sheet

set_option linter.unusedSectionVars false

variable [EvalTheory] {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {Γ : Setup T W P}

namespace Valid
variable {s : Γ.Pin} (h : s.Valid) {c : Widths}
include h

lemma ok (hc : Above 0 c) : (s.phase c).Valid := h.prep.phase (h.dp hc)

lemma compatible (hc : Above 0 c) :
    (s.phase c).Compatible (c s.y) (s.v.q.axes (s.width c) s.y) where
  valid := h.ok hc
  packet := by
    have a := h.dp hc
    rw [← h.diagonal c,
      ← a.pd.span_unitRow (fun _ hij => a.diag hij) h.memY]
    exact h.prep.full.packet a.wallPD.valid a.pd (.axis h.memY)
  mask hm B w g := h.prep.proj_packet (h.dp hc) B w hm h.memY g _

lemma rank (hc : Above 0 c) :
    (s.phase c).fam.ρ = c s.y * (s.D.restr (s.S.erase s.y)).detP := by
  change (W.rf _).ρ = _
  rw [W.rho_rf, h.prep.full.wall.rk (h.dp hc).wallPD.valid, one_mul]
  have e := (width_diag {s.y} c).on.detP_restr_add_union h.fixed.on (by simp)
  rw [Finset.singleton_union, Finset.insert_erase h.memY] at e
  rw [width, e, diag_singleton, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_restr,
    HMat.detP_smul (by exact_mod_cast (hc s.y).le)]
  simp

lemma size (B) (hc : Above 0 c) :
    Γ.ω.len.obj ((s.cable B).obj c) = Γ.d * ((s.phase c).fam.ρ * B.mass) := by
  have rf := (h.ok hc).rf
  rw [h.obj_eq B hc, ← rf.rank_S B s.w]
  have b := rf.bundle_S B s.w
  unfold LocLen.obj obj
  rw [← Γ.place.spec_full h.pos.le b, Γ.ω.len_spec h.pos.le (b.dom_full _)]
  rfl

lemma grows (B) : (s.cable B).Grows Γ.ω.len s.y := by
  intro c hc t ht
  have ha := hc.stretch s.y ht
  rw [h.size B ha, h.size B hc, h.rank ha, h.rank hc, stretch_self, Rat.cast_mul]
  ring

lemma morph (hc : Above 0 c) {q r} (hq : 0 < q) (hr : r ∈ T.H (q • HMat.diagId {s.y})) :
    ∃ f, (s.phase c).IsHom (s.phase (step c s.y q)) f ∧
      ∀ B, (s.cable B).map c s.y q r = Γ.place.redArr Γ.d (f (.slot B s.w)) := by
  let A := s.width c
  let D := s.width (step c s.y q)
  have ha : A.DP s.S := h.dp hc
  have hd : D.DP s.S := h.dp (hc.step _ hq.le)
  have hx : r ∈ T.H (D - A) := by simpa [A, D, width_step]
  refine ⟨fun i => (W.vertex P i).arr (s.v.V.map A D r), ⟨?_, ?_⟩, ?_⟩
  · have hu := s.v.V.map_on A D r
    rw [h.prep.obj ha, h.prep.obj hd] at hu
    exact (W.rack P).isHom_raw_of_on hu
  · exact h.prep.proj_map ha hd hx
  · intro B; rw [cable_map, ← width_step]; rfl

lemma crossing {A B} (hx : Box.Cross Γ.p Γ.d A B) :
    (s.cable A).Epic (s.cable B) 0 (s.cross A B) where
  on hc := by
    rw [h.obj_eq A hc, h.obj_eq B hc]
    exact Table.cross_on ..
  epi hc := (h.ok hc).rf.epi_cross h.mem h.pos.le hx _
  natural {c i q r} hc hq hr := by
    by_cases hi : i = s.y
    · subst i
      obtain ⟨f, hf, e⟩ := h.morph hc hq hr
      rw [e, e]
      exact (h.ok hc).rf.cross_nat h.mem h.pos.le hx
        (h.ok (hc.step _ hq.le)).rf hf.fam _
    · rw [s.cable_map_off hi, s.cable_map_off hi, h.obj_eq A hc, h.obj_eq B hc]
      unfold cross phase
      rw [s.width_step' hi]
      have on := (s.phase c).fam.cross_on Γ.p Γ.d A B s.w
      exact (Arr.id_comp on.tgt).trans (Arr.comp_id on.src).symm

lemma mask [PhaseRF.LocalTheory] (B) {m} (hm : MeasurableSet m) :
    (s.cable B).Hom (s.cable B) 0 (s.loc B m) where
  on hc := by rw [h.obj_eq B hc]; exact PhaseRF.loc_on ..
  natural {c i q r} hc hq hr := by
    by_cases hi : i = s.y
    · subst i
      obtain ⟨f, hf, e⟩ := h.morph hc hq hr
      rw [e]
      exact (((h.ok hc).local h.mem h.pos.le).hom (h.ok (hc.step _ hq.le)) hf _ _
        (hm.preimage Z.continuous_s.measurable)).symm
    · rw [s.cable_map_off hi, h.obj_eq B hc]
      unfold loc phase
      rw [s.width_step' hi]
      rwₒ [Arr.id_comp, Arr.comp_id]

/-- Sliced cable for a pen on S. -/
abbrev sliced (s : Γ.Pin) (F : Pen T W.C) : Cable T W.C :=
  Cable.fromPen {s.y} (F.slice {s.y} s.D)

lemma sliced_sound {F : Pen T W.C} (hex : F.Ex) (hl : F.Linear) (hs : F.supp = s.S)
    {b} (m : ∀ {c}, Above b c → s.width c ∈ F.dom)
    (f : ∀ {c}, Above b c → Γ.place.Flat Γ.d (F.obj (s.width c))) :
    (sliced s F).Sound (Γ.place.Flat Γ.d) {s.y} b where
  rep := by
    have sub : {s.y} ⊆ F.supp := Finset.singleton_subset_iff.mpr (hs.symm ▸ h.memY)
    have n {c} (hc : Above b c) : diag {s.y} c ∈ (F.slice {s.y} s.D).dom :=
      ⟨width_diag .., m hc⟩
    have e : Above b (fun _ => b+1) := fun _ => lt_add_one _
    exact ⟨_, Cable.rep_fromPen ⟨hex.slice sub _, hl.slice _ _, _, n e⟩ rfl n⟩
  all := f

lemma sound [EvalFlatTheory] (B) :
    (s.cable B).Sound (Γ.place.Flat Γ.d) {s.y} 0 := by
  have d := h.prep.vertical_pd B s.w
  have f := s.v.vertical_bun B s.w
  apply h.sliced_sound (d.ex.red _ _ f) (d.linear.red _ _) d.supp
    (fun hc => d.mem (h.dp hc).toPD)
  exact fun hc => Γ.place.flat_red h.pos.le (f (d.mem (h.dp hc).toPD))

omit h in
lemma sliced_hom {s : Γ.Pin} {F G : Pen T W.C} {a D} (ha : F.HomOn G a D)
    {f b} (m : ∀ {c}, Above b c → s.width c ∈ D)
    (e : ∀ {c}, Above b c → f c = a (s.width c)) :
    (sliced s F).Hom (sliced s G) b f where
  on hc := by rw [e hc]; exact ha.on (m hc)
  natural {c i q r} hc hq hr := by
    have hc' := hc.step i hq.le
    rw [e hc, e hc']
    dsimp only [sliced, Cable.fromPen]
    split
    · rename_i hi
      rw [← diag_step hi]
      exact ha.natural (m hc) (m hc') (by simpa [width, diag_step hi])
    · rename_i hi
      rw [s.width_step' (by simpa using hi)]
      exact (Arr.id_comp (ha.on (m hc)).tgt).trans (Arr.comp_id (ha.on (m hc)).src).symm

variable [EvalFlatTheory] [VMark.VerticalTheory] [W.TorComplete]

lemma packet (B g) : ∃ Q : Cable T W.C,
    Q.Sound (Γ.place.Flat Γ.d) {s.y} 1 ∧ (s.cable B).Hom Q 1 (s.proj B g) := by
  let F := s.v.vertical B s.w
  let D := VMark.packetTail s.S s.y 1
  let X := s.v.packetKer B s.w s.y g 1
  let G := (F.over D).specQ Γ.place Γ.d X
  have cuts := h.prep.packetCuts (h.primes .E)
  have pec : F.PEC D X := cuts.pec h.memY B s.w g 1
  have spec : F.SpecPEC D X Γ.place Γ.d :=
    h.prep.packet_spec (h.primes .E) h.mem h.pos.le h.memY B s.w g 1
  have dp {c} (hc : Above 1 c) := h.dp (hc.mono zero_le_one)
  have m {c} (hc : Above 1 c) : s.width c ∈ D :=
    (dp hc).mem_dpHull (by rw [h.diagonal]; exact_mod_cast hc s.y)
  refine ⟨sliced s G, ?_, sliced_hom spec.flat.proj m ?_⟩
  · apply h.sliced_sound spec.quotient.ex spec.quotient.linear h.prep.pd.supp m
    intro c hc
    exact Γ.place.flat_spec_quot h.pos.le ((W.extended _).dom
      ⟨pec.sound.all (m hc), pec.flat.le (m hc)⟩)
  · intro c hc
    change s.proj B g c = (Γ.place.red Γ.d (F.obj (s.width c))).proj
      (Γ.place.spec Γ.d (F.obj (s.width c)) (s.v.packetKer _ _ _ _ _ _))
    unfold F
    rw [cuts.dp h.memY (dp hc), h.vert_obj B (hc.mono zero_le_one)]
    rfl

lemma strung [PhaseRF.LocalTheory] : s.Strung where
  valid := h
  obj := h.obj_eq
  sound := h.sound
  grows := h.grows
  comm hc := h.prep.commutes (h.dp hc)
  compatible := h.compatible
  cross := h.crossing
  mask := h.mask
  packet := h.packet

end Valid

public theorem verticalTheory
    [EvalFlatTheory] [VMark.VerticalTheory] [PhaseRF.BridgeTheory] [PhaseRF.LocalTheory] :
    VerticalTheory where
  setup _ := shuttle_of_strung (fun _ h => h.strung)

end OAI.NumberTheory.BSD.RADCOM.Braid.Setup.Pin
