module

public import OAI.NumberTheory.BSD.C07.Payload.Form
public import OAI.NumberTheory.BSD.C07.Payload.Comparison
public import OAI.NumberTheory.BSD.C07.Payload.Pick
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI

/-!
# Focusing on a pair of axes

We insert the standard pair of axes into the studio (`Lens`).
Pulling back the studio module gives a portrait module tensored with
a spectator. The identification is by split comparisons on a diagonal
tail; also the masked diagonal cuts correspond, giving mixed entry
comparison for forms. This proves `FormAPI`.
-/

public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

/-! ## Settings -/

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z' J : Scope}
variable (W : Studio κ η Y Z' J) (D : Kit S E G κ)

namespace Studio

/-- Settings for testing the form. -/
structure Focus where
  cost : ℝ
  y : Y
  j : η
  a : κ → ℚ
  c : η → ℚ
  τ : Dyad
  l : ℝ
  e : ℝ
  hw : W.Valid
  hD : D.Valid cost
  fit : (W.pair D).Fit a c
  slope : W.B.band.upper ≤ l
  threshold : 0 < e
  cap : e ≤ (W.pair D).cap a c (W.view.e y) j

namespace Focus

variable {W D} (F : W.Focus D)
local notation "C" => W.pair D

include F in
theorem valid : (W.pair D).Valid := F.hw.pair F.hD

@[expose] section

abbrev i := W.view.e F.y
abbrev z := W.z F.j
abbrev d₀ := F.a F.i
abbrev r₀ := F.c F.j

def port : Portrait κ := ⟨W.B,W.w,F.i,F.a,F.τ,F.l,F.e⟩

theorem valid_port : F.port.Valid :=
  ⟨fun k _ => F.fit.vert.pos k, F.slope, F.threshold⟩

theorem fit_port : F.port.Fit F.d₀ F.r₀ :=
  ⟨F.fit.vert.pos _, F.fit.horiz _, F.cap⟩

abbrev b (d : ℚ) : κ → ℚ := F.port.fill d

open Classical
def row (r : ℚ) : η → ℚ := Function.update F.c F.j r

def rest : {k // k ≠ F.j} → ℚ := fun k => F.c k

theorem b_eq [DecidableEq κ] (d : ℚ) :
    F.b d = Function.update F.a F.i d := F.port.fill_eq d

theorem bi (d) : F.b d F.i = d := F.port.fill_i d

theorem b_self : F.b F.d₀ = F.a := F.port.fill_self

theorem row_j (r) : F.row r F.j = r := Function.update_self ..

theorem row_self : F.row F.r₀ = F.c := Function.update_eq_self ..

theorem row_ne (r) {k} (hk : k ≠ F.j) : F.row r k = F.c k :=
  Function.update_of_ne hk ..

theorem row_step (r r') : AxisStep F.j (F.row r) (F.row r') :=
  fun _ hk => (F.row_ne r hk).trans (F.row_ne r' hk).symm

theorem fits_y : F.y.val.Fits .E := F.hw.view.uni.fits F.y.property
theorem fits_z : F.z.val.Fits .E := F.hw.uni.fits F.z.property

def lens : Lens J where
  y := F.y.val
  z := F.z.val
  y_mem := F.hw.parts.left F.y.property
  z_mem := F.hw.parts.right F.z.property
  y_fits := F.fits_y
  z_fits := F.fits_z
  ne := fun he => Finset.disjoint_left.mp F.hw.parts.disj F.y.property (he.symm ▸ F.z.property)
  base := (C).wt F.a F.c - F.y.val.w F.d₀ - F.z.val.w F.r₀
  valid := (F.valid.good_wt.sub (.w (F.hw.parts.left F.y.property) F.fits_y.div)).sub
    (.w (F.hw.parts.right F.z.property) F.fits_z.div)

abbrev Θ (d r : ℚ) := F.lens.insert.wt (Portrait.wt d r)

theorem Θ_eq (d r) : F.Θ d r = (C).wt (F.b d) (F.row r) := by
  rw [Θ, Lens.insert_wt, row, Coupled.wt_update_z, b_eq]
  change _ = (C).wt (Function.update F.a ((C).view.e F.y) d) _ + _
  rw [Coupled.wt_update_y, Axis.w_sub, Axis.w_sub]
  change F.y.val.w d + F.z.val.w r +
    ((C).wt F.a F.c - F.y.val.w F.d₀ - F.z.val.w F.r₀) =
      _ + (F.y.val.w d - F.y.val.w F.d₀) + (F.z.val.w r - F.z.val.w F.r₀)
  abel

theorem Θ_base : F.Θ F.d₀ F.r₀ = (C).wt F.a F.c := by
  rw [Θ_eq, b_self, row_self]

abbrev board (d r : ℚ) := (C).board (F.b d) (F.row r)

abbrev diag := (C).diag F.i F.j F.τ F.l F.e

abbrev spectator := horizObj S.coord F.rest

theorem board_rest (d r) : (F.board d r).rest F.j = F.rest :=
  funext fun k => F.row_ne r k.property

def pick (d r : ℚ) :
    (F.board d r).obj ≅ᵦ (F.port.board D d r).obj ⊗ᵦ F.spectator :=
  (F.board d r).pick F.j (F.row_j r) (F.board_rest d r)

theorem pick_cut (d r s) :
    (F.pick d r).fiber.cut
      ((W.boardProj D s (F.b d) (F.row r)).comap
        (OrderDual.ofDual ((F.board d r).diag (.axis F.i) F.j F.τ F.l F.e))) =
      F.spectator.fiber.tensRight.cut
        ((F.port.boardProj D s d r).comap (OrderDual.ofDual (F.port.boardDiag D d r))) :=
  (F.board d r).pick_mask_diag F.j (F.row_j r) (F.board_rest d r)
    (D.mask _) s (.axis F.i) F.τ F.l F.e

theorem vol [BoardAPI] : F.spectator.fiber.vol = widthMinor F.c F.j := by
  cases nonempty_fintype {k // k ≠ F.j}
  change (horizObj S.coord F.rest).rank = widthProd F.rest
  rw [rank_horizObj S (c := F.rest) (fun k => F.fit.horiz _), widthProd_eq]

end

local notation "v" => vAxis Color.E
local notation "hax" => hAxis Color.E

open Horiz

variable {d d' r r' : ℚ}

theorem pick_vert (x : (geoMarkAlg E .E).Lbl Unit) (hx : x.qwt = d' - d) :
    (F.pick d' r).hom ∘ᵦ
      (C).yOp F.y (F.b d) (F.b d') (F.row r) (key F.y x) =
    F.port.yOp D d d' r (key v x) ⊗ₕᵦ F.spectator.id ∘ᵦ (F.pick d r).hom := by
  have he : x.qwt = F.b d' F.i - F.b d F.i := by rw [bi, bi, hx]
  have ha : D.act.arrow F.y F.i (F.b d) (F.b d') (key F.y x) =
      D.act.arrow v F.i (F.b d) (F.b d') (key v x) :=
    (D.act.arrow_key F.fits_y x he).trans (D.act.arrow_key fits_vAxis x he).symm
  unfold Portrait.yOp
  erw [← ha]
  exact (F.board d r).pick_vert F.j (F.row_j r) (F.board_rest d r)
    (.diag (F.b d')) ((C).vertOp F.y (F.b d) (F.b d') (key F.y x))

theorem pick_horiz [GeoMarkAlg] [PlainAPI] [UnaryAPI] [OKAPI] [MarkAPI]
    (x : (geoMarkAlg E .E).Lbl Unit) (hx : x.qwt = r' - r) :
    (F.pick d r').hom ∘ᵦ
      (C).zOp F.j (F.b d) (F.row r) (F.row r') (key F.z x) =
    F.port.zOp D d r r' (key hax x) ⊗ₕᵦ F.spectator.id ∘ᵦ (F.pick d r).hom := by
  have hc : (hax).color = F.z.val.color := F.fits_z.color.symm
  have hr : RatBlock (FMat.single hax F.z.val 1) := by
    rw [← FMat.rowAt_single]
    exact (F.z.val.agRow (t := true)).toRatRow.rowAt hc
  have hk := fits_hAxis.pullM_key F.fits_z hr (fun _ => by simp [FMat.single_apply, eq_comm]) x
  have op := horizOp_rename S.coord (a := fun _ => r) (b := fun _ => r')
    (k := ()) rfl F.fits_z.div hc (fun _ h => (h rfl).elim)
    (show key hax x ∈ marks E ((hax).w (r' - r)) from hx ▸ fits_hAxis.key_mem x)
  rw [hk] at op
  unfold Portrait.zOp
  rw [← op]
  exact (F.board d r).pick_op F.j (F.board d r') (F.row_j r) (F.row_j r')
    (F.board_rest d r) (F.board_rest d r') (F.board d r).vert.id F.fits_z.div (key F.z x)

/-! ## Composing three splittings -/

section
omit [RFClosed]
variable {A : AC} [A.Tensor]
variable {X Y₁ U V K X' Y₁' U' V' : A.Bundle}
variable (p : X ≅ᵦ U) (q : Y₁ ≅ᵦ V) (e : U ≅ᵦ V ⊗ᵦ K)

def bridge : X.fiber ≅ₒ Y₁.fiber ⊗ₒ K.fiber :=
  (p.fiber.trans e.fiber).trans (K.fiber.tensRight.mapIso q.fiber.symm)

theorem bridge_nat (p' : X' ≅ᵦ U') (q' : Y₁' ≅ᵦ V') (e' : U' ≅ᵦ V' ⊗ᵦ K)
    (x : X ⟶ᵦ X') (y : Y₁ ⟶ᵦ Y₁') (s : U ⟶ᵦ U') (t : V ⟶ᵦ V')
    (hx : p'.hom ∘ᵦ x = s ∘ᵦ p.hom) (hy : q'.hom ∘ᵦ y = t ∘ᵦ q.hom)
    (hst : e'.hom ∘ᵦ s = t ⊗ₕᵦ K.id ∘ᵦ e.hom) :
    (bridge p' q' e').hom ∘ₒ x.fiber =
      y.fiber ⊗ₕ K.fiber.id ∘ₒ (bridge p q e).hom := by
  have hx' : Sq p.fiber.hom p'.fiber.hom x.fiber s.fiber :=
    ⟨congrArg AC.Bundle.Hom.fiber hx⟩
  have hy' : Sq q.fiber.hom q'.fiber.hom y.fiber t.fiber :=
    ⟨congrArg AC.Bundle.Hom.fiber hy⟩
  have he' : Sq e.fiber.hom e'.fiber.hom s.fiber (t.fiber ⊗ₕ K.fiber.id) := by
    have h := congrArg AC.Bundle.Hom.fiber hst
    rw [AC.Bundle.Hom.comp_fiber, AC.Bundle.Hom.comp_fiber, AC.Bundle.Hom.tens_fiber] at h
    exact ⟨h⟩
  exact ((hx'.vert he').vert (hy'.vinv.tens (Sq.vid _))).w

theorem bridge_cut (x : X.Cut) (y : Y₁.Cut) {u : U.Cut} {w : V.Cut}
    (hx : p.fiber.cut x = u) (hy : q.fiber.cut y = w)
    (he : e.fiber.cut u = K.fiber.tensRight.cut w) :
    (bridge p q e).cut x = K.fiber.tensRight.cut y := by
  rw [bridge, Iso.trans_cut, Iso.trans_cut, hx, he, ← hy]
  exact (K.fiber.tensRight.cut_map q.fiber.symm.hom (q.fiber.cut y)).symm.trans
    (congrArg _ (q.fiber.symm_cut_cut y))

end

/-! ## On the diagonal tail -/

open Portrait (wt)

theorem portFit (hd : F.d₀ ≤ d) (hr : F.r₀ ≤ r) :
    F.port.Fit d r :=
  F.fit_port.mono hd hr

theorem pairFit (hd : F.d₀ ≤ d) (hr : F.r₀ ≤ r) :
    (C).Fit (F.b d) (F.row r) := by
  classical
  rw [F.b_eq]
  exact (F.fit.update_y F.y (F.portFit hd hr).d_pos).update_z F.j (F.portFit hd hr).c_pos

variable [AmbientAPI]

section

variable (hd : F.d₀ ≤ d) (hr : F.r₀ ≤ r)

include hd hr

def p : (C).F.eval (F.Θ d r) ≅ᵦ (F.board d r).obj :=
  F.valid.split' (F.pairFit hd hr) (F.Θ_eq d r)

def q : (F.port.pair D).F.eval (wt d r) ≅ᵦ (F.port.board D d r).obj :=
  F.valid_port.splitIso F.hD (F.portFit hd hr).d_pos (F.portFit hd hr).c_pos

def iso : (C).F.gen.eval (F.Θ d r) ≅ₒ
    (F.port.pair D).F.gen.eval (wt d r) ⊗ₒ F.spectator.fiber :=
  bridge (F.p hd hr) (F.q hd hr) (F.pick d r)

variable [MosaicAPI] [CoupledCutsAPI]

theorem pict :
    W.PictureAt D (F.b d) (F.row r) (F.Θ d r) F.diag
      ((F.board d r).diag (.axis F.i) F.j F.τ F.l F.e) := by
  apply Picture.atWt _ (F.Θ_eq d r)
  apply (F.hw.mosaic F.hD).picture_diag (F.pairFit hd hr) _ _ _ F.slope
  rw [Coupled.cap, bi, row_j]
  exact (F.portFit hd hr).cap

theorem iso_cut (s) :
    (F.iso hd hr).cut ((W.through D s F.diag).eval (F.Θ d r)) =
      F.spectator.fiber.tensRight.cut ((F.port.through D s).eval (wt d r)) :=
  bridge_cut (F.p hd hr) (F.q hd hr) (F.pick d r) _ _
    ((F.pict hd hr).map_through s)
    ((F.valid_port.picture F.hD (F.portFit hd hr)).map_through s)
    (F.pick_cut d r s)

end

variable [CoupledActAPI] [GeoMarkAlg]

theorem vert (hd : F.d₀ ≤ d) (hd' : F.d₀ ≤ d') (hr : F.r₀ ≤ r)
    (x : (geoMarkAlg E .E).Lbl Unit) (hx : x.qwt = d' - d) :
    (F.iso hd' hr).hom ∘ₒ (C).F.gen.act _ _ (key F.y x) =
      (F.port.pair D).F.gen.act _ _ (key v x) ⊗ₕ F.spectator.fiber.id ∘ₒ
        (F.iso hd hr).hom := by
  refine bridge_nat (F.p hd hr) (F.q hd hr) (F.pick d r)
    (F.p hd' hr) (F.q hd' hr) (F.pick d' r)
    ((C).F.act _ _ (key F.y x)) ((F.port.pair D).F.act _ _ (key v x))
    _ _ ?_ ?_ (F.pick_vert x hx)
  · refine (C).splitMap'_act (F.Θ_eq d r) (F.Θ_eq d' r)
      (F.valid.acts.y (F.pairFit hd hr) (F.pairFit hd' hr) (F.port.fill_step d d') ?_)
    change _ ∈ marks E (F.y.val.w (F.b d' F.i - F.b d F.i))
    rw [bi, bi, ← hx]
    exact F.fits_y.key_mem x
  · exact F.valid_port.split_y F.hD (F.portFit hd hr).d_pos (F.portFit hd' hr).d_pos
      (F.portFit hd hr).c_pos (hx ▸ fits_vAxis.key_mem x)

variable [PlainAPI] [UnaryAPI] [OKAPI] [MarkAPI]

theorem horiz (hd : F.d₀ ≤ d) (hr : F.r₀ ≤ r) (hr' : F.r₀ ≤ r')
    (x : (geoMarkAlg E .E).Lbl Unit) (hx : x.qwt = r' - r) :
    (F.iso hd hr').hom ∘ₒ (C).F.gen.act _ _ (key F.z x) =
      (F.port.pair D).F.gen.act _ _ (key hax x) ⊗ₕ F.spectator.fiber.id ∘ₒ
        (F.iso hd hr).hom := by
  refine bridge_nat (F.p hd hr) (F.q hd hr) (F.pick d r)
    (F.p hd hr') (F.q hd hr') (F.pick d r')
    ((C).F.act _ _ (key F.z x)) ((F.port.pair D).F.act _ _ (key hax x))
    _ _ ?_ ?_ (F.pick_horiz x hx)
  · refine (C).splitMap'_act (F.Θ_eq d r) (F.Θ_eq d r')
      (F.valid.acts.z (F.pairFit hd hr) (F.pairFit hd hr') (F.row_step r r') ?_)
    rw [row_j, row_j, ← hx]
    exact F.fits_z.key_mem x
  · exact F.valid_port.split_z F.hD (F.portFit hd hr).d_pos (F.portFit hd hr).c_pos
      (F.portFit hd hr').c_pos (hx ▸ fits_hAxis.key_mem x)

def comparison :
    F.lens.Comparison (C).F.gen (F.port.pair D).F.gen F.spectator.fiber F.d₀ F.r₀ where
  iso hd hr := F.iso hd hr
  vert hd hd' hr _ hs := by
    rw [← fits_vAxis.key_keyOut hs, F.lens.pull_key_v]
    exact F.vert hd hd' hr _ (qwt_keyOut ..)
  horiz hd hr hr' _ hs := by
    rw [← fits_hAxis.key_keyOut hs, F.lens.pull_key_h]
    exact F.horiz hd hr hr' _ (qwt_keyOut ..)

variable [MosaicAPI] [CoupledCutsAPI]

theorem comparison_matches (s) :
    F.comparison.Matches (W.through D s F.diag) (F.port.through D s) :=
  fun hd hr => F.iso_cut hd hr s

/-! ## Reading mixed entries -/

variable [VoiceBuildAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [AG.EncodeAPI]
variable [BoardAPI] [Probes.API] [Probes.SubstAPI]
variable {P : Probes E S.A.N}

theorem form_entry (hp : P.Good S.k.N) (s) :
    (W.form D P s F.diag ((C).wt F.a F.c)).entry F.y F.z =
      widthMinor F.c F.j • (F.port.form D P s (wt F.d₀ F.r₀)).entry v hax := by
  rw [← F.vol, ← F.Θ_base]
  have p := F.pict le_rfl le_rfl
  have w := Portrait.wt_good F.d₀ F.r₀
  obtain ⟨e,_⟩ := F.comparison.compare
  have ha := F.lens.entry_of_iso hp.gen w p.regular.linear p.good_gen
    (F.valid_port.regular F.hD) ⟨e⟩
  have hb := F.lens.entry_of_iso hp.gen w (p.regular_through s).linear (p.good_through s)
    (F.valid_port.regular_through F.hD s)
    (Lens.Comparison.Matches.compare (c := F.comparison) (F.comparison_matches s))
  rw [Portrait.form, form, form, QPair.entry, QPair.entry, QPair.sub_apply, QPair.sub_apply,
    smul_sub]
  exact congrArg₂ (· - ·) ha hb

theorem yz (hp : P.Good S.k.N) {γ} (hc : D.Calibrated P γ) {s} (hs : MeasurableSet s) :
    (W.form D P s F.diag ((C).wt F.a F.c)).entry F.y F.z =
      (widthMinor F.a F.i * widthMinor F.c F.j) •
        ∫ z in s, z.scale γ ∂(D.law.coneMoment W.B F.l F.e) := by
  rw [F.form_entry hp s, hc.mix_wt F.hD hp F.valid_port hs, smul_smul, mul_comm]
  rfl

end Focus
end Studio

theorem formAPI [AmbientAPI] [CoupledActAPI] [CoupledCutsAPI] [BoardAPI] [MosaicAPI]
    [LengthAPI] [GeoMarkAlg] [Horiz.PlainAPI] [Horiz.UnaryAPI] [Horiz.OKAPI] [MarkAPI]
    [VoiceBuildAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [AG.EncodeAPI]
    [EP.EulerAPI] [Probes.API] [Probes.SubstAPI] : FormAPI where
  moments hw hD hp hc _ hs a c hf y j τ l e hl he he' := {
    yy := hw.form_yy hD hp hs hf y j τ hl he'
    zz := hw.form_zz hD hp hs hf _ j τ hl he'
    yz := Studio.Focus.yz ⟨_,y,j,a,c,τ,l,e,hw,hD,hf,hl,he,he'⟩ hp hc hs
  }

end OAI.NumberTheory.BSD.C07
