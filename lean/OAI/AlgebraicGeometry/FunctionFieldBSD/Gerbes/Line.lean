module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Cover
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Gerb
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# Line bundles as twisted lines

`X.tl` includes Zariski line bundles in TL, with zero curvature.
`reg_tl` identifies sections strictly.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}}

lemma eval_v_eq_of_regAt (s : X.Raw) (p : X.GeomPt) (h : X.RegAt p.center s) :
    p.r1 (X.v1 (X.rawR0 s)) = p.r1 (X.v0 (X.rawR0 s)) := by
  obtain ⟨U, hp, hs⟩ := h.exists_regOn
  obtain ⟨q,rfl⟩ := geomPt_push_exists U.ι p (by rwa [U.range_ι])
  rw [← R1.cart, U.ι.r1_v1, U.ι.r1_v0, U.ι.r0_rawR0]
  rw [v_rawR0.mpr (fun y _ ↦ RegAt.map U.ι y (hs _ y.property))]

lemma exists_rawR0_of_local {s : X.R0}
    (h : ∀ x, ∃ (U : X.Opens), x ∈ U ∧ ∃ t, U.toScheme.rawR0 t = U.ι.r0 s) :
    ∃ t, X.rawR0 t = s := by
  have H (x : X) : ∃ t : X.Raw, ∀ p : X.GeomPt, p.center = x →
      p.r0 (X.rawR0 t) = p.r0 s := by
    obtain ⟨U,hx,u,hu⟩ := h x
    obtain ⟨t,rfl⟩ := U.ι.rawMap_surjective u
    rw [← U.ι.r0_rawR0] at hu
    refine ⟨t, ?_⟩
    rintro p rfl
    obtain ⟨q,rfl⟩ := geomPt_push_exists U.ι p (by rwa [U.range_ι])
    rw [← R0.cart, hu]
  choose t ht using H
  exact ⟨fun x ↦ t x x, R0.ext fun p ↦ by
    rw [← ht _ p rfl, eval_rawR0, eval_rawR0]⟩

def rawTL (X : Scheme.{0}) : X.Rawˣ →* X.TL := X.prTL.comp (Units.map X.rawR0.toMonoidHom)

lemma reg_rawTL (u : X.Rawˣ) : (X.rawTL u).Reg (X.rawR0 u.val) :=
  reg_prTL (Units.map X.rawR0.toMonoidHom u)

lemma eval_rawTL_regAt {L : X.Line} (p : X.GeomPt) {u v : X.Rawˣ}
    (hu : L.RegAt p.center u.val) (hv : L.RegAt p.center v.val) :
    p.r1 (X.rawTL u).mat = p.r1 (X.rawTL v).mat := by
  have e := eval_v_eq_of_regAt _ p (hv.frame_iff'.mp hu)
  have d : p.r1 (X.rawTL (v⁻¹ * u)).mat = 1 := by
    apply (((v⁻¹ * u).isUnit.map X.rawR0).map X.v0 |>.map p.r1).mul_right_cancel
    have h := reg_rawTL (v⁻¹ * u)
    unfold TL.Reg at h
    rw [one_mul, ← map_mul, ← h]
    exact e
  conv_lhs => rw [← show v * (v⁻¹ * u) = u by simp]
  rw [map_mul, map_mul, map_mul, d, mul_one]

theorem exists_tl (L : X.Line) :
    ∃ t : X.TL, ∀ (p : X.GeomPt) (u : X.Rawˣ), L.RegAt p.center u.val →
      p.r1 t.mat = p.r1 (X.rawTL u).mat := by
  choose u hu using L.exists_frame'
  let s : X.R1 := R1.mk fun p ↦ p.r1 (X.rawTL (u p.center)).mat
  have hs : IsUnit s := R1.isUnit_iff.mpr fun p ↦ by
    rw [r1_mk]; exact (TL.isUnit _).map p.r1
  refine ⟨TL.ofUnit hs.unit, fun p v hv ↦ ?_⟩
  change p.r1 s = _
  rw [r1_mk]; exact eval_rawTL_regAt p (hu _) hv

def tl (X : Scheme.{0}) : X.Line →* X.TL where
  toFun L := (exists_tl L).choose
  map_one' := TL.ext (R1.ext fun p ↦ by
    rw [(exists_tl _).choose_spec p 1 (LineBundle.regAt_one ..), map_one])
  map_mul' L M := TL.ext (R1.ext fun p ↦ by
    obtain ⟨u,hu⟩ := L.exists_frame' p.center
    obtain ⟨v,hv⟩ := M.exists_frame' p.center
    rw [map_mul, map_mul,
      (exists_tl _).choose_spec p u hu, (exists_tl _).choose_spec p v hv,
      (exists_tl _).choose_spec p (u*v) (hu.mul hv), map_mul, map_mul, map_mul])

lemma eval_tl (p : X.GeomPt) {L : X.Line} {u : X.Rawˣ}
    (hu : L.RegAt p.center u.val) : p.r1 (X.tl L).mat = p.r1 (X.rawTL u).mat :=
  (exists_tl L).choose_spec p u hu

lemma tl_principalLine (u : X.Rawˣ) :
    X.tl (X.principalLine u) = X.prTL (Units.map X.rawR0.toMonoidHom u) :=
  TL.ext <| R1.ext fun p ↦ eval_tl p (X.reg_principalLine u _)

lemma Hom.tlMap_rawTL (f : X ⟶ Y) (u) :
    f.tlMap (Y.rawTL u) = X.rawTL (Units.map f.rawMap.toMonoidHom u) := by
  rw [rawTL, rawTL, MonoidHom.comp_apply, MonoidHom.comp_apply, tlMap_prTL]
  exact congrArg X.prTL (Units.ext (f.r0_rawR0 u.val))

@[simp] lemma Hom.tlMap_tl (f : X ⟶ Y) (L : Y.Line) :
    f.tlMap (Y.tl L) = X.tl (f.lineMap L) := by
  refine TL.ext (R1.ext fun p ↦ ?_)
  obtain ⟨u,hu⟩ := L.exists_frame' (p.push f).center
  have hv : (f.lineMap L).RegAt p.center (Units.map f.rawMap.toMonoidHom u).val :=
    hu.pull f p.center
  rw [eval_tl p hv, ← tlMap_rawTL, mat_tlMap, mat_tlMap,
    eval_r1, eval_r1, eval_tl _ hu]

lemma line_local (L : X.Line) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ u, U.ι.lineMap L = U.toScheme.principalLine u := by
  obtain ⟨u,h⟩ := L.exists_frame' x
  obtain ⟨U,hx,hu⟩ := h.exists_regOn
  change X.Opens at U
  exact ⟨U,hx, Units.map U.ι.rawMap.toMonoidHom u, hu.pull_ι.eq_principalLine⟩

@[simp] lemma curv_tl (L : X.Line) : (X.tl L).curv = 1 := by
  refine Gerb.ext <| R2.ext_etale fun x ↦ ?_
  obtain ⟨U,hx,u,hu⟩ := line_local L x
  refine ⟨_,U.ι, inferInstance, by rwa [U.range_ι], ?_⟩
  rw [← Hom.mat_gerbMap, ← Hom.mat_gerbMap, ← Hom.curv_tlMap, map_one U.ι.gerbMap,
    Hom.tlMap_tl, hu, tl_principalLine, curv_prTL]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.tl {L : X.Line} {s : X.Raw}
    (h : L.Reg s) : (X.tl L).Reg (X.rawR0 s) := by
  unfold TL.Reg
  refine R1.ext fun p ↦ ?_
  obtain ⟨u,hu⟩ := L.exists_frame' p.center
  let y := (u⁻¹).val * s
  have d := eval_v_eq_of_regAt y p (hu.frame_iff'.mp (h _))
  rw [show s = u.val * y by simp [y]]
  have e := reg_rawTL u
  unfold TL.Reg at e
  simp only [map_mul, eval_tl p hu, d, e, mul_assoc]

private lemma exists_raw_of_frame {L : X.Line} {u : X.Rawˣ} (hu : L.Reg u.val)
    {s} (h : (X.tl L).Reg s) : ∃ t, L.Reg t ∧ X.rawR0 t = s := by
  have hi : L⁻¹.Reg (u⁻¹).val := hu.inv
  have d := hi.tl.mul h
  rw [map_inv, inv_mul_cancel, TL.reg_one] at d
  obtain ⟨z,hz,e⟩ := v_eq_raw_iff.mp d
  refine ⟨z * u.val, hu.left_mul' (fun x ↦ hz x trivial), ?_⟩
  rw [map_mul, e, mul_comm, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

lemma reg_tl {L : X.Line} {s} :
    (X.tl L).Reg s ↔ ∃ t, L.Reg t ∧ X.rawR0 t = s := by
  refine ⟨fun h ↦ ?_, by rintro ⟨_,ht,rfl⟩; exact ht.tl⟩
  have loc (x : X) : ∃ (U : X.Opens), x ∈ U ∧
      ∃ t, (U.ι.lineMap L).Reg t ∧ U.toScheme.rawR0 t = U.ι.r0 s := by
    obtain ⟨U,hx,u,hu⟩ := line_local L x
    have d := h.pull U.ι
    rw [Hom.tlMap_tl,hu] at d
    refine ⟨U,hx,?_⟩
    rw [hu]
    exact exists_raw_of_frame (reg_principalLine _ u) d

  obtain ⟨v,rfl⟩ := exists_rawR0_of_local (s := s) fun x ↦
    let ⟨U,hx,t,_,e⟩ := loc x
    ⟨U,hx,t,e⟩
  refine ⟨v, fun x ↦ ?_, rfl⟩
  obtain ⟨U,hx,t,ht,e⟩ := loc x
  rw [U.ι.r0_rawR0] at e
  rw [U.toScheme.rawR0_injective e] at ht
  exact (LineBundle.reg_pull_ι U).mp ht hx

@[simp] lemma reg_tl_raw {L : X.Line} {s} :
    (X.tl L).Reg (X.rawR0 s) ↔ L.Reg s := by
  simp [reg_tl,X.rawR0_injective.eq_iff]

lemma tl_injective (X : Scheme.{0}) : Function.Injective X.tl :=
  (injective_iff_map_eq_one X.tl).mpr fun L h ↦ by
    have e : L.Reg (1 : X.Rawˣ).val := by
      rw [← reg_tl_raw,h, TL.reg_one, Units.val_one, map_one, map_one, map_one]
    rw [e.eq_principalLine, map_one]

lemma tl_iso_iff {L M : X.Line} : (X.tl L).Isomorphic (X.tl M) ↔ L.Isomorphic M := by
  constructor
  · rintro ⟨u,hu⟩
    rw [← map_div] at hu
    obtain ⟨v,hv,e⟩ := reg_tl.mp (TL.reg_unit.mpr hu)
    have hv' : IsUnit v := IsUnit.of_map X.rawR0 v (e.symm ▸ u.isUnit)
    refine ⟨hv'.unit, ?_⟩
    rw [← LineBundle.Reg.eq_principalLine (u := hv'.unit) hv, div_mul_cancel]
  · rintro ⟨u,rfl⟩
    exact ⟨Units.map X.rawR0.toMonoidHom u, by rw [map_mul, mul_div_cancel_right, tl_principalLine]⟩

end AlgebraicGeometry.Scheme
