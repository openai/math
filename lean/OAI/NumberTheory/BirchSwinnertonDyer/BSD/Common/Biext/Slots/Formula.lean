module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TraceFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Stairs

/-!
# Slot formula

We construct the frame rotor of Stairs by coloring each slot with a frame.
The trace identity gives its total, also for the boundary rotor after
restriction when the local tuple of frames is given. This proves the
cyclic evaluation formula.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory

namespace Biext.Slots
open GS Stairs

variable {K L : Type} [Field K] [Field L]
variable {A B E D : AV K} {n : ℕ} [NeZero n]
    {P : Biext A.toGS B.toGS} {Q : Biext E.toGS D.toGS}
    {χ : GalAbs K →ₜ* Multiplicative (ZMod n)}
    (S : Slots P Q χ)
local notation "I" => ZMod n
local notation "Ω" => AlgebraicClosure

structure Page (x : A.galPts.Z1) (u : B.galPts.Z1) where
  h : (Q.obj (algebraMap K K)).E
  left : S.Left ((Q.obj _).fst h) x
  right : S.Right ((Q.obj _).snd h) u

abbrev adjoint (i) := Classical.choice (S.adj i)

namespace Page
variable {S} {x : A.galPts.Z1} {u : B.galPts.Z1} (T : S.Page x u)

abbrev high : Q.geom.E := Q.map (algebraMap K (Ω K)) rfl T.h
def v := Q.geom.fst T.high
def w := Q.geom.snd T.high

omit [NeZero n] in
abbrev rot (χ : GalAbs K →ₜ* Multiplicative (ZMod n)) (σ) := (χ σ).toAdd
local notation "m" => rot χ

omit [NeZero n] in
lemma m_mul (σ τ : GalAbs K) : (m) (σ * τ) = (m) σ + (m) τ :=
  congrArg _ (map_mul χ σ τ)

lemma act_high (σ) : Q.act σ T.high = T.high := by
  let i := Algebra.ofId K (Ω K)
  change Q.space.mapPts σ.toAlgHom (Q.space.mapPts i T.h) = Q.space.mapPts i T.h
  rw [Sch.mapPts_mapPts,Subsingleton.elim (σ.toAlgHom.comp i) i]

@[simp] lemma smul_w (σ : GalAbs K) : σ • T.w = T.w := by
  rw [w, ← Q.snd_act,T.act_high]

lemma v_eq : T.v = E.extend K (Ω K) ((Q.obj _).fst T.h) := Q.fst_map ..
lemma w_eq : T.w = D.extend K (Ω K) ((Q.obj _).snd T.h) := Q.snd_map ..

def orbit : Orbit B.toGS u (m) where
  q i := (S.g i).onBase T.w
  eqv σ i := by rw [← NatHom.gal_naturality,T.smul_w,S.gal_g]
  lc := ((IsLocallyConstant.iff_continuous _).mpr χ.continuous).comp _
  add := m_mul
  stairs σ := by
    simp only [Stairs.w, sub_zero,entry,add_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    have hf : ∑ i, (S.g i).onBase T.w = 0 :=
      sum_app_zero S.sum_g (k := .id _) T.w
    rw [hf,smul_zero,zero_add,T.w_eq]
    simp only [ite_smul, one_smul,zero_smul, ← Finset.sum_filter]
    exact T.right σ

def piece (i : I) : Q.geom.E := if i = 0 then T.high else Q.geom.h.zero T.w

@[simp] lemma snd_piece (i) : Q.geom.snd (T.piece i) = T.w := by
  unfold piece; split
  · rfl
  · simp

lemma fst_piece (i) : Q.geom.fst (T.piece i) = if i = 0 then T.v else 0 := by
  unfold piece; split
  · rfl
  · simp

lemma act_piece (σ i) : Q.act σ (T.piece i) = T.piece i := by
  unfold piece; split
  · exact T.act_high _
  · exact (Q.map_h_zero ..).trans (congrArg _ (T.smul_w _))

lemma sum_piece : Q.geom.h.sum T.w T.piece = T.high := by
  apply Q.geom.h.ext_at T.w (by simp) rfl
  rw [Q.geom.h.coord_sum_at]
  simp [piece,apply_ite]

def cut (r i : I) := Q.geom.h.diff (T.piece (i-r)) (T.piece i)

@[simp] lemma snd_cut (r i) : Q.geom.snd (T.cut r i) = T.w := by simp [cut]

lemma fst_cut (σ i) :
    Q.geom.fst (T.cut (m σ) i) = (S.f i).onBase (atZ x σ) := by
  refine Eq.trans ?_ (T.left σ i).symm
  simp [cut,fst_piece,v_eq,sub_eq_zero,rot]

lemma sum_cut (r) : Q.geom.h.sum T.w (T.cut r) = Q.geom.h.zero T.w := by
  apply Q.geom.h.ext_at T.w (by simp) (by simp)
  rw [Q.geom.h.coord_sum_at]
  simp [cut,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight r) (fun i => Q.geom.h.coord _ (T.piece i)))

lemma exists_cell (σ i) :
    ∃! e, P.geom.fst e = atZ x σ ∧
      ((S.adjoint i).onBase).rel e (T.cut (m σ) i) :=
  (S.adjoint i).onBase.back _ _ (T.fst_cut σ i)

def row (σ : GalAbs K) : P.geom.BlochPt T.orbit.q where
  base := atZ x σ
  frame i := (T.exists_cell σ i).exists.choose
  fst i := (T.exists_cell σ i).exists.choose_spec.1
  snd i := ((S.adjoint i).onBase.snd (T.exists_cell σ i).exists.choose_spec.2).trans
    (congrArg _ (T.snd_cut ..))

lemma row_rel (σ i) :
    (S.adjoint i).onBase.rel ((T.row σ).frame i) (T.cut (m σ) i) :=
  (T.exists_cell σ i).exists.choose_spec.2

lemma turn_rel (σ τ i) :
    (S.adjoint i).onBase.rel
      ((turn P T.orbit σ (T.row τ)).frame i) (T.cut (m τ) (i - m σ)) := by
  have : Q.act σ (T.cut (m τ) (i-m σ)) = T.cut (m τ) (i-m σ) := by
    rw [cut,act_h_diff _ _ (by simp),act_piece,act_piece]
  rw [← this]
  refine (S.adjoint (i-m σ)).rel_map (S.adjoint i) _ _ ?_ ?_ (T.row_rel ..)
  · exact (S.gal_f σ _).trans (congrArg _ (sub_add_cancel ..))
  · exact (S.gal_g σ _).trans (congrArg _ (sub_add_cancel ..))

lemma base_row (σ) : (T.row σ).base = atZ x σ := rfl

lemma row_cross (σ τ) :
    T.row (σ*τ) = T.row σ + turn P T.orbit σ (T.row τ) := by
  have hb := atZ_mul x σ τ
  ext i
  · exact hb
  · refine (T.exists_cell (σ*τ) i).unique ⟨(T.row _).fst i,T.row_rel ..⟩
      ⟨((T.row σ + turn P T.orbit σ (T.row τ)).fst i).trans hb.symm, ?_⟩
    have ec : T.cut (m (σ*τ)) i = Q.geom.h.add (T.cut (m σ) i) (T.cut (m τ) (i-m σ)) := by
      apply Q.geom.h.ext_at T.w (by simp) (by simp)
      simp [cut,m_mul, ← sub_sub]
    rw [ec]
    exact (S.adjoint i).onBase.add_h (T.row_rel ..) (T.turn_rel ..)
      ((T.snd_cut ..).trans (T.snd_cut ..).symm)

lemma row_total (σ) :
    (T.row σ).eval 1 = P.geom.v.zero (T.row σ).base := by
  obtain ⟨r,hx,hy⟩ := trace_frame S.adjoint S.sum_f S.sum_g (k := .id _)
    (T.row_rel σ) (T.row σ).fst (T.snd_cut (m σ))
  have e : r = 1 := Q.geom.smul_injective _
    (hy.trans ((T.sum_cut ..).trans (one_smul ..).symm))
  rw [e,one_smul] at hx
  simp [FrameGrid.BlochPt.eval]
  exact hx.symm

open Filter in
lemma row_lc : IsLocallyConstant T.row := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  filter_upwards [T.orbit.lc.eventually_eq σ, (lc_atZ x).eventually_eq σ] with τ he hx
  ext i
  · exact hx
  · have h := T.row_rel τ i
    rw [he] at h
    exact (T.exists_cell σ i).unique ⟨((T.row τ).fst i).trans hx,h⟩ ⟨(T.row σ).fst i,T.row_rel ..⟩

def rotor : Rotor P T.orbit x :=
  ⟨T.row,T.base_row,T.row_total,T.row_cross,T.row_lc⟩

variable [Algebra K L] (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

omit [NeZero n] in
lemma sum_over {G H : GS K} (f : ZMod n → G.HomOver H (Ω K)) [Fintype (ZMod n)]
    (h : ∑ i, f i = 0) :
    ∑ i, (f i).mapOver j = 0 := by
  let r := AddMonoidHom.mk' (fun u : G.HomOver H (Ω K) => u.mapOver j) (NatHom.add_mapOver j)
  change ∑ i, r (f i) = _
  rw [← map_sum,h,map_zero]

lemma shift {G H : GS K} (f : G.HomOver H (Ω K)) (σ : GalAbs L) :
    (f.mapOver j).mapOver (σ.restrictScalars K).toAlgHom =
      (f.gal (GalAbs.restrict j σ)).mapOver j := by
  dsimp only [NatHom.gal]
  rw [NatHom.mapOver_mapOver,NatHom.mapOver_mapOver]
  exact congrArg _ (AlgHom.ext fun x => (GalAbs.restrict_apply j σ x).symm)

abbrev slide (S : Slots P Q χ) (i : I) :
    (P.over (Ω L)).Adjoint (Q.over (Ω L))
      ((S.f i).mapOver j) ((S.g i).mapOver j) :=
  (S.adjoint i).bcMap _ j.comp_algebraMap

local notation "p" => (P.over L)
local notation "q" => (Q.over L)

abbrev high' := Q.lift j T.high
abbrev piece' (i : I) := Q.lift j (T.piece i)
abbrev w' := D.toOver j T.w

@[simp] lemma snd_piece' (i) : (q).geom.snd (T.piece' j i) = T.w' j := by
  rw [piece',snd_lift,snd_piece]

lemma high'_sum : (q).geom.h.sum (T.w' j) (T.piece' j) = T.high' j := by
  rw [high', ← T.sum_piece]
  exact (Q.map_h_sum _ _ T.snd_piece).symm

lemma high'_eq :
    T.high' j = Q.map (algebraMap K (Ω L)) rfl T.h := by
  let i := Algebra.ofId K (Ω K)
  let k := Algebra.ofId K (Ω L)
  change Q.space.mapPts j (Q.space.mapPts i T.h) = Q.space.mapPts k T.h
  rw [Sch.mapPts_mapPts,Subsingleton.elim (j.comp i) k]

lemma v'_eq :
    E.toOver j T.v = E.extend K (Ω L) ((Q.obj _).fst T.h) := by
  rw [v, ← Q.fst_lift j, ← high',T.high'_eq j]
  exact Q.fst_map ..

lemma w'_eq :
    T.w' j = D.extend K (Ω L) ((Q.obj _).snd T.h) := by
  rw [w',w, ← Q.snd_lift j, ← high',T.high'_eq j]
  exact Q.snd_map ..

abbrev bit (χ : GalAbs K →ₜ* Multiplicative (ZMod n)) (σ : GalAbs L) :=
  rot χ (GalAbs.restrict j σ)

structure Edge where
  t : A.pts (Ω L)
  d : ZMod n → (Q.over L).geom.E
  origin : (A.toGS.bc (algebraMap K L)).IsOrigin (A.galResZ1 j x) t
  first (i) : (Q.over L).geom.fst (d i) = ((S.f i).mapOver j).onBase t
  second (i) : (Q.over L).geom.snd (d i) = T.w' j
  gap (σ i) : (Q.over L).geom.h.add (Q.lift j (T.cut (bit j χ σ) i))
    ((Q.over L).act σ (d (i - bit j χ σ))) = d i

namespace Edge
variable {T j} (e : Edge T j)

lemma exists_cell (i) :
    ∃! c, (p).geom.fst c = e.t ∧ (slide j S i).onBase.rel c (e.d i) :=
  (slide j S i).onBase.back _ _ (e.first i)

def J : (p).geom.BlochPt (T.orbit.res j).q where
  base := e.t
  frame i := (e.exists_cell i).exists.choose
  fst i := (e.exists_cell i).exists.choose_spec.1
  snd i := ((slide j S i).onBase.snd (e.exists_cell i).exists.choose_spec.2).trans
    ((congrArg _ (e.second i)).trans ((S.g i).mapOver_naturality j T.w))

lemma rel (i) : (slide j S i).onBase.rel (e.J.frame i) (e.d i) :=
  (e.exists_cell i).exists.choose_spec.2

lemma eqv (σ i) :
    (slide j S i).onBase.rel
      ((p).act σ (e.J.frame (i - bit j χ σ)))
      ((q).act σ (e.d (i - bit j χ σ))) := by
  let r := GalAbs.restrict j σ
  refine (slide j S _).rel_map (slide j S i) _
    (σ.restrictScalars K).toAlgHom.comp_algebraMap ?_ ?_ (e.rel _)
  · exact (shift ..).trans (congrArg (·.mapOver j)
      ((S.gal_f r _).trans (congrArg _ (sub_add_cancel ..))))
  · exact (shift ..).trans (congrArg (·.mapOver j)
      ((S.gal_g r _).trans (congrArg _ (sub_add_cancel ..))))

lemma boundary (σ) :
    T.rotor.localStep j σ + turn (p) (T.orbit.res j) σ e.J = e.J := by
  let U := T.rotor.localStep j σ + turn (p) (T.orbit.res j) σ e.J
  have hb : U.base = e.t := (congrArg (· + _) (e.origin σ)).trans (sub_add_cancel ..)
  ext i
  · exact hb
  · refine (e.exists_cell i).unique ⟨(U.fst i).trans hb,?_⟩ ⟨e.J.fst i,e.rel i⟩
    rw [← e.gap σ i]
    refine (slide j S i).onBase.add_h ?_ (e.eqv σ i) ?_
    · exact (S.adjoint i).rel_map _ _ j.comp_algebraMap rfl rfl (T.row_rel ..)
    · change (q).geom.snd _ = (q).geom.snd _
      rw [snd_lift,T.snd_cut,snd_act,e.second,w',smul_toOver,T.smul_w]

lemma outcome :
    ∃ r : (Ω L)ˣ, (q).geom.h.sum (T.w' j) e.d = r • (q).geom.h.zero (T.w' j) ∧
      ∀ a : Lˣ, Units.map (algebraMap L (Ω L)).toMonoidHom a = r →
        T.rotor.bridge.Gauge j e.t (fun σ => angle (bit j χ σ)) a := by
  obtain ⟨r,hx,hy⟩ := trace_frame (slide j S) (sum_over j _ S.sum_f)
    (sum_over j _ S.sum_g) (k := .id _) e.rel e.J.fst e.second
  refine ⟨r,hy.symm,?_⟩
  rintro a rfl
  refine T.rotor.gauge _ e.J a e.origin e.boundary ?_
  simp [FrameGrid.BlochPt.eval]
  exact hx.symm

end Edge

lemma complete [CharZero L]
    (t : A.pts (Ω L)) (s : I → (q).geom.E)
    (ho : (A.toGS.bc (algebraMap K L)).IsOrigin (A.galResZ1 j x) t)
    (hf : ∀ i, (q).geom.fst (s i) =
      (show (E.toGS.bc (algebraMap K L)).pts (Ω L) from ((S.f i).mapOver j).onBase t) +
      if i = 0 then E.toOver j T.v else 0)
    (hs : ∀ i, (q).geom.snd (s i) = T.w' j)
    (ha : ∀ σ i, (q).act σ (s i) = s (i + bit j χ σ)) :
    ∃ a : Lˣ,
      (q).geom.h.sum (T.w' j) s =
        Units.map (algebraMap L (Ω L)).toMonoidHom a • T.high' j ∧
      T.rotor.bridge.Gauge j t (fun σ => angle (bit j χ σ)) a := by
  let e : Edge T j :=
    { t := t
      d := fun i => (q).geom.h.diff (s i) (T.piece' j i)
      origin := ho
      first := by
        intro i
        rw [(q).geom.fst_h_diff (by simp [hs]),hf,piece',fst_lift,T.fst_piece,
          apply_ite (E.toOver j), map_zero, add_sub_cancel_right]
      second := by simp [hs]
      gap := by
        intro σ i
        rw [cut,lift_h_diff _ _ (by simp),act_h_diff _ _ (by simp [hs]),
          ha,sub_add_cancel,piece',act_lift,T.act_piece]
        apply (q).geom.h.ext_at (T.w' j) <;> simp [hs] }
  obtain ⟨r,hr,hu⟩ := e.outcome
  have eq : (q).geom.h.sum (T.w' j) s = r • T.high' j := by
    have h := T.high'_sum j
    rw [← h, ← (q).geom.h.zero_add_of ((q).geom.snd_h_sum _ (T.piece' j)),
      (q).geom.smul_h, ← hr]
    swap; · simp
    apply (q).geom.h.ext_at (T.w' j) (by simp) (by simp)
    simp [e,hs,Finset.sum_sub_distrib]
  have hw (σ : GalAbs L) : σ • r = r := by
    have he := congrArg ((q).act σ) eq
    rw [act_smul,high',act_lift,T.act_high] at he
    refine (q).geom.smul_injective _ (he.symm.trans (Eq.trans ?_ eq))
    refine ((q).map_h_sum _ _ hs).trans ?_
    change (q).geom.h.sum (σ • T.w' j) (fun i => (q).act σ (s i)) = _
    rw [w',smul_toOver,T.smul_w,funext (ha σ)]
    exact (q).geom.h.reindex (Equiv.addRight _) _ _
  obtain ⟨a,ea⟩ := (unitsRep.mem_range_includeBase (K := L) (.ofMul r)).mpr hw
  exact ⟨a.toMul,eq.trans (congrArg (· • _) ea.symm),hu _ ea⟩

lemma formula [CharZero K] :
    S.Formula ((Q.obj _).fst T.h) ((Q.obj _).snd T.h) T.h T.rotor.bridge := by
  intro L _ _ j t s _ _ ho hf hs ha
  have := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨a,e,h⟩ := T.complete j t s ho
    (by intro; rw [T.v'_eq j]; exact hf _)
    (by intro; rw [T.w'_eq j]; exact hs _) ha
  rw [T.high'_eq j,T.w'_eq j] at e
  exact ⟨a,e,h⟩

end Page

lemma formula_exists [CharZero K] {y : E.pts K} {z : D.pts K}
    (h : (Q.obj (algebraMap K K)).E)
    (hf : (Q.obj (algebraMap K K)).fst h = y)
    (hs : (Q.obj (algebraMap K K)).snd h = z)
    {x : A.galPts.Z1} {u : B.galPts.Z1} (hx : S.Left y x) (hu : S.Right z u) :
    ∃ F : P.Bridge x u, S.Formula y z h F := by
  subst y z
  exact ⟨_,Page.formula (S := S) ⟨h,hx,hu⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Slots
