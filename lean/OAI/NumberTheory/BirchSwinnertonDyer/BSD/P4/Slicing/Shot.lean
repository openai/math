module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import Mathlib.Analysis.Normed.Ring.Ultra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.DiskLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Along
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# Disk windows upstairs
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Interp

local notation "Ω" => AlgebraicClosure ℚ

attribute [local instance] Site.j_open

variable {I : Type} {S : Scene I} {W : Site}
variable {B : Stock W}

open PowerSeries BSD.P2

attribute [local instance] PenOK.curve PenOK.j smooth_B smooth_U smooth_C smooth_O

variable {F : Folio S B} {Y : System W}
variable {v : AbsPlace}

/-- Disk splitting away from the boundary, with level cost. -/
def Splits (Y : System W) (d : ℕ) : Prop :=
  ∀ (n : ℕ+) {v : AbsPlace} (A : World v) {r s : ℝ}
    (hs : 0 < s) (he : s ≤ r),
    s ≤ r * ‖((n : ℕ) : A.K)‖^(2*d) →
    ∀ (x : W.U.pt (A.disk r)),
      (∃ g : W.U.AffChart, g.contains x) →
      ∀ (y : (Y.Y n).pt A.σ),
        (Y.map n).app _ y = A.eval W.U 0 (by simpa using hs.trans_le he) x →
        ∃ z : (Y.Y n).pt (A.disk s), (Y.map n).app _ z = A.res W.U he x ∧
          A.eval (Y.Y n) 0 (by simpa) z = y

@[instance_reducible]
def along {P : Pen W} (T : DoubleTower P Y) : Along T.tower Y where
  target := P.forget
  lift := T.lift
  p_lift := T.p_lift
  lift_bijective := T.lift_bijective
  map_lift := T.map_lift
  down_lift := T.down_lift

namespace Folio.Reel

variable (T : DoubleTower B.pen Y) (R : F.Reel)
variable {p : Pole} {d : ℕ} {i : I}



structure Ride {P : Pen W} (T : DoubleTower P Y) (A : World v) (n : ℕ+) (β : ℝ) where
  disk : P.O.pt (A.disk (Real.exp (-β)))
  regular : P.Regular disk.point
  y : (Y.Y n).pt (A.disk (Real.exp (-β)))
  «over» : (Y.map n).app _ y = disk.point

namespace Ride

variable {P : Pen W} {U : DoubleTower P Y} {n : ℕ+} {A : World v} {β : ℝ}
  (L : Ride U A n β)

abbrev base := (U.tower.toBase n).app _ (U.lift n L.disk L.y L.over)

lemma base_eq : L.base = (P.j ≫ P.q).app _ L.disk := by
  change P.q.app _ ((U.p n).app _ _) = _
  rw [U.p_lift]
  rfl

lemma spans : P.R.SpansAt L.base := by
  rw [L.base_eq]
  exact L.regular

@[instance_reducible]
def chart : Chart U.tower n A.σ where
  radius := Real.exp (-β)
  pos := Real.exp_pos _
  pt := U.lift n L.disk L.y L.over
  frame := L.spans.frame
  coord_R := L.spans.coord

abbrev target (z : A.K) (hz : ‖z‖ < Real.exp (-β)) :=
  A.eval (Y.Y n) z hz L.y

abbrev point (z : A.K) (hz : ‖z‖ < Real.exp (-β)) :=
  A.eval P.O z hz L.disk

lemma over_target (z : A.K) (hz) :
    (Y.map n).app _ (L.target z hz) = (L.point z hz).point := by
  rw [target, ← A.eval_app, L.over]
  rfl


lemma lift_congr {o o' : P.O.pt A.σ} {y y' : (Y.Y n).pt A.σ}
    {e : (Y.map n).app _ y = o.point} {e' : (Y.map n).app _ y' = o'.point}
    (ho : o = o') (hy : y = y') :
    U.lift n o y e = U.lift n o' y' e' := by
  cases ho; cases hy; rfl

lemma hits (z : A.K) (hz : ‖z‖ < Real.exp (-β))
    {E : DivTable U.tower} (a : E.Index n)
    (ho : L.point z hz = P.O.map A.σ rfl (E.pt a.base))
    (hy : L.target z hz = (Y.Y n).map A.σ rfl ((along U).label a)) :
    L.chart.eval z hz = (U.X n).map A.σ rfl a.pt := by
  calc
    _ = U.lift n _ _ (L.over_target z hz) := U.map_lift ..
    _ = (U.X n).map A.σ rfl
        (U.lift n _ _ ((along U).map_label a)) := by
      rw [U.map_lift]
      exact lift_congr ho hy
    _ = _ := congrArg _ ((along U).lift_label a)


lemma series_val {a : P.O.Arc} (h : A.Realizes P.O a L.disk)
    (g : P.R.SpansAt ((P.j ≫ P.q).onPts _ a))
    (s : P.L.Section) :
    DiskSeries.val (L.chart.series s) =
      PowerSeries.map A.σ (P.L.taylor _ g.frame s) := by
  have hb : A.Realizes _ ((P.j ≫ P.q).onPts _ a) L.base := by
    rw [L.base_eq]
    exact h.map _
  unfold World.Realizes World.val at hb
  have h1 := L.spans.map _ A.disk_formal rfl
  calc
    _ = h1.total.coord s := by
      rw [← L.spans.total_map h1 _ _ rfl, LineBundle.mapTotal_coord]; rfl
    _ = _ := by
      rw [← g.total_map h1 _ _ hb.symm, LineBundle.mapTotal_coord]; rfl

end Ride

def cost (p : Pole) (d : ℕ) (v : AbsPlace) (n : ℕ+) : ℝ :=
  levelCost p d n (.inl v)

lemma zero_lt_radius (A : World v) (β : ℝ) :
    ‖(0 : A.K)‖ < Real.exp (-β) := by simpa using Real.exp_pos (-β)


variable {R T} {n : ℕ+} {A : World v} {c : Color}

lemma series_val {β : ℝ} {j b} (L : Ride T A n β)
    (h : A.Realizes _ (R.arc (some i) c j b) L.disk) (e) :
    DiskSeries.val (L.chart.series (F.tab T (some i) e).U) =
      PowerSeries.map A.σ (R.series (some i) c j b e) :=
  L.series_val h (R.arc_spans (some i) c j b) _

variable (R)

structure Shot (a : (F.tab T (some i) c).Index n) (b : Bool)
    {β : ℝ} (L : Ride T A n β) : Prop where
  realizes : A.Realizes _ (R.arc (some i) c a.base.base b) L.disk
  visit : ∀ h, L.point (A.σ ((R.nib c a.base.base b).touch i)) h =
    B.pen.O.map A.σ rfl (R.nib c a.base.base b).center
  target : L.target 0 (zero_lt_radius ..) = (Y.Y n).map A.σ rfl ((along T).label a)
  good (e) : DivTable.GoodChart L.chart a (F.tab T (some i) e) β

variable {R}

lemma Stage.shoot (st : R.Stage i p) (split : Splits Y d) (A : World v)
    (a : (F.tab T (some i) c).Index n) :
    ∃ b, ∃ L : Ride T A n (cost p d v n), R.Shot a b L := by
  let j := a.base.base
  obtain ⟨b,hb⟩ := R.exists_idx (some i) c a.base
  have hf := st.fine v A c j b
  obtain ⟨x,hx,hreg,haff,hvisit⟩ := hf.disk

  have ce : B.pen.O.center (R.arc (some i) c j b) = (F.tab T (some i) c).pt a.base :=
    (R.arc_center ..).trans (congrArg (F.div _ _).point hb.symm)
  let β := cost p d v n
  have hle : p (.inl v) ≤ β := le_level p d n (.inl v)
  have he : Real.exp (-β) ≤ (Real.exp (p (.inl v)))⁻¹ := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hle)
  have hx0 := hx.center ((zero_lt_radius A β).trans_le he)
  rw [ce] at hx0
  let y₀ := (Y.Y n).map A.σ rfl ((along T).label a)
  have h0 : (Y.map n).app _ y₀ =
      A.eval W.U 0 ((zero_lt_radius A β).trans_le he) x.point := by
    unfold y₀
    rw [(Y.map n).naturality]
    change W.U.map _ _ ((Y.map n).onPts Ω _) = _
    rw [(along T).map_label]
    exact congrArg (B.pen.forget.app A.σ) hx0.symm
  obtain ⟨y,hπ,hy⟩ := split n A (Real.exp_pos _) he
    (by rw [← Real.exp_neg]; exact level_radius p d n A)
    _ haff y₀ h0
  let L : Ride T A n β :=
    ⟨A.res _ he x,B.pen.regular_map hreg _ (A.res_disk he) rfl,y,hπ⟩
  have hr : A.Realizes _ (R.arc (some i) c j b) L.disk := hx.res he

  refine ⟨b,L,hr,fun h => (A.eval_res he _ h _).trans (hvisit _),hy,?_⟩
  have bd (e) :
      DiskSeries.Bound (DiskSeries.val (L.chart.series (F.tab T (some i) e).U))
        (Real.exp (-β)) (Real.exp β) := by
    rw [series_val L hr]
    exact ((hf.bound _).mono he).of_le (Real.exp_le_exp.mpr hle)
  refine fun _ => ⟨L.hits 0 (zero_lt_radius A β) a
    ((A.eval_res he _ _ _).trans hx0) hy, le_rfl, ?_,bd _,bd _⟩
  rw [series_val L hr,DivTable.Index.mult,F.mult]
  exact he.trans hf.lower


lemma Stage.ready (st : R.Stage i p) (split : Splits Y d) :
    DeckReady (F := F) T (some i) p d := by
  refine ⟨st.nonneg,st.pin, fun c n => ?_⟩
  have hle := le_level p d n
  have hn := st.nonneg.trans hle
  have windows (v) (A : World v) : (F.tab T (some i) c).Windows (F.tab T (some i) none)
      n A.σ B.cap (levelCost p d n (.inl v)) := by
    refine ⟨hn _,fun hu => (st.arch _ (A.arch hu)).trans (hle _), ?_,
      F.capped _ _ _,F.capped _ _ _,?_,?_⟩
    · intro k h h'
      exact (Real.exp_le_exp.mpr (neg_le_neg (hle _))).trans (st.denom v A _ h h')
    · intro a
      obtain ⟨b,L,shot⟩ := st.shoot split A a
      exact ⟨_,shot.good _⟩
    · intro a
      obtain ⟨b,L,shot⟩ := st.shoot split A a
      exact ⟨_,shot.good _⟩
  exact ⟨hn,pin_level p d n st.pin,
    fun v σ h => windows v ⟨ℂ,.complex,σ,h⟩,
    fun v σ h => windows v ⟨_,.nonarch inferInstance,σ,h⟩⟩


open Sch in
lemma lift_etale_pt {K L : Type} [Field K] [Field L] [IsAlgClosed K] {X B : Sch K}
    [LocallyOfFiniteType B.scheme.hom] (f : X ⟶ B) [Etale f.scheme.left]
    (σ : K →+* L) (x : X.pt σ) (b : B.pt (.id K)) (h : f.app σ x = B.map σ rfl b) :
    ∃ y : X.pt (.id K), f.app _ y = b ∧ X.map σ rfl y = x := by
  have : LocallyOfFiniteType X.scheme.hom := by rw [← Over.w f.scheme]; infer_instance
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  obtain ⟨p,hp,k⟩ := nonempty_inter_closedPoints
    ((Set.singleton_nonempty (X.support x)).imp (fun _ h => subset_closure h))
    isClosed_closure.isLocallyClosed
  rw [← range_support] at k
  obtain ⟨y,rfl⟩ := k
  have s := specializes_iff_mem_closure.mpr hp
  have t := s.map f.scheme.left.continuous
  rw [← support_app, ← support_app, h,support_map] at t
  have cb : IsClosed {B.support b} := (range_support (X := B)).le ⟨_,rfl⟩
  have ey : f.app _ y = b := support_injective (t.mem_closed cb rfl)
  let c : X ⟶ X := {
    app a _ := X.map a rfl y
    naturality i hi _ := by rw [X.map_map]; exact (X.map_congr hi _).symm }

  obtain ⟨U,hU⟩ := Control.exists_eq_open f c (𝟙 X)
  have e : c.app _ y = NatHom.app (𝟙 X) _ y := X.map_id y
  refine ⟨y,ey,(hU x ?_).mp ?_⟩
  · change f.app σ (X.map σ rfl y) = f.app _ x
    rw [f.naturality, ey,h]
  · rw [U.contains_local]
    exact s.mem_open U.opens.isOpen ((U.contains_local y).mp ((hU y (by rw [e])).mpr e))


lemma endpoint {β : ℝ} (L : Ride T A n β)
    (z : A.K) (hz) (u : (F.tab T (some i) c).I)
    (e : L.point z hz = B.pen.O.map A.σ rfl ((F.tab T (some i) c).pt u)) :
    ∃ a : (F.tab T (some i) c).Index n,
      a.base = u ∧
      L.chart.eval z hz = (T.X n).map A.σ rfl a.pt ∧
      L.target z hz = (Y.Y n).map A.σ rfl ((along T).label a) := by
  have := SmoothOfRelativeDimension.smooth 1 W.U.scheme.hom
  have := Y.etale n
  obtain ⟨y,hy,ey⟩ := lift_etale_pt (Y.map n) A.σ (L.target z hz)
    ((F.tab T (some i) c).pt u).point (by rw [L.over_target,e]; rfl)
  let a : (F.tab T (some i) c).Index n := ⟨u,T.lift n _ y hy,T.p_lift ..⟩
  have e' : (along T).label a = y := ((along T).label_eq_iff a y hy).mpr rfl
  have ey' : L.target z hz = (Y.Y n).map A.σ rfl ((along T).label a) := by
    rw [e']; exact ey.symm
  exact ⟨a,rfl,L.hits z hz a e ey',ey'⟩


lemma Shot.close {x z : W.U.pts Ω} (h0 : F.Fits none z z) (hi : F.Fits (some i) x z)
    {β H : ℝ} {u b : Bool} {L : Ride T A n β}
    {a : (F.tab T (some i) (some (.first u))).Index n}
    (ha : F.ok u a.base.base)
    (shot : R.Shot a b L) :
    let t := A.σ ((R.nib _ a.base.base b).touch i)
    ∀ (ht : ‖t‖ < Real.exp (-β)), ‖t‖ ≤ Real.exp (-H) →
    ∃ w : (F.tab T (some i) (some .last)).Index n,
      DivTable.Close (F.tab T (some i) none) A.σ a w.pt β H ∧
      L.target t ht = (Y.Y n).map A.σ rfl ((along T).label w) := by
  intro t ht h
  obtain ⟨v,hv⟩ := hi.exists_last (R.nib _ a.base.base b).center
    (by rw [R.center]; exact h0.first u _ ha)
  obtain ⟨w,-,ew,ew'⟩ := endpoint L t ht v
    ((shot.visit ht).trans (congrArg _ hv.symm))
  exact ⟨w,⟨_,shot.good _,t,ht,h,ew⟩,ew'⟩

end Folio.Reel


lemma fixed_blades (x z : W.U.pts Ω) {d : ℕ} (split : Splits Y d) :
    ∃ (B : Blades) (L : Along B.T Y), B.Anchors (L.target.onPts _) x z := by
  obtain ⟨B,F,h,fit⟩ := exists_folio W x z (Scene.fixed.scalar.tracks_fixed _ x)
  obtain ⟨T⟩ := DoubleTower.exists B.pen Y
  have := pen_ok T
  obtain ⟨R⟩ := F.exists_reel
  obtain ⟨p,_,st⟩ := R.exists_stage T
  obtain ⟨i,hfit,hst⟩ := (fit.and st).exists
  have ready := hst.ready (T := T) split
  exact ⟨ready.blades hfit,along T,ready.anchors hfit⟩


namespace World

variable (A : World v) {r s : ℝ} {X Z : Sch Ω}

lemma eval_eq_family (x : X.pt (A.disk r)) (z : A.K) (hz : ‖z‖ < r) :
    A.eval X z hz x = DiskSeries.family x z :=
  X.map_congr (DiskSeries.evaluate_of_lt _ hz).symm x

lemma canLift_arch [X.Aff] [Z.Aff] (f : X ⟶ Z)
    [Etale f.scheme.left] [IsFinite f.scheme.left]
    (hs : 0 < s) (he : s ≤ r) (z : Z.pt (A.disk r))
    (hu : ¬IsUltrametricDist A.K) :
    A.CanLift f hs he z := by
  intro x hx
  have e : f.app _ x = DiskSeries.family (A.res Z he z) 0 := by
    rw [← eval_eq_family _ _ _ (by simpa), eval_res, hx]
  simp_rw [eval_eq_family]
  obtain @⟨K,_,_,_,t,σ,hn⟩ := A
  cases t with
  | nonarch h => exact (hu h).elim
  | complex => exact DiskSeries.exists_lift f hs _ x e

end World


attribute [local instance] System.finite System.etale System.connected

lemma preirreducible_U (W : Site) : PreirreducibleSpace W.U.scheme.left := by
  have := W.B.integral_curve
  exact W.j.scheme.left.isOpenEmbedding.preirreducibleSpace

lemma surjective_Y (Y : System W) (n : ℕ+) : Surjective (Y.map n).scheme.left := by
  have := preirreducible_U W
  let f := (Y.map n).scheme.left
  have : IsClopen (Set.range f) :=
    ⟨f.isClosedMap.isClosed_range,f.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (this.eq_univ (Set.range_nonempty _))⟩

lemma splits {d : ℕ} (h : Y.IsSolvableCover d) : Splits Y d := by
  intro n v A r s hs he small x hx
  obtain ⟨G,_,_,_,⟨m,hm⟩,⟨deck⟩⟩ := h n
  have := surjective_Y Y n
  have := SmoothOfRelativeDimension.smooth 1 W.U.scheme.hom
  apply A.canLift_of_affine (Y.map n) deck hs he x hx
  intro X Z _ _ _ f _ _ _ a w
  by_cases hu : IsUltrametricDist A.K
  · apply A.canLift_nonarch f a hs he w hu
    apply small.trans
    gcongr
    · exact (hs.trans_le he).le
    rw [mul_comm, pow_mul]
    gcongr
    rw [← norm_pow, ← Nat.cast_pow, hm,Nat.cast_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  · exact A.canLift_arch f hs he w hu

end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
