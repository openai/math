module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivBasics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Folio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DoubleTower.DoubleTowerExists

/-!
# A finite reel of tracked arcs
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

variable {P : Pen W}

local notation "Ga" => GS.space (GS.Ga (AlgebraicClosure ℚ))

namespace Scene

def Nib.Aimed {X : Sch Ω} (N : S.Nib X) (q : X ⟶ Ga) (i : I) : Prop :=
  q.ramification N.center = 1 →
    (q.onPts (PowerSeries Ω) (N.arc i) : PowerSeries Ω) =
      PowerSeries.C (R := Ω) (q.onPts Ω (N.pt i) : Ω) + PowerSeries.X

attribute [local instance] Sch.smooth_ga

lemma aim {X : Sch Ω} [SmoothOfRelativeDimension 1 X.scheme.hom]
    (q : X ⟶ Ga) {x : X.pts Ω} {y : I → X.pts Ω} (hy : S.scalar.Tracks X x y) :
    ∃ N : S.Nib X, N.center = x ∧ N.pt =ᶠ[S.base] y ∧ ∀ i, N.Aimed q i := by
  by_cases h : q.ramification x = 1
  · obtain ⟨U, hx, he⟩ := q.exists_etale_open x h
    have : LocallyOfFiniteType U.obj.scheme.hom := by
      have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
      rw [← Over.w U.ι.scheme]
      infer_instance
    obtain ⟨v, hv, e⟩ := Control.tracks_lift U.ι (x := ⟨x,hx⟩) hy
    obtain ⟨N, hc, hp, lin⟩ := has_nib_ga (U.ι ≫ q) hv
    refine ⟨N.map U.ι, ?_, ?_, fun i _ => ?_⟩
    · rw [Nib.center_map, hc]; rfl
    · filter_upwards [e] with i hi; rw [Nib.pt_map, hp]; exact hi
    · rw [Nib.pt_map, hp]
      exact lin i
  · obtain ⟨N,rfl,e⟩ := has_nib hy
    exact ⟨N,rfl,e,fun _ k => (h k).elim⟩

lemma has_nib_exact {X : Sch Ω} [SmoothOfRelativeDimension 1 X.scheme.hom]
    (q : X ⟶ Ga) {x : X.pts Ω} {y : I → X.pts Ω} (hy : S.scalar.Tracks X x y) :
    ∃ N : S.Nib X, N.center = x ∧ (∀ i, N.pt i = y i) ∧
      ∀ᶠ i in S.base, N.Aimed q i := by
  classical
  obtain ⟨N,hx,he,aimed⟩ := aim q hy
  let p (i) := Classical.choice (X.nonempty_param (y i))
  let a (i) := if N.pt i = y i then N.arc i else (p i).arc
  have e : N.arc =ᶠ[S.base] a := he.mono fun i hi => (_root_.ite_eq_left hi).symm
  refine ⟨{ N with
    arc := a
    regularArc := ?_
    tracks := N.tracks.congr e
    visit := ?_ }, hx, ?_, ?_⟩
  · intro i
    unfold a; split
    · exact N.regularArc _
    · exact (p i).regular
  · filter_upwards [N.visit,S.cost_base e] with t ht he
    rwa [← he]
  · intro i
    change X.center (a i) = _
    unfold a; split
    · assumption
    · exact (p i).center
  · filter_upwards [e] with i hi h
    change (q.onPts (PowerSeries Ω) (a i) : PowerSeries Ω) =
      PowerSeries.C (R := Ω) (q.onPts Ω (X.center (a i))) + PowerSeries.X
    rw [← hi]
    exact aimed i h

end Scene


class PenOK (P : Pen W) : Prop where
  [curve : P.C.IsCurve]
  [j : IsOpenImmersion P.j.scheme.left]
  order (s : P.L.Section) (c : P.C.pts Ω) :
    (s.pull P.q).order c = s.order c.point * P.index c

lemma pen_ok {Y : System W} (T : DoubleTower P Y) : PenOK P :=
  @PenOK.mk _ _ T.curve T.j_open T.order_pull

-- Not global instances; Pen.C etc abbreviations.
attribute [local instance] PenOK.curve PenOK.j

lemma smooth_B (W : Site) : SmoothOfRelativeDimension 1 W.B.scheme.hom :=
  W.B.smooth_dim_curve

lemma smooth_U (W : Site) : SmoothOfRelativeDimension 1 W.U.scheme.hom := by
  have := smooth_B W
  exact Sch.smooth_dim_etale W.j

lemma smooth_C (P : Pen W) [PenOK P] : SmoothOfRelativeDimension 1 P.C.scheme.hom :=
  P.C.smooth_dim_curve

lemma smooth_O (P : Pen W) [PenOK P] : SmoothOfRelativeDimension 1 P.O.scheme.hom := by
  have := smooth_C P
  exact Sch.smooth_dim_etale P.j

attribute [local instance] smooth_B smooth_U smooth_C smooth_O

variable {J : Type}


open Sch.NatHom in
lemma ramification_one [PenOK P] (d : Divisor P J) (u : d.Both)
    (hu : P.S.app (d.center u.base) ≠ 0) :
    P.forget.ramification (d.point u) = 1 := by
  have eq := d.U.order_pull_smooth P.q (d.image u)
  have hz := (d.root_val_eq_zero u).not.mpr hu
  rw [PenOK.order,Pen.index,_root_.ite_eq_right hz,Nat.cast_one] at eq
  change d.U.order (d.center _) * 1 = d.U.order (d.center _) * _ at eq
  rw [d.order] at eq
  have e := (ENat.mul_right_strictMono (by exact_mod_cast (d.pos _).ne') (by simp)).injective eq.symm
  suffices (P.forget ≫ W.j).ramification (d.point u) = 1 by
    rwa [ramification_comp_smooth, W.j.ramification_of_etale,mul_one] at this
  change (P.j ≫ P.q).ramification _ = _
  rw [ramification_comp_smooth,P.j.ramification_of_etale,one_mul]
  exact e

lemma exists_root_repr (x : P.O.pts Ω) {u : W.U.pts Ω} (e : x.point = u) :
    ∃ r, P.mkO u r = x := by
  subst u
  exact ⟨x.root,rfl⟩


namespace Sheet

lemma tracks_root [PenOK P] (D : Sheet S P J) (hc : D.Clean) (j : J) :
    ∃ r : ∀ i, P.Root ((D.d i).pt j),
      S.scalar.Tracks P.O (P.mkO _ (r none)) (fun i => P.mkO _ (r (some i))) := by
  let t : (D.d none).Both := ⟨j,Classical.ofNonempty⟩
  obtain ⟨U,hx,he⟩ := P.forget.exists_etale_open _ (ramification_one _ t (hc _ _))
  obtain ⟨y,hy,e⟩ := S.scalar_hasLift.etale _ (hf := he) (x := ⟨_,hx⟩) (D.tracks j)
  have (i : I) : ∃ r : P.Root ((D.d (some i)).pt j),
      (y i).1.point = (D.d (some i)).pt j → P.mkO _ r = (y i).1 := by
    by_cases h : (y i).1.point = (D.d (some i)).pt j
    · exact (exists_root_repr _ h).imp fun _ hr _ => hr
    · exact ⟨Classical.ofNonempty, fun h' => (h h').elim⟩
  choose r hr using this
  refine ⟨fun i => Option.rec t.root r i, (hy.map U.ι).congr ?_⟩
  exact e.mono fun i hi => (hr i hi).symm

end Sheet

def Stock.cap (B : Stock W) : ℕ := (B.pen.L.pull B.pen.q).degree.toNat

open BSD.P2 in
/-- Background for all snapshots sharing the stock, tower, and estimates. -/
@[instance_reducible]
def Stock.stand (B : Stock W) {Y : System W} (T : DoubleTower B.pen Y) (d : ℕ)
    {p : Pole} (hp : 0 ≤ p) (hpin : p.IsPin) : Stand where
  T := T.tower
  M := B.cap
  D := d
  b := p
  nonneg := hp
  pin := hpin
  S := B.refDiv.table T
  branch := B.refDiv.branch T B.isBranch

abbrev Color := Option Entry

namespace Folio

variable (F : Folio S B)

@[instance_reducible]
def Row : Color → Type
  | none => B.Branch
  | some e => F.J e

instance (c) : Finite (F.Row c) := by cases c <;> unfold Row <;> infer_instance


@[instance_reducible]
def sheet : (c : Color) → Sheet S B.pen (F.Row c)
  | none => Sheet.fixed S B.refDiv
  | some e => F.table e

abbrev div (i : Option I) (c) := (F.sheet c).d i

def weight : ∀ c, F.Row c → ℕ
  | none, j => B.refDiv.mult j * 2
  | some e, j => (F.table e).mult j

lemma exists_root [PenOK B.pen] (c) (j : F.Row c) :
    ∃ r : ∀ i, B.pen.Root ((F.div i c).pt j),
      S.scalar.Tracks B.pen.O (B.pen.mkO _ (r none)) (fun i => B.pen.mkO _ (r (some i))) := by
  cases c with
  | none =>
    let r : B.pen.Root (B.refDiv.pt j) := Classical.ofNonempty
    exact ⟨fun _ => r,S.scalar.tracks_fixed _ (B.pen.mkO _ r)⟩
  | some e => exact (F.table e).tracks_root (F.clean e) j

structure Reel where
  root : ∀ c (j : F.Row c), Bool → (i : Option I) → B.pen.Root ((F.div i c).pt j)
  surj : ∀ c j i, Function.Surjective (fun b => root c j b i)
  nib : ∀ c (_ : F.Row c), Bool → S.Nib B.pen.O
  center : ∀ c j b, (nib c j b).center = B.pen.mkO _ (root c j b none)
  pt : ∀ c j b i, (nib c j b).pt i = B.pen.mkO _ (root c j b (some i))


lemma aimed_reel [PenOK B.pen] (q : B.pen.O ⟶ Ga) :
    ∃ R : F.Reel, ∀ c j b, ∀ᶠ i in S.base, (R.nib c j b).Aimed q i := by
  choose r hr using F.exists_root
  have ht (c j b) : S.scalar.Tracks B.pen.O (B.pen.mkO _ ((r c j none).signs b))
      (fun i => B.pen.mkO _ ((r c j (some i)).signs b)) := by
    cases b
    · exact hr c j
    · exact (hr c j).map ((B.pen.L.pull W.j).doubleFlip (B.pen.RS.pull W.j))
  choose n hn e aimed using fun c j b => Scene.has_nib_exact q (ht c j b)
  exact ⟨⟨_,fun c j i => (r c j i).signs_surjective,n,hn,e⟩, aimed⟩

lemma exists_reel [PenOK B.pen] : Nonempty F.Reel := by
  let q : B.pen.O ⟶ Ga := ⟨fun _ _ => 0, fun i _ _ => (map_zero i).symm⟩
  exact ⟨(aimed_reel F q).choose⟩

variable {F}

abbrev Reel.idx (R : F.Reel) (i : Option I) (c) (j : F.Row c) (b : Bool) : (F.div i c).Both :=
  ⟨j,R.root c j b i⟩

lemma Reel.exists_idx (R : F.Reel) (i) (c) (u : (F.div i c).Both) :
    ∃ b, u = R.idx i c u.base b := by
  obtain ⟨b,h⟩ := R.surj c u.base i u.root
  exact ⟨b,congrArg (Divisor.Both.mk _) h.symm⟩

variable {Y : System W} (F) (T : DoubleTower B.pen Y)

abbrev tab (i : Option I) (c) := (F.div i c).table T

lemma mult (i c) (u : (F.div i c).Both) :
    (F.tab T i c).mult u = F.weight c u.base := by
  cases c
  · exact B.refDiv.mult_branch T B.isBranch u
  · rename_i e
    exact ((F.div i (some e)).mult_eq T (F.clean e i) u).trans
      (congrFun ((F.table e).mult_eq i) _)


private lemma cap_baseDeg {X : Tower} (U : DivTable X) : U.Capped X.baseDeg := by
  let := Fintype.ofFinite U.I
  intro i
  rw [← U.sum_mult]
  exact Finset.single_le_sum (f := U.mult) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma capped (i c) : (F.tab T i c).Capped B.cap := by
  exact cap_baseDeg _

variable {F} {x z : W.U.pts Ω} {i : Option I}

lemma fill (F : Folio S B) {o : B.pen.O.pts Ω} {i : Option I} {c}
    (j : F.Row c) (h : (F.div i c).pt j = o.point) :
    ∃ u : (F.div i c).Both, u.base = j ∧ (F.div i c).point u = o := by
  obtain ⟨r,hr⟩ := exists_root_repr _ h.symm
  exact ⟨⟨j,r⟩,rfl,hr⟩

lemma Fits.exists_last (fit : F.Fits i x z) (o : B.pen.O.pts Ω) (ho : o.point = z) :
    ∃ u, (F.div i (some .last)).point u = o := by
  obtain ⟨j⟩ := F.lastNonempty
  obtain ⟨u,_,h⟩ := F.fill (i := i) (c := some .last) j ((fit.last j).trans ho.symm)
  exact ⟨u,h⟩

open BSD.P2

structure DeckReady (i : Option I) (p : Pole) (d : ℕ) : Prop where
  nonneg : 0 ≤ p
  pin : p.IsPin
  windows (c : Color) (n : ℕ+) :
    (F.tab T i c).AllWindows (F.tab T i none) n B.cap (levelCost p d n)

variable {p : Pole} {d : ℕ}


variable {T}

/-- Bridge tables from a snapshot. -/
@[instance_reducible]
def DeckReady.blades (ready : DeckReady (F := F) T i p d) (fit : F.Fits i x z) : Blades where
  toStand := B.stand T d ready.nonneg ready.pin
  table e := F.tab T i (some e)
  ok a u := F.ok a u.base
  select u := F.select u.base
  kill := by
    intro a u hu
    obtain ⟨j,h,hm,he⟩ := fit.kill _ _ hu
    obtain ⟨w,hw,ew⟩ := F.fill (i := i) (c := some .middle)
      (o := (F.div i (some (.first a))).point u) j h
    refine ⟨w,ew,?_,?_⟩
    · rw [F.mult,F.mult,hw]
      exact hm
    · rw [hw]
      exact he
  lt := by
    intro a u w hu
    rw [F.mult,F.mult]
    exact lt_of_eq_of_lt (F.first_mult _ _ hu) (F.heavier _)
  paired e := ((F.table e).d i).paired T (F.clean e i)
  windows _ := ready.windows _

lemma DeckReady.anchors (ready : DeckReady (F := F) T i p d) (fit : F.Fits i x z) :
    (ready.blades fit).Anchors (B.pen.forget.onPts Ω) x z :=
  ⟨fun _ _ => fit.first _ _,fun _ => fit.last _⟩

end Folio
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
