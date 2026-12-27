module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RationalImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Scene

/-!
# Blades for path labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic
open BSD.P4.Interp Propagation


variable {X : Sch ℚ} [X.IsAffineCurve] {d : ℕ} {a b : X.pts ℚ} {e f : Emb}

/-- Arrangement of tables, anchored at two endpoints already in a
fixed low detector. Levels run from this anchor modulus `scale`:
we use detectors at `lcm scale n`. -/
structure Slice (X : Sch ℚ) [X.IsAffineCurve] (d : ℕ)
    (a b : X.pts ℚ) where
  scale : ℕ+
  low : Detector (base X) d (basept X a) scale
  edge : low.D.fiber (basept X b)
  L : Levels low
  B : Blades
  A : Along B.T L.system
  anchors : B.Anchors (A.target.onPts _) low.y.1 edge.1

omit [X.IsAffineCurve] in
lemma sect_cx (X : Sch ℚ) (a : X.pts ℚ) (e : Emb) :
    sect X e (cx X a) = (base X).geometric e (basept X a) := sect_basept ..

namespace Slice

variable (S : Slice X d a b)
variable {n : ℕ+} {U V : DivTable S.B.T} {x : X.pt incQ}

def proj : S.B.T.O ⟶ base X := S.A.target ≫ S.low.D.f

def adjust (X : Sch ℚ) : X.bc (algebraMap ℚ ℂ) ⟶ X.bc incQ :=
  (X.bcEq (Subsingleton.elim ..)).hom

lemma sect_target (e : Emb) (x : S.B.T.O.pt e) :
    sect X e ((adjust X).onPts ℂ (target S.proj e x)) = S.proj.app e x := by
  rw [target_eq]
  suffices h : ∀ {i j : ℚ →+* ℂ} (p : i = j) (y : X.pt i),
      (X.bcEq p).hom.onPts ℂ y = X.transport p y by
    rw [adjust,h]
    change X.map _ _ (X.map _ _ (X.map _ _ _)) = _
    rw [X.map_map,X.map_map]
    exact X.map_id _
  rintro i _ rfl y
  rw [Sch.transport_rfl]
  rfl

def hi (_S : Slice X d a b) (n : ℕ+) : Detector (base X) d (basept X a) n :=
  (Detector.nonempty (base X) d _ n baseEmb).some

def clip (n : ℕ+) : (S.L.high n).D.Hom (S.hi n).D :=
  (S.L.high n).drop _ (Nat.dvd_lcm_right ..) baseEmb

abbrev tip (U : DivTable S.B.T) (i : U.I) : (base X).pts Ω :=
  S.proj.onPts _ (U.pt i)

def label (i : U.Index n) : (S.hi n).D.fiber (S.tip U i.base) :=
  (S.clip n).app ⟨S.A.label i, by
    rw [← (S.L.proj n).over]
    exact congrArg _ (S.A.map_label i)⟩

def Ends (e : Emb) (U : DivTable S.B.T) (i : U.I) (x : X.pt incQ) : Prop :=
  sect X e x = (base X).geometric e (S.tip U i)

/-- Long path validity. -/
def Valid (e : Emb) (i : U.Index n) (q : Arc (cx X a) x) : Prop :=
  ∃ h : S.Ends e U i.base x, (S.hi n).D.walk
    (send (sect X e : C(X.pt incQ,(base X).pt e)) (sect_cx ..) h q) (S.hi n).y = S.label i

lemma exists_valid (i : U.Index n) (h : S.Ends e U i.base x) :
    ∃ q : Arc (cx X a) x, S.Valid e i q := by
  obtain ⟨q,hq⟩ := (S.hi n).exists_pre e (S.label i)
  refine ⟨send (sect X e).symm
    ((sect X e).symm_apply_eq.mpr (sect_cx ..).symm)
    ((sect X e).symm_apply_eq.mpr (Eq.symm h)) q,h,?_⟩
  rw [send_cancel (sect X e).apply_symm_apply]
  exact hq

lemma valid_iff_img (i : U.Index n) {q : Arc (cx X a) x}
    (h : S.Valid e i q) (r : Arc (cx X a) x) :
    S.Valid e i r ↔ img (ZMod n) d r = img (ZMod n) d q := by
  obtain ⟨hx,h⟩ := h
  rw [Image.ext_iff,img_val,img_val,← (mapEquiv (sect X e) (sect_cx ..) hx).injective.eq_iff,
    mapEquiv_apply,mapEquiv_apply,mapTo_cls,mapTo_cls,
    ← ((S.hi n).detects e).iff_cls,h]
  exact ⟨fun k => k.choose_spec,fun k => ⟨hx,k⟩⟩

lemma valid_cast {i : U.Index n} {q : Arc (cx X a) x}
    {y} (hy : y = x) (h : S.Valid e i q) : S.Valid e i (q.cast rfl hy) := by
  subst y; simpa


variable {c : X.pts ℚ}

/-- A low center is anchored over a given path endpoint. -/
def At (c : X.pts ℚ) (i : U.I) : Prop := S.tip U i = basept X c

lemma at_first (σ : Bool) (i : (S.B.table (.first σ)).I) (h : S.B.ok σ i) :
    S.At a i :=
  (congrArg _ (S.anchors.first σ i h)).trans S.low.y.2

lemma at_last (j : (S.B.table .last).I) : S.At b j :=
  (congrArg _ (S.anchors.last j)).trans S.edge.2

namespace At
variable {S}

lemma tip {i : U.I} (h : S.At c i) : S.tip U i = basept X c :=
  h

lemma ends {i : U.I} (h : S.At c i) (e : Emb) : S.Ends e U i (cx X c) := by
  unfold Ends; rw [h.tip]; exact sect_cx ..

def pt {i : U.Index n} (h : S.At c i.base) : (S.hi n).D.fiber (basept X c) :=
  ⟨(S.label i).1,(S.label i).2.trans h.tip⟩

lemma walk_aux {i : U.Index n} {q : Arc (cx X a) x} (hq : S.Valid e i q)
    {w : (base X).pts Ω} (hw : w = S.tip U i.base)
    {hx : sect X e x = (base X).geometric e w} :
    ((S.hi n).D.walk
      (send (sect X e : C(X.pt incQ,(base X).pt e)) (sect_cx ..) hx q)
      (S.hi n).y).1 = (S.label i).1 := by
  subst w; exact congrArg Subtype.val hq.choose_spec

lemma walk {i : U.Index n} (h : S.At c i.base) {q : RatArc X a c}
    (hq : S.Valid e i q) :
    (S.hi n).D.walk (sent e q) (S.hi n).y = pt (i:=i) h :=
  Subtype.ext (walk_aux hq h.tip.symm (hx:=sect_cx ..))

end At


abbrev Start (σ : Bool) (n : ℕ+) :=
  {i : S.B.Index (.first σ) n // S.B.ok σ i.base}

abbrev Last (n : ℕ+) := S.B.Index .last n

variable {σ : Bool}

section
variable (i : S.Start σ n) (j : S.Last n)

def refA : RatArc X a a :=
  (S.exists_valid i.1 ((S.at_first _ _ i.2).ends baseEmb)).choose

def refB : RatArc X a b :=
  (S.exists_valid j ((S.at_last _).ends baseEmb)).choose

lemma valid_refA : S.Valid baseEmb i.1 (S.refA i) :=
  (S.exists_valid i.1 ((S.at_first _ _ i.2).ends baseEmb)).choose_spec

lemma valid_refB : S.Valid baseEmb j (S.refB j) :=
  (S.exists_valid j ((S.at_last _).ends baseEmb)).choose_spec

/-- Reference pair path. -/
def pair : RatArc X a b := (S.refA i).symm.trans (S.refB j)

open Path.Homotopic.Quotient in
lemma pair_walk {q : RatArc X a a} {r : RatArc X a b}
    (hq : S.Valid e i.1 q) (hr : S.Valid e j r) :
    (S.hi n).D.walk (sent e (q.symm.trans r))
      ((S.at_first _ _ i.2).pt (i:=i.1)) =
      (S.at_last _).pt (i:=j) := by
  have h : (sent e q).trans (sent e (q.symm.trans r)) = sent e r := calc
    _ = sent e (q.trans (q.symm.trans r)) :=
      (send_trans _ (sect_cx ..) (sect_cx ..) (sect_cx ..) _ _).symm
    _ = _ := by simp
  rw [← (S.at_first _ _ i.2).walk hq, ← Cover.walk_trans,h]
  exact (S.at_last _).walk hr

lemma pair_move {q : RatArc X a a} {r : RatArc X a b}
    (hq : S.Valid e i.1 q) (hr : S.Valid e j r) :
    RatFinite.move X d n a b baseEmb e (cls _ d (S.pair i j)) =
      cls _ d (q.symm.trans r) := by
  have h := (S.pair_walk i j (S.valid_refA i) (S.valid_refB j)).trans
    (S.pair_walk i j hq hr).symm
  refine RatFinite.of_walk ?_ h
  intro p'
  rw [← ((S.hi n).code_inj e).eq_iff, Detector.code_walk]
  exact mul_eq_left

end


lemma drop_pt (h : (S.scale:ℕ) ∣ n) (i : U.Index n) (k : S.At c i.base) :
    (((S.hi n).drop S.low h baseEmb).app (k.pt (i:=i))).1 = S.A.target.onPts _ (U.pt i.base) := by
  change ((S.clip n).trans ((S.hi n).drop S.low h baseEmb)).map.onPts _ _ = _
  rw [clip, Detector.drop_drop]
  exact S.A.map_label i

lemma pair_low (h : (S.scale:ℕ) ∣ n) (i : S.Start σ n) (j : S.Last n) :
    S.low.D.walk (sent baseEmb (S.pair i j)) S.low.y = S.edge := by
  let g := (S.hi n).drop S.low h baseEmb
  have h1 : g.app ((S.at_first _ _ i.2).pt (i:=i.1)) = S.low.y :=
    Subtype.ext ((S.drop_pt h _ _).trans (S.anchors.first σ _ i.2))
  have h2 : g.app ((S.at_last _).pt (i:=j)) = S.edge :=
    Subtype.ext ((S.drop_pt h _ _).trans (S.anchors.last _))
  rw [← h1,← h2,← g.app_walk,pair,S.pair_walk i j (S.valid_refA i) (S.valid_refB j)]

/-- We can require all pairs of endpoint labels to be prescribed mod l at once
(at levels divisible by l). -/
theorem prescribed (X : Sch ℚ) [X.IsAffineCurve] (d : ℕ)
    (a b : X.pts ℚ) (p : RatArc X a b) (l : ℕ+) :
    ∃ S : Slice X d a b, ∀ (σ : Bool) (n : ℕ+), (l:ℕ) ∣ n →
      ∀ (i : S.Start σ n) (j : S.Last n),
        cls (ZMod l) d (S.pair i j) = cls _ _ p := by
  obtain ⟨U⟩ := Detector.nonempty (base X) d (basept X a) l baseEmb
  let z := U.D.walk (sent baseEmb p) U.y
  obtain ⟨L⟩ := Levels.nonempty U
  obtain ⟨_,h⟩ := L.solvable
  obtain ⟨B,A,k⟩ := exists_fixed L.site U.y.1 z.1 L.system h
  let S : Slice X d a b := ⟨l,U,z,L,B,A,k⟩
  refine ⟨S, fun σ n hn i j => ?_⟩
  apply (mapEquiv (sect X baseEmb) (sect_cx ..) (sect_cx ..)).injective
  rw [mapEquiv_apply,mapEquiv_apply,mapTo_cls,mapTo_cls]
  exact ((U.detects baseEmb).iff_cls ..).mp (S.pair_low hn i j)

lemma nonempty (X : Sch ℚ) [X.IsAffineCurve] (d : ℕ)
    (a b : X.pts ℚ) : Nonempty (Slice X d a b) := by
  have := curve_pathConnected X incQ
  exact ⟨(prescribed X d a b (.mk (PathConnectedSpace.somePath ..)) 1).choose⟩

section Stage

/-- Map from scene to X(ℂ). -/
def mark (C : Scene S.B.T) : C(C.D,X.pt incQ) :=
  ⟨_,((adjust X).continuous_app (.id ℂ)).comp ((continuous_target S.proj C.τ).comp C.cont)⟩

variable {C : Scene S.B.T}

@[simp]
lemma mark_act (l : C.Word) (z : C.D) : S.mark C (C.act l z) = S.mark C z := by
  unfold mark; simp

def Agree (A : C.Access e) : Prop :=
  ∀ z, target S.proj e (A.π z) = target S.proj C.τ (C.π z)

/-- A lift of the scene to a high cover. -/
structure Lift (A : C.Access e) (n : ℕ+) where
  y : C(C.D,(S.L.high n).D.Y.pt e)
  over (z) : (S.L.proj n).map.app e (y z) = S.A.target.app e (A.π z)

variable {S} {A : C.Access e} {z w : C.D}

lemma Agree.eq (h : S.Agree A) (z : C.D) :
    sect X e (S.mark C z) = S.proj.app e (A.π z) := by
  rw [← S.sect_target, h z]; rfl

lemma Agree.ends (h : S.Agree A) (i : U.I)
    (hz : A.π z = S.B.T.O.geometric e (U.pt i)) :
    S.Ends e U i (S.mark C z) := by
  unfold Ends; rw [h.eq,hz]; exact S.proj.naturality ..

lemma Agree.center (h : S.Agree A) {M : C.Mark U}
    (v : A.Visits M) (i : U.I) : S.Ends e U i (S.mark C (M.d i 0)) :=
  h.ends i (v i)


namespace Lift

variable (W : S.Lift A n)

/-- Corresponding lift to the blade tower. -/
def g (z : C.D) : (S.B.T.X n).pt e :=
  S.A.lift n (A.π z) (W.y z) (W.over z)

lemma lift : Continuous W.g ∧ ∀ z,
    (S.B.T.p n).app e (W.g z) = S.B.T.j.app e (A.π z) := by
  let f : C.D → (Sch.fiberProd S.A.target (S.L.system.map n)).pt e :=
    fun z => ⟨(A.π z,W.y z),(W.over z).symm⟩
  have hf : Continuous f := (Sch.fiberSquare ..).continuous_iff.mpr ⟨A.cont,W.y.continuous⟩
  exact ⟨((S.A.liftMap n).continuous_app e).comp hf,fun _ => S.A.p_lift ..⟩

lemma drop_label (i : U.Index n)
    (hz : A.π z = S.B.T.O.geometric e (U.pt i.base)) :
    (S.L.proj n).map.app e ((S.L.high n).D.Y.geometric e (S.A.label i)) =
      S.A.target.app e (A.π z) := by
  rw [hz]
  exact ((S.L.proj n).map.naturality e rfl _).trans
    ((congrArg _ (S.A.map_label i)).trans (S.A.target.naturality e rfl _).symm)


def Hits (i : U.Index n) (z : C.D) : Prop :=
  A.π z = S.B.T.O.geometric e (U.pt i.base) ∧
  W.g z = (S.B.T.X n).toSch.geometric e i.pt

lemma hits_iff (i : U.Index n)
    (hz : A.π z = S.B.T.O.geometric e (U.pt i.base)) :
    W.Hits i z ↔ W.y z = (S.L.high n).D.Y.geometric e (S.A.label i) := by
  rw [Hits,and_iff_right hz,← S.A.lift_label]
  unfold Sch.geometric g
  rw [S.A.map_lift]
  simp only [Sch.geometric] at hz
  simp only [← hz]
  exact (inj ..)
where
  inj (o : S.B.T.O.pt e) (y y' : (S.L.system.Y n).pt e) {hy hy'} :
      S.A.lift n o y hy = S.A.lift n o y' hy' ↔ y = y' := by
    change ((S.A.liftEquiv n o) ⟨y,hy⟩).1 = ((S.A.liftEquiv n o) ⟨y',hy'⟩).1 ↔ _
    rw [← Subtype.ext_iff,Equiv.apply_eq_iff_eq,Subtype.ext_iff]

lemma exists_through (i : U.Index n)
    (hz : A.π z = S.B.T.O.geometric e (U.pt i.base)) :
    ∃ W : S.Lift A n, W.Hits i z := by
  obtain ⟨y,⟨hy,h⟩,-⟩ := ((S.L.proj n).map.isCoveringMap_app e).existsUnique_continuousMap_lifts
    ⟨_,(S.A.target.continuous_app e).comp A.cont⟩ z _ (drop_label i hz)
  exact ⟨⟨y,fun w => congrFun h w⟩,(hits_iff _ i hz).mpr hy⟩


def trace : C(C.D,(S.hi n).D.Y.pt e) :=
  ⟨_,((S.clip n).map.continuous_app e).comp W.y.continuous⟩

lemma hit_trace {i : U.Index n} (h : W.Hits i z) :
    W.trace z = (S.hi n).D.Y.geometric e (S.label i).1 := by
  change (S.clip n).map.app e (W.y z) = _
  rw [(W.hits_iff _ h.1).mp h]
  exact (S.clip n).map.naturality e rfl (S.A.label i)

lemma arch (h : S.Agree A) (z : C.D) :
    (S.hi n).D.arch e (W.trace z) = sect X e (S.mark C z) := by
  rw [h.eq]
  change ((S.clip n).map ≫ (S.hi n).D.f).app e (W.y z) = _
  rw [(S.clip n).over, ← (S.L.proj n).over]
  exact congrArg _ (W.over z)

/-- Validity propagates along lifts. -/
lemma valid_next (h : S.Agree A)
    {i : U.Index n} {j : V.Index n} (hi : W.Hits i z) (hj : W.Hits j w)
    {q : Arc (cx X a) (S.mark C z)} (hq : S.Valid e i q) (r : Arc z w) :
    S.Valid e j (q.trans (r.map (S.mark C))) := by
  obtain ⟨hi',hq⟩ := hq
  refine ⟨h.ends _ hj.1, ?_⟩
  rw [send_trans (sect X e : C(X.pt incQ,(base X).pt e)) (sect_cx ..) hi', Cover.walk_trans, hq]
  rw [← send_rfl]
  exact ((S.hi n).D.walk_iff ..).mpr
    ⟨send W.trace (W.hit_trace hi) (W.hit_trace hj) r,
      send_square (W.arch h) r⟩

end Lift
end Stage
end Slice

end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
