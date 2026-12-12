import OAI.Geometry.ExoticSphere.BarHolonomy

/-!
For punctures on the real line, slit planes give upper and lower paths through each gap. Their
transition elements determine the meridians and the product relation on a pair of pants.
-/

namespace OAI.Geometry.ExoticSphere.PunctureHolonomy

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.Transport
  OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient
open scoped PathOrder
noncomputable section
variable {n : ℕ} {X : Type} [TopologicalSpace X]

structure RealPunctures (n : ℕ) where
  puncture : Fin n → ℝ
  gapCenter : Fin (n+1) → ℝ
  left_lt (i : Fin n) : gapCenter i.castSucc < puncture i
  lt_right (i : Fin n) : puncture i < gapCenter i.succ

abbrev xy (x y : ℝ) := (⟨x, y⟩ : ℂ)

lemma continuous_xy : Continuous fun p : ℝ × ℝ => xy p.1 p.2 :=
  Complex.equivRealProdCLM.symm.continuous

@[fun_prop] lemma continuous_xy_comp {x y : X → ℝ} (h : Continuous x) (k : Continuous y) :
    Continuous (fun s => xy (x s) (y s)) :=
  continuous_xy.comp (h.prodMk k)

def lerp (a b : ℝ) (t : I) := (1-t.val)*a+t.val*b

@[simp] lemma lerp_zero (x y : ℝ) : lerp x y 0 = x := by simp [lerp]

@[simp] lemma lerp_one (x y : ℝ) : lerp x y 1 = y := by simp [lerp]

@[fun_prop] lemma continuous_lerp {x y : X → ℝ} {t : X → I} (h : Continuous x) (k : Continuous y)
    (s : Continuous t) :
    Continuous (fun u => lerp (x u) (y u) (t u)) := by
  unfold lerp; fun_prop

lemma lerp_lt (t : I) {x y z : ℝ} (h : x < z) (k : y < z) : lerp x y t < z := by
 unfold lerp
 rcases eq_or_lt_of_le t.2.1 with H|H; rw [← H]; simpa; nlinarith only [H,t.2.2,h,k]

lemma lt_lerp (t : I) {x y z : ℝ} (h : z < x) (k : z < y) : z < lerp x y t := by
 unfold lerp
 rcases eq_or_lt_of_le t.2.1 with H|H; rw [← H]; simpa; nlinarith only [H,t.2.2,h,k]

namespace RealPunctures
variable (P : RealPunctures n)

lemma gapCenter_strictMono : StrictMono P.gapCenter :=
  Fin.strictMono_iff_lt_succ.mpr (fun i => (P.left_lt i).trans (P.lt_right i))

lemma puncture_strictMono : StrictMono P.puncture := by
  intro i j h; exact (P.lt_right i).trans_le ((P.gapCenter_strictMono.monotone (show i.succ ≤ j.castSucc from by simpa using h)).trans (P.left_lt j).le)

def plane : Set ℂ := {x |∀ i, x≠xy (P.puncture i) 0}

variable (b : Bool)

def sign (b : Bool) : ℝ := if b then 1 else -1

def OnSide (b : Bool) (x : ℝ) := 0 < sign b*x

def AvoidsRays (v : ℂ) := ∀ i, v.re = P.puncture i → OnSide b v.im

lemma mem_plane {x : ℂ} (h : P.AvoidsRays b x) : x ∈ P.plane := by
  rintro i h'; have k := h i (congrArg Complex.re h'); rw [(show x.im = 0 from congrArg Complex.im h')] at k; simp [OnSide] at k

def InGap (i : Fin (n+1)) (x : ℝ) :=
  ∀ j : Fin n, (j.castSucc < i → P.puncture j < x) ∧ (i ≤ j.castSucc → x < P.puncture j)

lemma ne_puncture {x : ℝ} {i} (h : P.InGap i x) (j : Fin n) : x≠P.puncture j := by rcases lt_or_ge j.castSucc i with u|u; exact ((h j).1 u).ne'; exact ((h j).2 u).ne

lemma avoidsRays_of_gap {x : ℝ} {i} (h : P.InGap i x) (y) : P.AvoidsRays b (xy x y) :=
  fun j k => False.elim (P.ne_puncture h j k)

lemma gapCenter_mem (i : Fin (n+1)) : P.InGap i (P.gapCenter i) := by
  intro j; refine ⟨fun h => ?_, fun k => ((P.gapCenter_strictMono.monotone k).trans_lt (P.left_lt j))⟩
  exact (P.lt_right j).trans_le (P.gapCenter_strictMono.monotone ((show j.val+1 ≤ i.val from h)))

lemma exists_gap (x : ℝ) (h : ∀ i, x ≠ P.puncture i) : ∃ j, P.InGap j x := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter (fun i => x < P.puncture i)
  by_cases e : L.Nonempty
  · let i := L.min' e; have k : x < P.puncture i := (Finset.mem_filter.mp (Finset.min'_mem L e)).2
    refine ⟨i.castSucc, fun j => ⟨?_, fun p => k.trans_le (P.puncture_strictMono.monotone
            (by simpa using p))⟩⟩
    intro u; by_contra! H; exact not_lt_of_ge (Finset.min'_le L j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne H (h _)⟩)) (show j < i by simpa using u)
  refine ⟨Fin.last n, fun j => ⟨fun _ => ?_, fun p => ?_⟩⟩
  · exact lt_of_not_ge fun E => e ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne E (h _)⟩⟩
  exact False.elim (not_lt_of_ge (show n ≤ j.val from p) j.isLt)

abbrev slitPlane (b : Bool) := {x : P.plane | P.AvoidsRays b (x:ℂ)}

lemma isOpen_slitPlane : IsOpen (P.slitPlane b) := by
  let e (i) := ({x : P.plane | (x:ℂ).re ≠ P.puncture i} ∪ {x : P.plane | OnSide b (x:ℂ).im})
  have E (i) : IsOpen (e i) := by
    let g : Continuous fun (x : P.plane) => sign b*(x:ℂ).im := by fun_prop
    exact ((isClosed_singleton (x := P.puncture i)).isOpen_compl.preimage
        (Complex.continuous_re.comp continuous_subtype_val)).union (isOpen_Ioi.preimage g)
  rw [show P.slitPlane b = iInter e by ext x; simp only [slitPlane, e, AvoidsRays, mem_ofPred_eq, mem_iInter, mem_union]; (apply forall_congr'; intro i; tauto)]; exact isOpen_iInter_of_finite E

lemma mem_of_halfPlane {x : P.plane} (h : 0 ≤ sign b*(x : ℂ).im) : x ∈ P.slitPlane b := by
  intro i k; apply lt_of_le_of_ne h; intro e
  have j : (x : ℂ).im = 0 := (mul_eq_zero.mp e.symm).resolve_left (by cases b <;> simp [sign])
  exact x.2 i (Complex.ext k j)

lemma cover (x : P.plane) : x ∈ P.slitPlane true ∨ x ∈ P.slitPlane false := by
  rcases le_total 0 (x:ℂ).im with h|h
  exact Or.inl (P.mem_of_halfPlane true (by simpa [sign] using h)); exact Or.inr (P.mem_of_halfPlane false (by simpa [sign] using h))

lemma gap_of_overlap (x : P.plane) (h : x ∈ P.slitPlane true) (k : x ∈ P.slitPlane false) :
    ∃ i, P.InGap i (x : ℂ).re :=
  P.exists_gap _ (by
  intro i E; have p := h i E; have q := k i E; exact lt_asymm (by simpa only [OnSide,sign,↓reduceIte,one_mul] using (p : OnSide true (x:ℂ).im)) (show (x:ℂ).im<0 by simpa [OnSide,sign] using (q : OnSide false _)))

lemma mem_of_gap {x : P.plane} {j} (h : P.InGap j (x : ℂ).re) : x ∈ P.slitPlane b :=
  fun i q => False.elim (P.ne_puncture h i q)

def horizontalLine (u : ℝ) : P.slitPlane b :=
  have g : P.AvoidsRays b (xy u (sign b)) := fun _ _ => by cases b <;> simp [sign,OnSide]
  ⟨⟨_, P.mem_plane b g⟩, g⟩

lemma continuous_horizontalLine : Continuous (P.horizontalLine b) :=
  Continuous.subtype_mk (Continuous.subtype_mk (continuous_xy_comp (x := id) continuous_id
        (continuous_const (y := sign b))) _) _

def realPart (x : P.slitPlane b) := (x.val : ℂ).re

def retractToLine : C(P.slitPlane b, P.slitPlane b) :=
  ⟨fun x => P.horizontalLine b
      (P.realPart b
        x), by unfold realPart; exact (P.continuous_horizontalLine b).comp (by fun_prop : Continuous fun x : P.slitPlane b => (x.val : ℂ).re)⟩

instance : ContractibleSpace (P.slitPlane b) := by
  let F (x : P.slitPlane b) (t : I) : ℂ := xy (x.val : ℂ).re (lerp (x.val : ℂ).im (sign b) t)
  have H (x : P.slitPlane b) (t : I) : P.AvoidsRays b (F x t) := by
    intro i e; change 0 < sign b * lerp _ _ t
    have h : 0 < sign b*(x.val : ℂ).im := x.2 i e
    rw [show sign b*lerp (x.val : ℂ).im (sign b) t = lerp (sign b*(x.val : ℂ).im) (sign b*sign b) t by unfold lerp; ring]
    exact lt_lerp _ h (by cases b <;> simp [sign])
  let A : ContinuousMap.Homotopy (ContinuousMap.id _) (P.retractToLine b) := {
      toFun u := ⟨⟨F u.2 u.1, P.mem_plane b (H _ _)⟩, H _ _⟩
      continuous_toFun := by unfold F; fun_prop
      map_zero_left := fun x => Subtype.ext <| Subtype.ext <| Complex.ext rfl (lerp_zero ..)
      map_one_left := fun x => Subtype.ext <| Subtype.ext <| Complex.ext rfl (lerp_one ..) }
  let C :
      ContinuousMap.Homotopy (P.retractToLine b) (ContinuousMap.const _ (P.horizontalLine b 0)) := {
      toFun u := P.horizontalLine b (lerp (u.2.val : ℂ).re 0 u.1)
      continuous_toFun := (P.continuous_horizontalLine b).comp (show Continuous _ by fun_prop)
      map_zero_left := fun x => congrArg (P.horizontalLine b) (lerp_zero ..)
      map_one_left := fun x => congrArg (P.horizontalLine b) (lerp_one ..) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨P.horizontalLine b 0, ⟨A.trans C⟩⟩

variable {P}

def segment {x y : P.plane} {j : Fin (n+1)} (_h : P.InGap j (x : ℂ).re) (_k : P.InGap j (y : ℂ).re)
    (t : I) :
    ℂ :=
  xy (lerp (x : ℂ).re (y : ℂ).re t) (lerp (x : ℂ).im (y : ℂ).im t)

lemma segment_mem_gap {x y : P.plane} {j : Fin (n+1)} (h : P.InGap j (x : ℂ).re)
    (k : P.InGap j (y : ℂ).re) (t : I) :
    P.InGap j (segment h k t).re :=
  fun i => ⟨fun w => lt_lerp _ ((h i).1 w) ((k i).1 w), fun v => lerp_lt _ ((h i).2 v) ((k i).2 v)⟩

def gapPath {x y : P.plane} {j : Fin (n+1)} (h : P.InGap j (x : ℂ).re) (k : P.InGap j (y : ℂ).re) :
    Path x y where
 toFun u := ⟨segment h k u, P.mem_plane true (P.avoidsRays_of_gap true (segment_mem_gap h k u) _)⟩
 continuous_toFun := by unfold segment; fun_prop
 source' := Subtype.ext (Complex.ext (lerp_zero ..) (lerp_zero ..))
 target' := Subtype.ext (Complex.ext (lerp_one ..) (lerp_one ..))

lemma gapPath_mem {x y : P.plane} {j : Fin (n+1)} (h : P.InGap j (x : ℂ).re)
    (k : P.InGap j (y : ℂ).re) (t : I) :
    gapPath h k t ∈ P.slitPlane b :=
  P.mem_of_gap b (segment_mem_gap h k t)

end RealPunctures
end

end OAI.Geometry.ExoticSphere.PunctureHolonomy

/-! ## Ordered real-line group generators -/

namespace OAI.Geometry.ExoticSphere.PunctureHolonomy.RealPunctures

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.Transport
  OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient
open scoped PathOrder
noncomputable section
variable {n : ℕ} {P : RealPunctures n} {b : Bool} {x y z : P.plane}
 {G : Type*} [Group G] (T : Transport P.plane G) {K : Subgroup G}

-- Total, ignoring unused values off rays.
def transportIn (b : Bool) (x y : P.plane) : G := by
  classical exact if h : x ∈ P.slitPlane b ∧ y ∈ P.slitPlane b then (T.pull (inclusionMap _)).eval (chosenPathClass (⟨x, h.1⟩ : P.slitPlane b) (⟨y, h.2⟩ : P.slitPlane b)) else 1

variable (h : x ∈ P.slitPlane b) (k : y ∈ P.slitPlane b) (l : z ∈ P.slitPlane b)

lemma transportIn_eq_eval (γ : PathClass (⟨x, h⟩ : P.slitPlane b) ⟨y, k⟩) :
    transportIn T b x y = (T.pull (inclusionMap _)).eval γ := by
  rw [transportIn, dite_eq_left (And.intro h k)]; apply congrArg _ (Subsingleton.elim ..)

lemma transportIn_eq_walk (p : Path x y) (k : ∀ t, p t ∈ P.slitPlane b) :
    transportIn T b x y = T.walk p := by
  let Y : Curve (P.slitPlane b) := ⟨fun t => ⟨p t, k t⟩, p.continuous.subtype_mk _⟩
  let Z : Path (⟨x, (p.source ▸ k 0)⟩ : P.slitPlane b) (⟨y, p.target ▸ k 1⟩ : P.slitPlane b) :=
    ⟨Y, Subtype.ext p.source, Subtype.ext p.target⟩
  rw [transportIn_eq_eval T _ _ (Path.Homotopic.Quotient.mk Z)]; rfl

include h k l in
lemma transportIn_trans : transportIn T b x y * transportIn T b y z = transportIn T b x z := by

 let H := chosenPathClass (⟨x, h⟩ : P.slitPlane b) ⟨y, k⟩
 let R := chosenPathClass (⟨y, k⟩ : P.slitPlane b) ⟨z, l⟩
 rw [transportIn_eq_eval T _ _ H, transportIn_eq_eval T _ _ R, transportIn_eq_eval T _ _ (H ◇> R),
     eval_trans]
include h
lemma transportIn_refl : transportIn T b x x = 1 :=
  (transportIn_eq_eval T h h (.refl _)).trans (eval_refl ..)
include k
lemma transportIn_symm : transportIn T b x y = (transportIn T b y x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, transportIn_trans T h k h, transportIn_refl T h]
omit h k
lemma transports_agree {i : Fin (n+1)} (h : P.InGap i (x : ℂ).re) (k : P.InGap i (y : ℂ).re) :
    transportIn T true x y = transportIn T false x y :=
  (transportIn_eq_walk T (gapPath h k) (gapPath_mem true h k)).trans
    (transportIn_eq_walk T (gapPath h k) (gapPath_mem false h k)).symm

variable (P) in
def gapPoint (k : Fin (n+1)) : P.plane :=
  ⟨xy (P.gapCenter k) 0, P.mem_plane true (P.avoidsRays_of_gap true (P.gapCenter_mem k) 0)⟩

variable (P) in
lemma gapPoint_mem_gap (i) : P.InGap i (P.gapPoint i).val.re := P.gapCenter_mem i

variable (P) in
lemma gapPoint_mem_slitPlane (b i) : P.gapPoint i ∈ P.slitPlane b :=
  P.mem_of_gap _ (P.gapPoint_mem_gap i)

variable (P) in
abbrev basePoint := P.gapPoint 0

def upperTransport (x : P.plane) := transportIn T true P.basePoint x

def lowerTransport (x : P.plane) := transportIn T false P.basePoint x

def transition (x : P.plane) := lowerTransport T x*(upperTransport T x)⁻¹

lemma transition_constant {i : Fin (n+1)} (h : P.InGap i (x : ℂ).re) (k : P.InGap i (y : ℂ).re) :
    transition T x = transition T y := by
  have g (b) :=
    transportIn_trans T (P.gapPoint_mem_slitPlane b 0) (P.mem_of_gap b h) (P.mem_of_gap b k)
  unfold transition lowerTransport upperTransport; change transportIn T false (P.gapPoint 0) x *(transportIn T true (P.gapPoint 0) x)⁻¹ = transportIn T false (P.gapPoint 0) y*(transportIn T true (P.gapPoint 0) y)⁻¹; rw [← g, ← g, transports_agree T h k]; group

def intervalHolonomy (i j : Fin (n+1)) :=
  (transition T (P.gapPoint i))⁻¹*transition T (P.gapPoint j)

def meridian (i : Fin n) := intervalHolonomy T i.castSucc i.succ

lemma intervalHolonomy_trans (i j k : Fin (n+1)) :
    intervalHolonomy T i j*intervalHolonomy T j k = intervalHolonomy T i k := by
  unfold intervalHolonomy; group

lemma intervalHolonomy_eq {i j : Fin (n+1)} (h : P.InGap i (x : ℂ).re) (k : P.InGap j (y : ℂ).re) :
    intervalHolonomy T i j = upperTransport T x*transportIn T false x y*(upperTransport T y)⁻¹ := by
  unfold intervalHolonomy; rw [transition_constant T (P.gapPoint_mem_gap i) h, transition_constant T (P.gapPoint_mem_gap j) k]
  have e : lowerTransport T y = lowerTransport T x*transportIn T false x y :=
    (transportIn_trans T (P.gapPoint_mem_slitPlane false 0) (P.mem_of_gap _ h)
        (P.mem_of_gap _ k)).symm
  unfold transition; rw [e]; group

lemma intervalHolonomy_conj {i j : Fin (n+1)} (h : P.InGap i (x : ℂ).re)
    (k : P.InGap j (y : ℂ).re) :
    intervalHolonomy T i j = MulAut.conj (upperTransport T x)
      (transportIn T false x y*transportIn T true y x) := by
  have e :=
    transportIn_trans T (x := P.basePoint) (P.gapPoint_mem_slitPlane true 0) (P.mem_of_gap true k)
      (P.mem_of_gap true h)
  change upperTransport T y * _ = upperTransport T x at e
  rw [intervalHolonomy_eq T h k, MulAut.conj_apply, show transportIn T true y x = (upperTransport T y)⁻¹* upperTransport T x from eq_inv_mul_of_mul_eq e]; group

lemma upperTransport_basePoint : upperTransport T P.basePoint = 1 :=
  transportIn_refl T (P.gapPoint_mem_slitPlane _ 0)

lemma lowerTransport_basePoint : lowerTransport T P.basePoint = 1 :=
  transportIn_refl T (P.gapPoint_mem_slitPlane _ 0)

lemma transition_mem (h : ∀ i, meridian T i ∈ K) (i : Fin (n+1)) :
    transition T (P.gapPoint i) ∈ K := by
  induction i using Fin.induction with
  | zero => change transition T P.basePoint∈_; rw [transition, lowerTransport_basePoint, upperTransport_basePoint, inv_one, one_mul]; exact K.one_mem
  | succ i ih =>
    have e := K.mul_mem ih (h i); unfold meridian intervalHolonomy at e; simpa using e

def gauge (x : P.plane) : G := by
  classical exact if x ∈ P.slitPlane true then upperTransport T x else lowerTransport T x

lemma gauge_upper (h : x ∈ P.slitPlane true) : gauge T x = upperTransport T x := by
  rw [gauge, ite_eq_left h]

lemma gauge_lower_mem (L : ∀ i, meridian T i ∈ K) (h : x ∈ P.slitPlane false) :
    gauge T x*(lowerTransport T x)⁻¹ ∈ K := by
  by_cases k : x ∈ P.slitPlane true
  · obtain ⟨i, k'⟩ := P.gap_of_overlap x k h
    have e : transition T x∈K := by rw [transition_constant T k' (P.gapPoint_mem_gap i)]; exact transition_mem T L _
    rw [gauge_upper _ k]; exact (show (transition T x)⁻¹ = upperTransport T x*(lowerTransport T x)⁻¹ from by unfold transition; group) ▸ K.inv_mem e
  rw [gauge, ite_eq_right k, mul_inv_cancel]; exact K.one_mem

lemma generated_by_meridians (u : ∀ i, meridian T i ∈ K) : T.HolonomyLE P.basePoint K := by
  let L := T.adjust (gauge T)
  have h (x y : P.slitPlane true) (p : PathClass x y) :
      (L.pull (inclusionMap (P.slitPlane true))).eval p = 1 := by
    rw [((Gauge.adjust T _).pull (inclusionMap _)).eval, ←transportIn_eq_eval T x.2 y.2]
    change gauge T x * _ * (gauge T y)⁻¹ = _
    rw [gauge_upper _ x.2, gauge_upper _ y.2, mul_inv_eq_one]; exact transportIn_trans T (P.gapPoint_mem_slitPlane true 0) x.2 y.2
  have k (x y : P.slitPlane false) (p : PathClass x y) :
      (L.pull (inclusionMap (P.slitPlane false))).eval p ∈ K := by
    let u₁ := gauge_lower_mem T u x.2; let u₂ := gauge_lower_mem T u y.2
    rw [((Gauge.adjust T _).pull (inclusionMap _)).eval, ← transportIn_eq_eval T x.2 y.2]
    change gauge T x * transportIn T false _ _ * (gauge T y)⁻¹ ∈ K
    rw [show transportIn T false x y = (lowerTransport T x)⁻¹*lowerTransport T
        y from eq_inv_mul_of_mul_eq (transportIn_trans T (P.gapPoint_mem_slitPlane _ 0) x.2 y.2)]
    convert K.mul_mem u₁ (K.inv_mem u₂) using 1; group
  have G : L.MapsInto K := by
    apply MapsInto.of_eval; intro x y p
    apply L.mem_of_cover K P.isOpen_slitPlane (fun x => (P.cover x).elim (fun h => ⟨true, h⟩)
        (fun h => ⟨false, h⟩)) _ p
    rintro (_|_) c
    · exact k _ _ (curveClass c)
    change (L.pull _).eval (curveClass c) ∈ K; exact (h _ _ (curveClass c)).symm ▸ K.one_mem
  apply (G.holonomyLE P.basePoint).gauge (Gauge.adjust T _).symm; rw [gauge_upper _ (P.gapPoint_mem_slitPlane _ 0), upperTransport_basePoint, inv_one]; exact K.one_mem

end

end OAI.Geometry.ExoticSphere.PunctureHolonomy.RealPunctures

/-!
## Enclosure by a circular frame

Orientation conventions for arcs in the plane diagrams.
-/

namespace OAI.Geometry.ExoticSphere.PunctureHolonomy.RealPunctures

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.Transport
  OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient TorusHolonomy
open scoped PathOrder
noncomputable section
variable {n : ℕ} {P : RealPunctures n} {G : Type*} [Group G] (T : Transport P.plane G)

structure IsCircle (f : C(Circle, P.plane)) (x r : ℝ) : Prop where
  pos : 0 < r
  parametrize z : (f z : ℂ) = (x : ℂ)+r • (z : ℂ)

variable {f : C(Circle, P.plane)} {x r : ℝ} (H : IsCircle f x r)
namespace IsCircle
include H
lemma base_neg : (f negOne : ℂ) = ((x-r : ℝ) : ℂ) := by
  rw [H.parametrize, coe_negOne, Manifold.Surface.real_smul_eq_mul]; push_cast; ring

lemma base_one : (f 1 : ℂ) = ((x+r : ℝ) : ℂ) := by
  rw [H.parametrize, Manifold.Surface.real_smul_eq_mul]; simp

lemma upper_mem (z : Circle) (h : 0 ≤ (z : ℂ).im) : f z ∈ P.slitPlane true :=
  P.mem_of_halfPlane true (by
  rw [H.parametrize]; simpa [sign] using mul_nonneg H.pos.le h)

lemma lower_mem (z : Circle) (h : (z : ℂ).im ≤ 0) : f z ∈ P.slitPlane false :=
  P.mem_of_halfPlane false
    (by rw [H.parametrize]; simpa [sign] using mul_nonpos_of_nonneg_of_nonpos H.pos.le h)

lemma holonomy_eq_product :
    circleHolonomy (T.pull f) negOne 1 = transportIn T false (f negOne) (f 1)*transportIn T true
      (f 1) (f negOne) := by
  rw [transportIn_eq_walk (p := lowerArc.map f.continuous) T (fun t => H.lower_mem _
        (lowerArc_im_nonpos t)), transportIn_eq_walk (p := upperArc.map f.continuous) T
      (fun t => H.upper_mem _ (upperArc_im_nonneg t))]
  exact walk_positiveLoop (T.pull f)

lemma conjugate_holonomy {i j : Fin (n+1)} (e : P.InGap i (x-r)) (k : P.InGap j (x+r)) :
    MulAut.conj (upperTransport T (f negOne)) (circleHolonomy (T.pull f) negOne 1) =
      intervalHolonomy T i j := by
  have g : P.InGap i (f negOne:ℂ).re := by rw [H.base_neg]; exact e
  have m : P.InGap j (f 1:ℂ).re := by rw [H.base_one]; exact k
  rw [H.holonomy_eq_product, intervalHolonomy_conj T g m]

open scoped IsMulCommutative in
lemma holonomy_commutative (T : Transport P.plane G) [IsMulCommutative G] {i j : Fin (n+1)}
    (e : P.InGap i (x-r)) (k : P.InGap j (x+r)) :
    circleHolonomy (T.pull f) negOne 1 = intervalHolonomy T i j := by
  rw [← H.conjugate_holonomy T e k]; simp only [MulAut.conj_apply]; rw [mul_comm (upperTransport T (f negOne))]
  group

end IsCircle
end

end OAI.Geometry.ExoticSphere.PunctureHolonomy.RealPunctures

namespace OAI.Geometry.ExoticSphere.PunctureHolonomy.RealPunctures

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.Transport
  OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient
open TorusHolonomy hiding Slope torusLoop
open scoped PathOrder
noncomputable section
variable {n : ℕ} {P : RealPunctures n} {G : Type*} [Group G] (T : Transport P.plane G)
open MulAut (conj)
variable {x : P.plane} (H : x ∈ P.slitPlane true)
include H
lemma generated_at (K : Subgroup G) (k : ∀ i, conj (transportIn T true x P.basePoint)
      (meridian T i) ∈ K) :
    T.HolonomyLE x K := by
  let S := K.comap (conj (transportIn T true x P.basePoint)).toMonoidHom
  have l : T.HolonomyLE P.basePoint S := generated_by_meridians T k
  have h : P.basePoint ∈ P.slitPlane true := P.gapPoint_mem_slitPlane true 0
  let P' := chosenPathClass (⟨x, H⟩ : P.slitPlane true) ⟨P.basePoint, h⟩
  let R := P'.map (inclusionMap _)
  have r : transportIn T true x P.basePoint = T.eval R :=
    (transportIn_eq_eval T _ _ P').trans (T.pull_eval _ _)
  apply HolonomyLE.iff_pathClass.2; intro u; have s := l.mem (R.symm ◇> u ◇> R)
  change transportIn T true x P.basePoint * (T.eval (_ ◇> _)) *
    (transportIn T true x P.basePoint)⁻¹ ∈ K at s
  rw [r, eval_trans, eval_trans, eval_symm] at s; group at s; exact s
omit H
lemma intervalHolonomy_rebase (x : P.plane) (H : x ∈ P.slitPlane true) {y z : P.plane}
    {i j : Fin (n+1)} (l : P.InGap i (y : ℂ).re) (r : P.InGap j (z : ℂ).re) :
    conj (transportIn T true x P.basePoint) (intervalHolonomy T i j) = conj (transportIn T true x y)
      (transportIn T false y z*transportIn T true z y) := by
  rw [intervalHolonomy_conj T l r]
  rw [← GroupTheory.ParitySubgroup.conj_comp_apply]
  rw [upperTransport, transportIn_trans T H (P.gapPoint_mem_slitPlane true 0) (P.mem_of_gap _ l)]

-- Wind from opposite pole (+1).
lemma circleHolonomy_rebase (T : Transport Circle G) (w : ℤ) {x y : Circle} (p : PathClass x y) :
    circleHolonomy T x w = conj (T.eval p) (circleHolonomy T y w) := homotopy_conj T
      (fun x => x.1 * Manifold.TorusModel.Tube.positiveCircleLoop x.2 ^ w) (by fun_prop)
      (fun x => circleLoop w x) (fun x t => rfl) p

lemma IsCircle.holonomy_from_right (x : ℝ) (r : ℝ) (f : C(Circle, P.plane)) (H : IsCircle f x r) :
    circleHolonomy (T.pull f) 1 1 = transportIn T true (f 1) (f negOne)*transportIn T false
      (f negOne) (f 1) := by
  have E : (T.pull f).walk upperArc = transportIn T true (f 1) (f negOne) :=
    (transportIn_eq_walk T (p := upperArc.map f.continuous) (fun t => H.upper_mem _
          (upperArc_im_nonneg t))).symm
  rw [circleHolonomy_rebase _ _ (Path.Homotopic.Quotient.mk upperArc), show (T.pull f).eval (Path.Homotopic.Quotient.mk upperArc) = _ from E, H.holonomy_eq_product, MulAut.conj_apply]; group

lemma holonomy_at_right {f : C(Circle, P.plane)} {x r : ℝ} (h : IsCircle f x r) {i j : Fin (n+1)}
    (u : P.InGap i (x-r)) (l : P.InGap j (x+r)) :
    conj (transportIn T true (f 1) P.basePoint) (intervalHolonomy T i j) =
      circleHolonomy (T.pull f) 1 1 := by
  have e : P.InGap i ((f negOne) : ℂ).re := h.base_neg ▸ u
  have k : P.InGap j ((f 1) : ℂ).re := h.base_one ▸ l
  rw [IsCircle.holonomy_from_right _ _ _ _ h, intervalHolonomy_rebase T (f 1) (P.mem_of_gap true k) e k, MulAut.conj_apply]; group

lemma holonomy_at_left {f : C(Circle, P.plane)} {x r : ℝ} (h : IsCircle f x r) {i j : Fin (n+1)}
    (u : P.InGap i (x-r)) (l : P.InGap j (x+r)) :
    conj (transportIn T true (f negOne) P.basePoint) (intervalHolonomy T i j) =
      circleHolonomy (T.pull f) negOne 1 := by
  have e : P.InGap i ((f negOne) : ℂ).re := h.base_neg ▸ u
  have k : P.InGap j ((f 1) : ℂ).re := h.base_one ▸ l
  rw [h.holonomy_eq_product T, intervalHolonomy_rebase T (f negOne) (P.mem_of_gap true e) e k,
      transportIn_refl T (P.mem_of_gap true e), map_one, MulAut.one_apply]

end

end OAI.Geometry.ExoticSphere.PunctureHolonomy.RealPunctures

namespace OAI.Geometry.ExoticSphere.PunctureHolonomy.Pants

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CollarWidth Lattice.Pants CableGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open RealPunctures
open TorusHolonomy hiding Slope torusLoop
open scoped PathOrder ContDiff
noncomputable section
variable {n : ℕ} {G : Type*} [Group G]

def punctures : RealPunctures 2 where
 puncture := ![0, 1]
 gapCenter := ![-1, 1/2, 2]
 left_lt i := by fin_cases i <;> norm_num
 lt_right i := by fin_cases i <;> norm_num

abbrev puncturedPlane := punctures.plane

abbrev pantsRegion := pants.complement

lemma mem_puncturedPlane (x : ℂ) : x ∈ Pants.puncturedPlane ↔ x ≠ 0 ∧ x ≠ 1 := by
  refine ⟨fun h => ⟨h 0, h 1⟩, fun ⟨a, b⟩ i => ?_⟩; fin_cases i; exact a; exact b

lemma plane_mem_iff (x : ℂ) : ofComplex x ∈ Punctures.punctured pants ↔ x ∈ puncturedPlane := by
  have k :
      Punctures.punctured pants = ({ofComplex 0, ofComplex 1, infty}ᶜ : Set RiemannSphere) := by
    apply congrArg fun (s : Set RiemannSphere) => sᶜ
    have b : (pants.chart B).center = ofComplex 0 := diskB.center_affineChart _
    have c : (pants.chart C).center = ofComplex 1 := diskC.center_affineChart _
    have d : (pants.chart A).center = infty := diskA.center_infinityChart
    ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i; exact Or.inl b; exact Or.inr (Or.inl c); exact Or.inr (Or.inr d)
    rintro (e|e|e) <;> rw [e]
    exact ⟨B, b⟩; exact ⟨C, c⟩; exact ⟨A, d⟩
  rw [k]; simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, mem_puncturedPlane]; constructor
  · intro h; exact ⟨fun k => h (Or.inl (congrArg ofComplex k)), fun k => h (Or.inr (Or.inl (congrArg ofComplex k)))⟩
  rintro ⟨u,p⟩ (h|h|h); exact u (isOpenEmbedding_ofComplex.injective h); exact p (isOpenEmbedding_ofComplex.injective h); exact ofComplex_ne_infty x h

def inclusion : C(Pants.puncturedPlane, Punctures.punctured pants) :=
  ⟨fun x => ⟨ofComplex x.val, (plane_mem_iff _).2 x.2⟩,
      (isOpenEmbedding_ofComplex.continuous.comp continuous_subtype_val).subtype_mk _⟩

def planeMap : C(pantsRegion, Pants.puncturedPlane) :=
  ⟨fun x => ⟨pants.planeCoord x, (plane_mem_iff _).1
        ((pants.ofComplex_planeCoord infinity_notMem x).symm ▸ Punctures.subset_punctured pants
          x.2)⟩,
  (pants.continuous_planeCoord infinity_notMem).subtype_mk _⟩

def retraction := (Punctures.retract pants).comp inclusion

lemma inclusion_planeMap (x : pantsRegion) : inclusion (planeMap x) = Punctures.inclusion pants x :=
  Subtype.ext (pants.ofComplex_planeCoord infinity_notMem x)

lemma retract_planeMap (x : pantsRegion) : retraction (planeMap x) = x := by
  unfold retraction; rw [ContinuousMap.comp_apply, inclusion_planeMap, Punctures.retract_inclusion]

def leg (P : Manifold.Surface.DiskFamily RiemannSphere.smoothStructure (Fin n)) (i : Fin n) :
    C(Circle, P.complement) :=
  P.collaredSurface.collar.boundaryMap.comp (rightSlice i)

lemma finite_chart (r : Pants.RoundDisk) (z : ℂ) (v : Circle) :
    (r.affineChart z).collar (v, 0) = ofComplex (z+r.scale • (v : ℂ)) := by
  change ofComplex (z+r.scale • r.collarWidth.outward (v, 0)) = _; rw [r.collarWidth.outward_zero]

lemma infinity_chart (r : Pants.RoundDisk) (v : Circle) :
    r.infinityChart.collar (v, 0) = ofComplex (r.scale⁻¹ • ((v⁻¹ : Circle) : ℂ)) := by
  change ofReciprocal (0+r.scale • r.collarWidth.outward (v, 0)) = _; rw [r.collarWidth.outward_zero, zero_add, ofReciprocal_eq_ofComplex_inv (r.scale • _) (ray_ne_zero _ _ r.scale_pos.ne')]; congr 1
  simp [mul_comm]

lemma planeMap_leg (i : Fin 3) (v : Circle) :
    ofComplex (planeMap (leg pants i v)) = (pants.chart i).collar (v, 0) :=
  pants.ofComplex_planeCoord infinity_notMem _

abbrev boundaryB := planeMap.comp (leg pants B)

abbrev boundaryC := planeMap.comp (leg pants C)

abbrev boundaryA := planeMap.comp (leg pants A)

abbrev reversedA := boundaryA.comp (⟨fun x => x⁻¹, continuous_inv⟩ : C(Circle, Circle))

lemma isCircle_B : IsCircle boundaryB 0 (1/64) := ⟨by norm_num, fun z => by
  rw [Complex.ofReal_zero]; exact isOpenEmbedding_ofComplex.injective ((planeMap_leg B z).trans (finite_chart diskB 0 z))⟩

lemma isCircle_C : IsCircle boundaryC 1 (1/16) := ⟨by norm_num, fun z => by
  rw [Complex.ofReal_one]; exact isOpenEmbedding_ofComplex.injective ((planeMap_leg C z).trans (finite_chart diskC 1 z))⟩

lemma isCircle_A : IsCircle reversedA 0 16 := ⟨by norm_num, fun z => by
  have e : (reversedA z : ℂ) = (1/16 : ℝ)⁻¹ • (((z⁻¹)⁻¹ : Circle) : ℂ) :=
    isOpenEmbedding_ofComplex.injective ((planeMap_leg A z⁻¹).trans (infinity_chart diskA _))
  rw [e, inv_inv]; norm_num⟩

lemma left_gap_B : punctures.InGap 0 (0-1/64) := by
  intro j; fin_cases j <;> norm_num [punctures, Fin.lt_def]

lemma right_gap_B : punctures.InGap 1 (0+1/64) := by
  intro j; fin_cases j <;> norm_num [punctures, Fin.lt_def]

lemma left_gap_C : punctures.InGap 1 (1-1/16) := by
  intro j; fin_cases j <;> norm_num [punctures, Fin.lt_def]

lemma right_gap_C : punctures.InGap 2 (1+1/16) := by
  intro j; fin_cases j <;> norm_num [punctures, Fin.lt_def]

lemma left_gap_A : punctures.InGap 0 (0-16) := by
  intro j; fin_cases j <;> norm_num [punctures, Fin.lt_def]

lemma right_gap_A : punctures.InGap 2 (0+16) := by
  intro j; fin_cases j <;> norm_num [punctures, Fin.lt_def]

def start : pantsRegion := leg pants B 1

def stop : pantsRegion := leg pants C negOne

abbrev x₀ : ℝ := 1/64

abbrev x₁ : ℝ := 1-1/16

lemma segment_mem (x : ℝ) (h : x ∈ Icc x₀ x₁) : ofComplex (x : ℂ) ∈ pantsRegion := by
  obtain ⟨l, k⟩ := h; apply (mem_iff _).2
  have H : 0 ≤ x := le_trans (by norm_num [x₀]) l; have G : x ≤ 1 := k.trans (by norm_num [x₁])
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg H, abs_of_nonpos (sub_nonpos.mpr G)]
  exact ⟨l, G.trans (by norm_num), by unfold x₁ at k; linarith only [k]⟩

lemma start_at : (planeMap start : ℂ) = (x₀ : ℂ) := by
  rw [show (planeMap start : ℂ) = _ from isCircle_B.base_one]; rw [zero_add]

lemma stop_at : (planeMap stop : ℂ) = (x₁ : ℂ) := isCircle_C.base_neg

abbrev segmentCoord (t : I) : ℝ := lerp x₀ x₁ t

lemma segmentCoord_mem (t : I) : segmentCoord t ∈ Icc x₀ x₁ := by
  unfold segmentCoord lerp x₀ x₁; constructor <;> linarith only [t.2.1, t.2.2]

def connectingPath : Path start stop where
  toFun t := ⟨ofComplex (segmentCoord t), segment_mem _ (segmentCoord_mem t)⟩
  continuous_toFun := (isOpenEmbedding_ofComplex.continuous.comp (show Continuous (fun v : I => (segmentCoord v : ℂ)) by fun_prop)).subtype_mk _
  source' := by apply Subtype.ext; change ofComplex (segmentCoord 0)=_; unfold segmentCoord; rw [lerp_zero, ← start_at]; exact pants.ofComplex_planeCoord infinity_notMem _
  target' := by apply Subtype.ext; change ofComplex (segmentCoord 1)=_; unfold segmentCoord; rw [lerp_one, ← stop_at]; exact pants.ofComplex_planeCoord infinity_notMem _

lemma planeMap_path (t : I) : (planeMap (connectingPath t) : ℂ) = (segmentCoord t : ℂ) :=
  RiemannSphere.affineCoord_ofComplex _

lemma path_mem (b t) : planeMap (connectingPath t) ∈ punctures.slitPlane b :=
  punctures.mem_of_halfPlane _ (by rw [planeMap_path, Complex.ofReal_im, mul_zero])

end

end OAI.Geometry.ExoticSphere.PunctureHolonomy.Pants

namespace OAI.Geometry.ExoticSphere.PunctureHolonomy.Pants

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CollarWidth Lattice.Pants CableGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient SeamRelations
open RealPunctures
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open scoped PathOrder ContDiff
noncomputable section

variable {G : Type*} [Group G] (T : Transport pantsRegion G)

def extend := T.pull retraction

lemma pullback_extend : (extend T).pull planeMap = T :=
  T.pull_congr (retraction.comp planeMap) (.id _) retract_planeMap

abbrev meridian (i : Fin 3) (x : Circle) := circleHolonomy (T.pull (leg pants i)) x 1

lemma meridian_B :
    conj (transportIn (extend T) true (planeMap start) punctures.basePoint)
      (RealPunctures.meridian (extend T) 0) = Pants.meridian T B 1 := by
  have k := holonomy_at_right (extend T) isCircle_B left_gap_B right_gap_B
  change conj (transportIn (extend T) true (planeMap start) punctures.basePoint)
    (RealPunctures.meridian (extend T) (0 : Fin 2)) = circleHolonomy
    (((extend T).pull planeMap).pull (leg pants B)) 1 1 at k
  rw [pullback_extend] at k; exact k

lemma meridian_C :
    conj (transportIn (extend T) true (planeMap start) punctures.basePoint)
      (RealPunctures.meridian (extend T) 1) =
    conj (T.walk connectingPath) (Pants.meridian T C negOne) := by
  let P := extend T
  have k := holonomy_at_left P isCircle_C left_gap_C right_gap_C
  change conj (transportIn P true (planeMap stop) punctures.basePoint)
    (RealPunctures.meridian P 1) = circleHolonomy ((P.pull planeMap).pull (leg pants C)) negOne
    1 at k
  rw [show P.pull planeMap = T from pullback_extend T] at k
  have e : transportIn P true (planeMap start) (planeMap stop) = T.walk connectingPath :=
    (transportIn_eq_walk P (p := connectingPath.map planeMap.continuous) (path_mem true)).trans (congrArg (fun U => U.walk connectingPath) (pullback_extend T))
  change conj (transportIn P _ _ _) (RealPunctures.meridian P 1) = _
  have s1 : planeMap start ∈ punctures.slitPlane true := by
    have h : 0 ≤ sign true * (planeMap start:ℂ).im := by rw [start_at,Complex.ofReal_im,mul_zero]
    exact punctures.mem_of_halfPlane _ h
  have t1 : planeMap stop ∈ punctures.slitPlane true :=
    punctures.mem_of_halfPlane true (by rw [stop_at, Complex.ofReal_im, mul_zero])
  rw [← transportIn_trans P s1 t1 (punctures.gapPoint_mem_slitPlane true 0),
      GroupTheory.ParitySubgroup.conj_comp_apply, k, e]

lemma generated_by_B_C (K : Subgroup G) (B' : Pants.meridian T B 1 ∈ K)
    (C' : conj (T.walk connectingPath) (Pants.meridian T C negOne) ∈ K) :
    T.HolonomyLE start K := by
  have k (i : Fin 2) :
      conj (transportIn (extend T) true (planeMap start) punctures.basePoint)
        (RealPunctures.meridian (extend T) i) ∈ K := by
    fin_cases i; exact (meridian_B T).symm ▸ B'; exact (meridian_C T).symm ▸ C'
  exact pullback_extend T ▸ (generated_at (extend T) (punctures.mem_of_halfPlane true
        (by rw [start_at, Complex.ofReal_im, mul_zero])) K k).pull planeMap start

private lemma inv_negOne : negOne⁻¹ = negOne := by
  apply Circle.coe_injective; push_cast; rw [coe_negOne]; simp

lemma reversed_holonomy_A :
    circleHolonomy ((extend T).pull reversedA) negOne 1 = (Pants.meridian T A negOne)⁻¹ := by
  let g : C(Circle, Circle) := ⟨fun u => u⁻¹, continuous_inv⟩
  change circleHolonomy ((((extend T).pull planeMap).pull (leg pants A)).pull g) negOne 1 = _
  rw [pullback_extend]
  have e : circleHolonomy (T.pull (leg pants A)) negOne (-1) = _ :=
    (circleHolonomy_zpow _ negOne (-1)).trans (zpow_neg_one _)
  rw [show (Pants.meridian T A negOne)⁻¹ = circleHolonomy (T.pull (leg pants A)) negOne
      (-1) from e.symm]
  refine walk_eq (T.pull (leg pants A)) (p := (circleLoop 1 negOne).map g.continuous)
    (q := circleLoop (-1) negOne) fun t => ?_
  change (circleLoop 1 negOne t)⁻¹ = _; rw [circleLoop_one, circleLoop_apply, mul_inv_rev, inv_negOne, zpow_neg_one]; exact mul_comm ..

open scoped IsMulCommutative in
lemma boundary_product [IsMulCommutative G] (x y z : Circle) :
    Pants.meridian T B x*Pants.meridian T C y*Pants.meridian T A z = 1 := by
  have e (i) (u v : Circle) : Pants.meridian T i u = Pants.meridian T i v :=
    (circleHolonomy_rebase (T.pull _) _ (chosenPathClass u v)).trans
      (GroupTheory.ParitySubgroup.conj_of_commute (by apply Commute.all))
  let P := extend T
  have p : Pants.meridian T B negOne = circleHolonomy (P.pull boundaryB) negOne 1 :=
    congrArg (fun U => Pants.meridian U B negOne) (pullback_extend T).symm
  have q : Pants.meridian T C negOne = circleHolonomy (P.pull boundaryC) negOne 1 :=
    congrArg (fun U => Pants.meridian U C negOne) (pullback_extend T).symm
  have r : Pants.meridian T A negOne=(circleHolonomy (P.pull reversedA) negOne 1)⁻¹ := by rw [show circleHolonomy (P.pull _) negOne 1 = _ from reversed_holonomy_A T]; simp
  rw [e B x negOne, e C y negOne, e A z negOne, p, q, r, isCircle_B.holonomy_commutative P
      left_gap_B right_gap_B,
     isCircle_C.holonomy_commutative P left_gap_C right_gap_C, isCircle_A.holonomy_commutative P left_gap_A right_gap_A,
     intervalHolonomy_trans, mul_inv_cancel]

end

end OAI.Geometry.ExoticSphere.PunctureHolonomy.Pants

/-! ## The seams -- product with the circle -/

namespace OAI.Geometry.ExoticSphere.PunctureHolonomy.CircleProduct

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CollarWidth Lattice.Pants Lattice.AttachingRegions
  CableGluing Pants BarHolonomy.MatchRelations Bars
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient SeamRelations
open RealPunctures
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192
variable {G : Type*} [Group G] (P : Manifold.Surface.DiskFamily RiemannSphere.smoothStructure
    (Fin 3)) (w : Fin 3 → ℤ)
variable (T : AlgebraicTopology.GroupoidVanKampen.Transport (CircleProduct.Space P) G)

def meridian (i : Fin 3) (v : Circle) :=
  circleHolonomy ((T.pull (rightSlice (1 : Circle))).pull (leg P i)) v 1

lemma peripheral_second (i) (v : Circle) :
    peripheral T (CircleProduct.body P) (parametrization 3) i (1, v) secondAxis =
      CircleProduct.meridian P T i v := by
  apply TorusHolonomy.walk_eq (p := (TorusHolonomy.torusLoop (1, v) secondAxis).map
      (TorusHolonomy.boundaryInclusion (CircleProduct.body P) (parametrization 3) i).continuous)
    (q := ((circleLoop 1 v).map (leg P i).continuous).map (rightSlice (B := (P.complement : Type)) (1 : Circle)).continuous)
  intro t
  apply Prod.ext
  · change (1 : Circle)*Manifold.TorusModel.Tube.positiveCircleLoop t ^ (0 : ℤ) = _; rw [zpow_zero, mul_one]; rfl
  rfl

def fiber (i) := peripheral T (CircleProduct.body P) (shearCharts w) i 1 firstAxis

def sectionHolonomy (i) := peripheral T (CircleProduct.body P) (shearCharts w) i 1 secondAxis

private lemma shear_one (i) : (TorusMatrix.shear (w i)).act 1 = 1 := by simp [TorusMatrix.act]

lemma peripheral_shear (i : Fin 3) (v : Manifold.TorusModel.Torus) (z) :
    peripheral T (CircleProduct.body P) (shearCharts w) i v z =
    peripheral T (CircleProduct.body P) (parametrization 3) i ((TorusMatrix.shear (w i)).act v)
      (transform (TorusMatrix.shear (w i)) z) := by
  unfold peripheral; rw [← holonomy_transform, T.pull_comp]; apply holonomy_congr; rfl

lemma firstAxis_invariant (i : Fin 3) (v : Manifold.TorusModel.Torus) :
    peripheral T (CircleProduct.body P) (shearCharts w) i v firstAxis =
    peripheral T (CircleProduct.body P) (parametrization 3) i ((TorusMatrix.shear (w i)).act v)
      firstAxis := by
  rw [peripheral_shear, show transform (TorusMatrix.shear (w i)) firstAxis =
      firstAxis from by simp [transform, firstAxis, TorusMatrix.shear]]

lemma fiber_eq (i : Fin 3) :
    fiber P w T i = peripheral T (CircleProduct.body P) (parametrization 3) i 1 firstAxis := by
  rw [fiber, firstAxis_invariant, shear_one]

lemma section_eq (i : Fin 3) :
    sectionHolonomy P w T i = fiber P w T i ^ w i * CircleProduct.meridian P T i 1 := by
  rw [sectionHolonomy, peripheral_shear, shear_one, fiber_eq]; rw [show transform (TorusMatrix.shear (w i)) secondAxis = w i • firstAxis+secondAxis from by simp [transform, TorusMatrix.shear, firstAxis, secondAxis, Prod.smul_mk]]
  rw [←peripheral_second P T i (1 : Circle)]; unfold peripheral; rw [holonomy_add, holonomy_zsmul]; rfl

lemma fiber_isConj (i j : Fin 3) : IsConj (fiber P w T i) (fiber P w T j) := by
  rw [fiber_eq, fiber_eq]; dsimp only [firstAxis]; rw [fiber_peripheral, fiber_peripheral]; exact isConj_iff.2 ⟨_, TorusHolonomy.fiber_loop_conj T _ (chosenPathClass ..)⟩

open scoped IsMulCommutative in
lemma section_product (T : AlgebraicTopology.GroupoidVanKampen.Transport (CircleProduct.Space P) G)
    (v : Fin 3) (R : Pants.HolomorphicCharts P) [IsMulCommutative G] :
    sectionHolonomy P w T 0 * sectionHolonomy P w T 1 * sectionHolonomy P w T 2 =
      fiber P w T v ^ (w 0+w 1+w 2) := by

  let m := PantsEquiv.productEquiv pants P true true (Equiv.refl _) Pants.regular R
  let U := T.pull (homeoMap m.homeomorph)
  have l (i : Fin 3) : CircleProduct.meridian pants U i 1 = CircleProduct.meridian P T i 1 := by
    rw [←peripheral_second, ←peripheral_second]; rw [peripheral_pullback]
    have h (i) : transform (m.componentMap.matrix i) secondAxis = secondAxis := by
      change transform 1 secondAxis = secondAxis; simp [transform, secondAxis]
    rw [h]; congr 1; exact TorusMatrix.one_act _
  have k :
      CircleProduct.meridian pants U 0 1 * CircleProduct.meridian pants U 1 1 *
        CircleProduct.meridian pants U 2 1 = 1 :=
    boundary_product (U.pull (rightSlice (1 : Circle))) 1 1 1
  rw [l, l, l] at k
  have e (u : Fin 3) : fiber P w T u = fiber P w T v := isConj_iff_eq.1 (fiber_isConj P w T ..)
  rw [section_eq, section_eq, section_eq, e 0, e 1, e 2, zpow_add, zpow_add]
  -- Group commute by factoring.
  rw [← mul_one (fiber P w T v ^ w 0 * _ * fiber P w T v ^ w 2), ←k]; ac_rfl

variable {P T} {K : Subgroup G}

lemma normalClosure_conj {S : Set G} (t : G) (u : G) (h : u ∈ normalClosure S) :
    conj t u ∈ normalClosure S := by
  have e : normalClosure S ≤ (normalClosure S).comap (conj t).toMonoidHom := by
    apply (Subgroup.closure_le _).2; rintro a ⟨x, k, h⟩; change conj t a ∈ normalClosure S
    exact Subgroup.subset_closure ⟨x, k, h.trans (isConj_conj ..)⟩
  exact e h

-- General normal subgroup generation.
lemma generated_by_peripheral {T : AlgebraicTopology.GroupoidVanKampen.Transport
      (CircleProduct.Space pants) G} (S : Set G)
    (r : ∀ i : Fin 3, fiber pants w T i ∈ normalClosure S)
    (s : ∀ i : Fin 3, sectionHolonomy pants w T i ∈ normalClosure S) :
    ∀ x, T.HolonomyLE x (normalClosure S) := by
  let K := normalClosure S
  let U := T.pull (rightSlice (1 : Circle))
  have H (i) : Pants.meridian U i 1 ∈ K := by
    let v := fiber pants w T i ^ w i
    have e : Pants.meridian U i 1=v⁻¹*sectionHolonomy pants w T i := by rw [section_eq]; change Pants.meridian U i 1=v⁻¹*(v*Pants.meridian U i 1); rw [inv_mul_cancel_left]
    rw [e]; exact K.mul_mem (K.inv_mem (K.zpow_mem (r i) _)) (s i)
  have e : Pants.meridian U C negOne ∈ K := by
    unfold Pants.meridian; rw [circleHolonomy_rebase _ _ (chosenPathClass negOne 1)]
    exact normalClosure_conj _ _ (H C)
  have ℓ := generated_by_B_C U K (H B) (normalClosure_conj (U.walk connectingPath) _ e)
  have k : circleHolonomy (T.pull (leftSlice start)) 1 1 ∈ K := by
    have k := r B; rw [fiber_eq, show firstAxis = (1, 0) from rfl, fiber_peripheral] at k; exact k
  have v : T.HolonomyLE (1, start) K :=
    holonomy_le_of_factors T K (generated_by_circleHolonomy _ _ _ k) ℓ
  intro x; rintro _ ⟨p, rfl⟩
  let y : Circle × pantsRegion := (1, start)
  let R := chosenPathClass y x
  rw [show T.rep x p = conj (T.eval R)⁻¹
      (T.rep y (baseChange R
          p)) from by rw [T.rep_baseChange, GroupTheory.ParitySubgroup.conj_inv_self_cancel]]
  exact normalClosure_conj _ _ (v ⟨_, rfl⟩)

end

end OAI.Geometry.ExoticSphere.PunctureHolonomy.CircleProduct
