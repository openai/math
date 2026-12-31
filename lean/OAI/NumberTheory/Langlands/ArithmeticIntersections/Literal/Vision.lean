module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Approx
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Seeing a coarse sheet from fine approximating sheets

The observation of a coarse sheet can be reproduced on finer sheets
by analytic panel points to any accuracy, centered at any nearby target.
The approximants' entries preserve all sufficiently large finite fields.

Also allows translating the tilt base slightly before observing; this
enables arranging any particular desired classical point to be good.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

lemma near_start (x : Pt P) {a : K} (ha : dist a x.u ≤ 3/4) :
    HenselData (baseEval P.F x.z) a (9/10) (5/6) := by
  have norm := Ultra.via (ha.trans (by norm_num)) x.norm_u
  have hb := P.bound.base x.norm_z
  refine ⟨hb,norm,by norm_num,by norm_num,x.deriv.trans_eq (Ultra.norm_eq ?_).symm,?_⟩
  · exact (hb.deriv.dist_eval norm x.norm_u).trans_lt ((by linarith : 1 * dist a x.u < 9/10).trans_le x.deriv)
  · have := hb.dist_eval norm x.norm_u
    rw [x.eqn,dist_zero_right] at this
    linarith

lemma near_hensel (x : Pt P) {a : K} (ha : dist a x.u ≤ 3/4) :
    x.u = hensel (baseEval P.F x.z) a :=
  (near_start x ha).unique
    ((dist_comm ..).trans_le (ha.trans (by norm_num))) x.eqn

lemma over_near {E : Subfield K} (hE : BaseField P E) {x : Pt P} (hz : x.z ∈ E)
    {a : K} (ha : a ∈ E) (hd : dist a x.u ≤ 3/4) : Over E x := by
  refine ⟨hz,?_⟩
  rw [near_hensel x hd]
  exact (near_start x hd).mem hE.closed (coeff_baseEval_mem hE.eqn hz) ha

lemma reg_near {Ω : Type*} {A : Arena K Ω} {x : Ω → Pt P}
    (hz : A.Reg (fun s => (x s).z)) {f} (hf : A.Reg f)
    (hd : ∀ s, dist (f s) (x s).u ≤ 3/4) : Reg A x := by
  refine ⟨hz,?_⟩
  convert A.reg_hensel_baseEval hz hf (fun s => near_start (x s) (hd s)) using 1
  exact funext fun s => near_hensel (x s) (hd s)

end Panel

open Panel BLine
variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {A : S.Star}

structure Vision (A : S.Star) where
  P : Panel p
  N : ℕ
  a : K
  norm_a : ‖a‖ ≤ 1
  obs : SheetDom A → P.Pt
  z_eq (x) : (obs x).z = (A.z x + a).val N
  u_le (x) : dist (obs x).u ((A.u x).val N) ≤ 3/4

def Sheet.vision (L : Sheet A) : Vision A where
  P := ⟨L.F,L.monic,L.coeff_le,L.alg⟩
  N := L.N
  a := 0
  norm_a := by simp
  obs x := ⟨L.z x,L.u x,L.norm_z x,L.norm_u x,L.equation x,L.derivative x⟩
  z_eq x := by simp [L.z_eq x]
  u_le := L.u_le

namespace Vision

variable (V : Vision A)

def probe (x : K) := A.z x + V.a

lemma reg_probe : S.RegOn A.dom.set V.probe := A.reg_z.add (regOn_const V.a)

lemma exists_good (x : SheetDom A) :
    ∀ᶠ N in atTop, ∃ V : Vision A, V.N = N ∧ Good (V.obs x) := by
  filter_upwards [sheet_existence A] with N h
  obtain ⟨L,rfl⟩ := h
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (Tilt.uniformContinuousOn_val (p := p) (A := Cp p) 1 L.N) (1/2) (by norm_num)
  obtain ⟨c,hc,hal⟩ := val_alg_close _ (star_z x) L.N (lt_min hδ zero_lt_one)
  let a := c - A.z x
  rw [dist_comm,dist_eq_norm,lt_min_iff] at hc
  let z (y : SheetDom A) := (A.z y + a).val L.N
  have dz y : dist (z y) (L.vision.obs y).z ≤ 1/2 := by
    change dist (z y) (L.z y) ≤ _
    rw [L.z_eq]
    exact (hd _ (Ultra.add (star_z y) hc.2.le) _ (star_z y)
      (by rw [dist_eq_norm,add_sub_cancel_left]; exact hc.1)).le
  let O y := move (L.vision.obs y) (z y) ((dz y).trans (by norm_num))
  have du y : dist (O y).u ((A.u y).val L.N) ≤ 3/4 := by
    refine Ultra.trans (y := (L.vision.obs y).u) ?_ (L.u_le y)
    have h : dist (O y) (L.vision.obs y) ≤ 1/2 := (dist_move ..).trans_le (dz y)
    linarith [dist_u (O y) (L.vision.obs y)]
  refine ⟨⟨L.vision.P,L.N,a,hc.2.le,O,fun _ => rfl,du⟩,rfl,good_z ?_⟩
  change z x ∈ _
  simpa [z,a,add_sub_cancel]

end Vision

/-! ## Separation -/

private lemma inverse_at (x : SheetDom A) {U} (hU : U ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : SheetDom A,
      dist (A.z y) (A.z x) < ε → dist (A.u y) (A.u x) < ε → y ∈ U := by
  obtain ⟨c,hc,hder⟩ := A.deriv_bound
  let T := U ∩ {y : SheetDom A | dist (A.u y) (A.u x) < c}
  have hm : T ∈ 𝓝 x :=
    inter_mem hU ((star_cont A.reg_u).continuousAt (Metric.ball_mem_nhds _ hc))
  have hm' : Subtype.val '' T ∈ 𝓝 x.val := by
    have : pt ⁻¹' A.dom.set ∈ 𝓝 x.val := continuous_pt.continuousAt
      (mem_interior_iff_mem_nhds.mp (A.dom.pt_mem_interior x.2))
    rw [← nhdsWithin_eq_nhds.mpr this]
    erw [← map_nhds_subtype_val (x := x)]
    exact image_mem_map hm
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (A.open_z _ x.2 (image_mem_map hm'))
  refine ⟨_,lt_min hε hc,fun y hz hu => ?_⟩
  obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := h (lt_min_iff.mp hz).1
  have : A.u w.val = A.u y := by
    by_contra hn
    have hwy : c ≤ dist (A.u w.val) (A.u y) :=
      (hder _ y.2).trans ((PolyBound₂.base A.coeff_le (star_z y)).sep (A.monic.map _)
        (he ▸ A.equation _ w.2) (A.equation _ y.2) hn)
    exact lt_irrefl _ ((hwy.trans (dist_triangle_max _ (A.u x) _)).trans_lt
      (max_lt hw.2 ((dist_comm ..).trans_lt (lt_min_iff.mp hu).2)))
  exact (Subtype.ext (A.inj w.2 y.2 he this) : w = y) ▸ hw.1

lemma Vision.separate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ V : Vision A, V.N = N → ∀ x y : SheetDom A,
      dist (V.obs x) (V.obs y) ≤ 1/2 →
        dist (A.z x) (A.z y) < ε ∧ dist (A.u x) (A.u y) < ε := by
  have ht : ∀ᶠ N in atTop, 3/4 < sheetScale p N ε :=
    (tendsto_sheetScale hε).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [ht] with N h V he x y hd
  subst N
  refine ⟨(scale_lt dist_nonneg hε.le).mp (lt_of_le_of_lt ?_ h),
    (scale_lt dist_nonneg hε.le).mp (lt_of_le_of_lt ?_ h)⟩
  · rw [← dist_add_right _ _ V.a,← max_eq_right_iff, ← dist_capped (a := (V.obs x).z)
      (b := (V.obs y).z) (Ultra.add (star_z x) V.norm_a) (Ultra.add (star_z y) V.norm_a)]
    · exact max_eq_right (((dist_z ..).trans hd).trans (by norm_num))
    all_goals rw [V.z_eq,dist_self]; norm_num
  · rw [← max_eq_right_iff, ← dist_capped (star_u x) (star_u y) (V.u_le x) (V.u_le y)]
    exact max_eq_right (by linarith [dist_u (V.obs x) (V.obs y)])

lemma Vision.compact {T : Set (SheetDom A)} (hT : IsCompact T)
    {R : SheetDom A → SheetDom A → Prop}
    (h : ∀ x ∈ T, ∃ U ∈ 𝓝 x, ∀ t ∈ U, ∀ y ∈ U, R t y) :
    ∀ᶠ N in atTop, ∀ V : Vision A, V.N = N → ∀ t ∈ T, ∀ y,
      dist (V.obs y) (V.obs t) ≤ 1/2 → R t y := by
  have hm : ∀ᶠ nt : ℕ × SheetDom A in atTop ×ˢ 𝓝ˢ T,
      ∀ V : Vision A, V.N = nt.1 → ∀ y, dist (V.obs y) (V.obs nt.2) ≤ 1/2 → R nt.2 y := by
    refine hT.mem_prod_nhdsSet_of_forall (fun x hx => eventually_prod_iff.mpr ?_)
    obtain ⟨U,hU,hR⟩ := h x hx
    obtain ⟨ε,hε,hi⟩ := inverse_at x hU
    refine ⟨_,Vision.separate (A := A) hε,_,
      ((Metric.tendsto_nhds.mp ((star_cont A.reg_z).tendsto x)) ε hε).and
        ((Metric.tendsto_nhds.mp ((star_cont A.reg_u).tendsto x)) ε hε),
      fun {_} hN {t} ht V he y hy => ?_⟩
    obtain ⟨hz,hu⟩ := hN V he y t hy
    exact hR t (hi t ht.1 ht.2) y (hi y
      ((dist_triangle_max ..).trans_lt (max_lt hz ht.1))
      ((dist_triangle_max ..).trans_lt (max_lt hu ht.2)))
  filter_upwards [hm.curry] with N hN V he t ht
  exact (subset_of_mem_nhdsSet hN ht) V he

/-- Points over a compact subset of the interior stay separated, for
sufficiently fine observations, from points near the contour of the star. -/
lemma Vision.collar {T : Set (BLine K)} (hT : IsCompact T) (hint : T ⊆ interior A.dom.set) :
    ∃ W ∈ 𝓝ˢ (A.dom.bd : Set _), ∀ᶠ N in atTop, ∀ V : Vision A, V.N = N →
      ∀ x y : SheetDom A, pt x.val ∈ T → pt y.val ∈ W →
        1/2 < dist (V.obs x) (V.obs y) := by
  let D := (A.dom.bd : Set (BLine K))
  have hD : IsCompact D := A.dom.bd.finite_toSet.isCompact
  have hm : ∀ᶠ q in (𝓝ˢ T ×ˢ 𝓝ˢ D) ×ˢ atTop, ∀ V : Vision A, V.N = q.2 →
      ∀ x y : SheetDom A, q.1 = (pt x.val, pt y.val) → 1/2 < dist (V.obs x) (V.obs y) := by
    rw [← hT.nhdsSet_prod_eq hD]
    apply (hT.prod hD).mem_nhdsSet_prod_of_forall
    rintro ⟨v,w⟩ ⟨hv,hw⟩
    obtain ⟨hv',hv''⟩ := (A.dom.interior_set ▸ hint hv : v ∈ A.dom.set \ D)
    have hw' := A.dom.bd_subset hw
    obtain ⟨a,ha⟩ : ∃ a, A.proj v a ≠ A.proj w a := by
      by_contra! h
      have hbd := (A.proj_bd hw').mpr hw
      exact hv'' ((A.proj_bd hv').mp ((BLine.ext h).symm ▸ hbd))
    obtain ⟨ε,hε,he⟩ := exists_between (abs_pos.mpr (sub_ne_zero.mpr ha))
    have hg := (continuous_eval a).comp_continuousOn A.continuous_proj
    have sep : ∀ᶠ r in 𝓝[A.dom.set ×ˢ A.dom.set] (v,w), ε < |A.proj r.1 a - A.proj r.2 a| := by
      rw [nhdsWithin_prod_eq]
      exact (((hg v hv').tendsto.comp tendsto_fst).sub
        ((hg w hw').tendsto.comp tendsto_snd)).abs.eventually (lt_mem_nhds he)
    refine eventually_prod_iff.mpr ⟨_,eventually_nhdsWithin_iff.mp sep,
      _,Vision.separate (A := A) hε,?_⟩
    rintro r hr N hN V hV x y rfl
    specialize hr ⟨x.2,y.2⟩
    dsimp only at hr
    rw [A.proj_pt _ x.2,A.proj_pt _ y.2,pt_apply,pt_apply] at hr
    exact lt_of_not_ge fun hn => lt_irrefl _ ((hr.trans_le (abs_dist_sub_le ..)).trans (hN V hV x y hn).1)
  obtain ⟨_,h₀,_,hN,h⟩ := eventually_prod_iff.mp hm
  obtain ⟨_,hx,_,hy,g⟩ := eventually_prod_iff.mp h₀
  refine ⟨_,hy,?_⟩
  filter_upwards [hN] with N hn V hV x y hxt hyw
  exact h (g (subset_of_mem_nhdsSet hx hxt) hyw) hn V hV x y rfl

namespace Vision

variable (V : Vision A)

lemma inhabited_dom (A : S.Star) : Nonempty (SheetDom A) := by
  have hb := A.dom.isConnected.nonempty.mono A.dom.subset_closure_interior
  obtain ⟨x,hx⟩ := denseRange_pt.exists_mem_open isOpen_interior (closure_nonempty_iff.mp hb)
  exact ⟨⟨x,interior_subset hx⟩⟩

/-- Totalized observation. -/
def focus (x : K) : Pt V.P := by
  classical
  exact V.obs (if h : pt x ∈ A.dom.set then ⟨x,h⟩ else Classical.choice (inhabited_dom A))

lemma focus_eq {x} (hx : pt x ∈ A.dom.set) : V.focus x = V.obs ⟨x,hx⟩ := by
  simp [focus,hx]

end Vision

/-- A coarse-lift observation via any chart on any region.
Only the scalar germs of the two coordinates are needed for recognition;
the displayed sharp comparisons and open projection use classical points. -/
structure Scan (S : Study K) where
  dom : Set (BLine K)
  region : dom ⊆ S.region
  isOpen_pt {x} : pt x ∈ dom → pt ⁻¹' dom ∈ 𝓝 x
  z : K → K
  u : K → K
  reg_z : S.RegOn dom z
  reg_u : S.RegOn dom u
  open_z {x} : pt x ∈ dom → 𝓝 (z x) ≤ Filter.map z (𝓝 x)
  N : ℕ
  P : Panel p
  focus : K → Pt P
  z_eq {x} : pt x ∈ dom → (focus x).z = (z x).val N
  u_le {x} : pt x ∈ dom → dist (focus x).u ((u x).val N) ≤ 3/4

lemma star_nhds {x} (hx : pt x ∈ A.dom.set) : pt ⁻¹' A.dom.set ∈ 𝓝 x :=
  continuous_pt.continuousAt (mem_interior_iff_mem_nhds.mp (A.dom.pt_mem_interior hx))

def Vision.scan (V : Vision A) : Scan S where
  dom := A.dom.set
  region := A.region
  isOpen_pt h := star_nhds h
  z := V.probe
  u := A.u
  reg_z := V.reg_probe
  reg_u := A.reg_u
  open_z {x} h := by
    change 𝓝 (A.z x + V.a) ≤ Filter.map ((· + V.a) ∘ A.z) (𝓝 x)
    rw [← Filter.map_map,← map_add_right_nhds]
    exact map_mono (A.open_z x h)
  N := V.N
  P := V.P
  focus := V.focus
  z_eq hx := by rw [V.focus_eq hx]; exact V.z_eq _
  u_le hx := by rw [V.focus_eq hx]; exact V.u_le _

namespace Scan

variable (V : Scan (p := p) S)

private lemma contin {x} (hx : pt x ∈ V.dom) {f} (h : S.RegOn V.dom f) :
    ContinuousAt (fun y => (f y).val V.N) x := by
  obtain ⟨c,hc⟩ := S.germ_tendsto_norm (V.region hx) (h.sub (regOn_const (f x)) _ hx)
  rw [cn_pt] at hc
  change Tendsto (fun y => ‖f y - f x‖) _ _ at hc
  have eq := tendsto_nhds_unique (hc.mono_left (pure_le_nhds _)) (tendsto_pure_nhds _ _)
  rw [eq, sub_self, norm_zero] at hc
  exact ((Tilt.continuous_val _).tendsto _).comp (tendsto_iff_norm_sub_tendsto_zero.mpr hc)

lemma continuousAt_focus {x} (hx : pt x ∈ V.dom) : ContinuousAt V.focus x := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < (3:ℝ)/4 := by norm_num
  filter_upwards [V.isOpen_pt hx,Metric.tendsto_nhds.mp (V.contin hx V.reg_z) _ (lt_min hε hp),
    Metric.tendsto_nhds.mp (V.contin hx V.reg_u) _ hp] with y hy hz hu
  rw [← V.z_eq hy, ← V.z_eq hx] at hz
  rw [dist_small]
  · exact hz.trans_le (min_le_left ..)
  · exact max_le (hz.le.trans (min_le_right ..))
      ((mul_le_of_le_one_left dist_nonneg (by norm_num)).trans
        (Ultra.trans (Ultra.trans (V.u_le hy) hu.le) ((dist_comm ..).trans_le (V.u_le hx))))

def spots : Set K := {x | pt x ∈ V.dom ∧ Good (V.focus x)}

lemma closure_spots {x} (hx : pt x ∈ V.dom) : x ∈ closure V.spots := by
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
    (V.open_z hx (image_mem_map (inter_mem hU (V.isOpen_pt hx))))
  have hz := (V.focus x).norm_z
  rw [V.z_eq hx,val_one] at hz
  obtain ⟨a,ha,hal⟩ := val_alg_close _ hz V.N hδ
  obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := h ((dist_comm ..).trans_lt ha)
  exact ⟨y,hy,hy',good_z (by rw [V.z_eq hy']; exact hal)⟩

/-- Reproduce the panel analytically across a second sheet. -/
lemma reproduce {B : S.Star} (hB : B.dom.set ⊆ V.dom)
    (hz : B.Approx V.z) (hu : B.Approx V.u)
    (x : SheetDom B) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2)
    (y : Pt V.P) (hy : dist y (V.focus x) ≤ δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ L : Sheet B, L.N = N →
      ∃ t, Reg L.arena t ∧
        (∀ᶠ E in stages p, ∀ w, L.Coord E w → Over E (t w)) ∧
        (∀ w, dist (t w) (V.focus w) ≤ δ) ∧ dist (t x) y ≤ η := by
  filter_upwards [sheet_approx hz V.N hδ, sheet_approx hu V.N hδ]
    with N hn₁ hn₂ L hL
  obtain ⟨z,rz,ez,dz⟩ := hn₁ L hL
  obtain ⟨u,ru,eu,du⟩ := hn₂ L hL
  let pt (w : SheetDom B) := V.focus w
  have close w : dist (z w) (pt w).z ≤ δ := by
    unfold pt
    rw [V.z_eq (hB w.2)]
    exact dz w
  obtain ⟨c,hc,dc⟩ := exists_alg (y.z-z x) (lt_min hδ hη)
  rw [dist_comm,lt_min_iff] at dc
  have nc : ‖c‖ ≤ δ := Ultra.via dc.1.le (by
    rw [← dist_eq_norm]
    exact Ultra.trans ((dist_z ..).trans hy) ((dist_comm ..).trans_le (close x)))
  have move_close w : dist (z w + c) (pt w).z ≤ δ :=
    Ultra.trans (by rw [dist_eq_norm,add_sub_cancel_left]; exact nc) (close w)
  have hd' := hd.trans (by norm_num : (1:ℝ)/2 ≤ 3/4)
  let t w := move (pt w) (z w+c) ((move_close w).trans hd')
  have dt w : dist (t w) (pt w) ≤ δ := (dist_move ..).trans_le (move_close w)
  have dne w : dist (u w) (t w).u ≤ 3/4 := by
    refine Ultra.trans (y := (pt w).u) ?_ ?_
    · apply Ultra.trans _ ((dist_comm ..).trans_le (V.u_le (hB w.2)))
      exact (du w).trans hd'
    · rw [dist_comm]
      linarith [dist_u (t w) (pt w),dt w]
  refine ⟨t,reg_near (L.arena.add rz (L.arena.const c)) ru dne,?_,dt,?_⟩
  · filter_upwards [ez,eu, stages_mem hc,baseField V.P] with E h₁ h₂ h₃ hE w hw
    exact over_near hE (E.add_mem (h₁ hw) h₃) (h₂ hw) (dne w)
  · rw [dist_small ((dist_triangle_max _ (pt x) _).trans ((max_le (dt x)
      ((dist_comm ..).trans_le hy)).trans hd'))]
    change dist (z x+c) y.z ≤ η
    rw [add_comm, ← sub_add_cancel y.z (z x),dist_add_right]
    exact dc.2.le

lemma mem_spots {x} (hx : pt x ∈ V.dom) :
    x ∈ V.spots ↔ (V.z x).sharp ∈ algField p := by
  have he : (V.z x).val V.N ^ (p^V.N) = (V.z x).sharp := by
    change _ = (V.z x).val 0
    simpa only [zero_add] using (V.z x).val_pow_p_pow V.N 0
  rw [← he,← V.z_eq hx]
  let a := (V.focus x).z
  constructor
  · exact fun h => pow_mem h.2.1 _
  intro h
  have hp := (Fact.out : p.Prime).pos
  refine ⟨hx,good_z (alg_of_root (P := X^(p^V.N) - C (a^(p^V.N))) ?_
    ((monic_X_pow_sub_C _ (by positivity)).ne_zero) ?_)⟩
  · intro i
    rw [coeff_sub, coeff_X_pow, coeff_C]
    apply sub_mem
    · split <;> simp
    · split
      · exact h
      · simp
  · simp [a]

end Scan

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
