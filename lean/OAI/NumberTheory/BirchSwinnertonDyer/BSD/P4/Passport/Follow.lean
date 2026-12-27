module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Shot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Director
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.KioskDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DoubleGeo


@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD.Common unitInterval
open scoped BSD.Common.Analytic

namespace BSD.P4.Passport

open Interp Slicing P2 Folio.Reel

local notation "Ω" => AlgebraicClosure ℚ
local notation "Ga" => GS.space (GS.Ga Ω)

variable {W : Site} {P : Pen W}

attribute [local instance] Site.j_open PenOK.curve PenOK.j smooth_B smooth_U smooth_C smooth_O
attribute [local instance] Sch.smooth_ga

private lemma signs {τ : Ω →+* ℂ} (p q : P.O.pt τ) (e : p.point = q.point) :
    p = q ∨ p = ((P.L.pull W.j).doubleFlip (P.RS.pull W.j)).app _ q := by
  obtain ⟨x,r⟩ := p
  obtain ⟨y,s⟩ := q
  cases e
  rcases r.eq_or_eq_neg s with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

private lemma lands (τ : Ω →+* ℂ) (p : P.O.pt τ) (x : W.U.pts Ω)
    (h : p.point = W.U.map τ rfl x) :
    ∃ o : P.O.pts Ω, o.point = x ∧ p = P.O.map τ rfl o := by
  let o : P.O.pts Ω := P.mkO x Classical.ofNonempty
  rcases signs p (P.O.map τ rfl o) h with e | e
  · exact ⟨o,rfl,e⟩
  rw [Sch.NatHom.naturality] at e
  exact ⟨_,rfl,e⟩


namespace Follow

abbrev place (γ : ArchSector) := γ.toPlace.val

@[instance_reducible]
def scope (γ : ArchSector) : World (place γ) :=
  ⟨ℂ,.complex,γ.emb.toRingHom, fun z => (γ.toPlace_abs z).symm⟩

lemma continuous_curve {γ : ArchSector} {X : Sch Ω} {r : ℝ}
    (x : X.pt ((scope γ).disk r)) (δ : I → ℂ) (cδ : Continuous δ) (h : ∀ t, ‖δ t‖ < r) :
    Continuous (fun t => (scope γ).eval X (δ t) (h t) x) := by
  simp_rw [World.eval_eq_family]
  exact (DiskSeries.continuousOn_family x).comp_continuous cδ fun t =>
    mem_ball_zero_iff.mpr (h t)


variable {γ : ArchSector}

lemma track (U : Sheet W.U) (q : W.U ⟶ Ga) (eq : U.φ ≫ q = U.z)
    (p p' : U.V.pts Ω) {r s : ℝ} (f : I → U.V.pt γ.emb.toRingHom)
    (hf : U.Crosses γ p p' s f) (hs : s < r) (x : W.U.pt ((scope γ).disk r))
    (hx : ∀ h, (scope γ).eval W.U 0 h x = W.U.map (scope γ).σ rfl (U.φ.onPts Ω p))
    (lin : (scope γ).Realizes Ga
      (PowerSeries.C (R := Ω) (U.z.onPts Ω p) + PowerSeries.X) (q.app _ x)) :
    ∃ δ : I → ℂ, Continuous δ ∧ δ 0 = 0 ∧ ∃ hd : ∀ t, ‖δ t‖ ≤ s,
      ∀ t, (scope γ).eval W.U (δ t) ((hd t).trans_lt hs) x = U.φ.app _ (f t) := by
  let z (t) : ℂ := U.z.app _ (f t)
  let δ t := z t - z 0
  have cz : Continuous z := by
    have h := (U.z.continuous_app _).comp hf.1
    change @Continuous _ _ _ ((GS.Ga Ω).pointTopology γ.emb.toRingHom) z at h
    rw [GS.Ga.pointTopology_eq] at h
    exact h
  have cδ : Continuous δ := cz.sub continuous_const
  have δ₀ : δ 0 = 0 := sub_self _
  have hd (t) : ‖δ t‖ ≤ s := by unfold δ; rw [← dist_eq_norm]; exact hf.2.2.2 t 0
  refine ⟨δ,cδ,δ₀,hd,?_⟩
  have := W.B.proper_curve
  have : IsSeparated W.U.scheme.hom := by rw [← Over.w W.j.scheme]; infer_instance
  have := W.U.t2Space_pt γ.emb.toRingHom
  refine U.path_eq q eq _ f hf.1 _ (continuous_curve x δ cδ fun t => (hd t).trans_lt hs) ?_ ?_
  · rw [hf.2.1, U.φ.naturality]
    rw [World.eval_eq_family, δ₀, ← World.eval_eq_family]
    · exact hx _
    · rw [← δ₀]; exact (hd _).trans_lt hs
  · intro t
    change q.app (scope γ).σ _ = _
    rw [← World.eval_app, Scene.eval_linear _ lin]
    have z₀ : z 0 = (scope γ).σ (U.z.onPts Ω p) := by
      unfold z
      rw [hf.2.1, U.z.naturality]; rfl
    rw [← z₀]
    exact add_sub_cancel (z 0) (z t)


variable {J : Type} {S : Scene J} {B : Stock W} {F F' : Folio S B}
variable {i i' : J} {x z : W.U.pts Ω} {Y : System W} {T : DoubleTower B.pen Y} {R : F.Reel}
variable {U : Sheet W.U} {p p' : U.V.pts Ω} {a : Bool}

def Aims (R : F.Reel) (q : W.U ⟶ Ga) (i : J) :=
  ∀ c j b, (R.nib c j b).Aimed (B.pen.forget ≫ q) i

abbrev color (a : Bool) : Color := some (.first a)

lemma linear [PenOK B.pen] {q : W.U ⟶ Ga}
    (hq : q.ramification x = 1)
    (aim : Aims R q i)
    (h₀ : F.Fits none x z)
    (hp : F.Fits (some i) (U.φ.onPts Ω p) z)
    (j : F.Row (color a)) (hj : F.ok a j) (b : Bool) :
    ((B.pen.forget ≫ q).onPts (PowerSeries Ω) (R.arc (some i) (color a) j b) : PowerSeries Ω) =
      PowerSeries.C (R := Ω) ((U.φ ≫ q).onPts Ω p) + PowerSeries.X := by
  have ram : (B.pen.forget ≫ q).ramification (R.nib (color a) j b).center = 1 := by
    rw [Sch.NatHom.ramification_comp_smooth, R.center]
    change B.pen.forget.ramification
      ((F.div none (color a)).point (R.idx none (color a) j b)) *
      q.ramification (((F.table (.first a)).d none).pt j) = 1
    rw [h₀.first _ _ hj, hq, mul_one]
    exact ramification_one _ _ (F.clean _ _ _)
  refine (aim _ _ _ ram).trans ?_
  rw [R.pt]
  exact congrArg (fun t => PowerSeries.C (R := Ω) (q.onPts Ω t) + PowerSeries.X) (hp.first _ _ hj)


abbrev Index (F : Folio S B) (T : DoubleTower B.pen Y) (i a n) :=
  (F.tab T (some i) (color a)).Index n

variable {n : ℕ+}

lemma mass (k : Index F T i a n) (hk : F.ok a k.base.base) :
    k.mult = F.mass :=
  (F.mult _ _ _ _).trans (F.first_mult _ _ hk)

/-- Short crossing produces a close higher-multiplicity partner, and a path
of labels. Path tracked by evaluating the shot disk along the parameter
displacement. -/
lemma crosses
    {q : W.U ⟶ Ga} (eq : U.φ ≫ q = U.z)
    (hq : q.ramification x = 1)
    (aim : Aims R q i)
    (h₀ : F.Fits none x z)
    (hp : F.Fits (some i) (U.φ.onPts Ω p) z)
    (hp' : F'.Fits (some i') (U.φ.onPts Ω p') z)
    (hm : F.mass < F'.mass)
    {β H : ℝ} (hH : β < H)
    {f : I → U.V.pt γ.emb.toRingHom}
    (hf : U.Crosses γ p p' (Real.exp (-H)) f)
    {b} (a' : Bool) (k : Index F T i a n) (hk : F.ok a k.base.base)
    {L : Ride T (scope γ) n β} (shot : R.Shot k b L) :
    ∃ l : Index F' T i' a' n, F'.ok a' l.base.base ∧
      k.mult < l.mult ∧
      DivTable.Close (F.tab T (some i) none) γ.emb.toRingHom k l.pt β H ∧
      ∃ g : I → (Y.Y n).pt γ.emb.toRingHom, Continuous g ∧
        g 0 = (Y.Y n).map γ.emb.toRingHom rfl ((along T).label k) ∧
        g 1 = (Y.Y n).map γ.emb.toRingHom rfl ((along T).label l) ∧
        ∀ t, (Y.map n).app _ (g t) = U.φ.app _ (f t) := by
  have := pen_ok T
  have lin := linear hq aim h₀ hp _ hk b
  have h := shot.realizes.map (B.pen.forget ≫ q)
  rw [lin, eq] at h
  have hx (h0) : (scope γ).eval W.U 0 h0 L.disk.point =
      W.U.map (scope γ).σ rfl (U.φ.onPts Ω p) := by
    have h := (shot.realizes.map B.pen.forget).center h0
    rw [Sch.NatHom.center_app, Folio.Reel.arc_center] at h
    exact h.trans (congrArg _ (hp.first _ _ hk))

  have hsmall := Real.exp_lt_exp.mpr (neg_lt_neg hH)
  obtain ⟨δ,cδ,δ₀,hd,e⟩ := track U q eq p p' f hf hsmall _ hx h
  have ht (t) := (hd t).trans_lt hsmall
  have h1 : (L.point (δ 1) (ht 1)).point = W.U.map (scope γ).σ rfl (U.φ.onPts Ω p') := by
    refine (e 1).trans ?_
    rw [hf.2.2.1, U.φ.naturality]; rfl

  obtain ⟨o,ho,eo⟩ := lands _ _ _ h1
  obtain ⟨j,hj⟩ := F'.active a'
  obtain ⟨u,eu,hu⟩ := F'.fill (c := color a') (i := some i') j
    ((hp'.first _ _ hj).trans ho.symm)
  obtain ⟨l,el,ev,et⟩ := endpoint L (δ 1) (ht 1) u
    (eo.trans (congrArg _ hu.symm))
  have hl : F'.ok a' l.base.base := by rw [el,eu]; exact hj
  refine ⟨l,hl,?_,⟨_,shot.good _,δ 1,ht 1,hd 1,ev⟩,
    fun t => L.target (δ t) (ht t), continuous_curve _ δ cδ ht, ?_, et,
    fun t => (L.over_target (δ t) (ht t)).trans (e t)⟩
  · rw [mass _ hk, mass _ hl]; exact hm
  · change (scope γ).eval _ (δ 0) _ _ = _
    rw [World.eval_eq_family, δ₀,
      ← World.eval_eq_family _ _ _ (zero_lt_radius ..)]
    exact shot.target

lemma budget (b : Pole) (d : ℕ) (M : ℕ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ (γ : ArchSector) (n : ℕ+) (w : ℚ) (_ : 0 < w)
      (h : ℝ) (_ : 0 ≤ h),
      cost b d (place γ) n < r * (1 + h/w) ∧
      Interp.constant M * (cost b d (place γ) n + h/w) < r * (1 + h/w) := by
  obtain ⟨C,h⟩ := (b.finite_range.insert 1).bddAbove
  have hC : 1 ≤ C := h (.inl rfl)
  have hM := one_le_constant M
  have hc := one_le_mul_of_one_le_of_one_le hM hC
  let r := Interp.constant M * C + 1
  refine ⟨r, by unfold r; linarith, fun γ n w hw x hx => ?_⟩
  have hn : 1 ≤ ‖((n : ℕ) : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast n.pos
  rw [cost, level_eq _ _ _ (scope γ) hn]
  have hb : b (.inl (place γ)) ≤ C := h (.inr (Set.mem_range_self _))
  have hs : 0 ≤ x/w := by positivity
  constructor
  · refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (a := r) ?_ (by linarith))
    · exact hb.trans_lt ((le_mul_of_one_le_left (by linarith) hM).trans_lt
        (lt_add_of_pos_right _ zero_lt_one))
    · unfold r; linarith
  · rw [mul_add, mul_add, mul_one]
    apply add_lt_add_of_lt_of_le
    · exact (mul_le_mul_of_nonneg_left hb (by linarith)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    · exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by linarith) hC).trans
        (le_add_of_nonneg_right zero_le_one)) hs


/-- Local displays at one site point, one side. -/
structure Opened (C : Cage W.U) (q : W.U ⟶ Ga) (R : F.Reel)
    (i : J) (x y : W.U.pts Ω) (b : Pole) : Prop where
  stage : R.Stage i b
  aim : Aims R q i
  fit : F.Fits (some i) y x
  cage (c j) : (F.div (some i) c).pt j ∈ C.range b

theorem assemble (T : DoubleTower B.pen Y) {d : ℕ} (split : Splits Y d)
    (C : Cage W.U)
    {q : W.U ⟶ Ga} (eq : U.φ ≫ q = U.z)
    (hq : q.ramification x = 1)
    (D : Bool → Folio S B) (R : ∀ a, (D a).Reel)
    (fit : ∀ a, (D a).Fits none x x)
    (hm : (D false).mass < (D true).mass)
    {s : Set (U.V.pts Ω)} (idx : s → J)
    (b : Pole) (hb : 0 ≤ b) (pin : b.IsPin)
    (ready : ∀ p a, Opened C q (R a) (idx p) x (U.φ.onPts Ω p.val) b) :
    Nonempty (Kiosk Y U s) := by
  obtain ⟨r,hr,small⟩ := budget b d B.cap
  let stand := B.stand T d hb pin
  let wing (a) (p : s) : Interp.Fork stand :=
    (((ready p a).stage.ready (T := T) split).blades (ready p a).fit).toFork

  refine ⟨{
    s := stand
    along := along T
    finite := (inferInstance : IsFinite B.pen.forget.scheme.left)
    wing := wing
    «over» a p i k := (ready p a).fit.first _ _
    range := C.range b ∪ Set.range B.refDiv.pt
    safe := (C.safe b).union (Safe.of_finite (Set.finite_range _))
    source k := .inr ⟨_,rfl⟩
    bound a p i k := .inl ((ready p a).cage (color i) k.base)
    r := r
    one_le := hr
    collision := ?_ }⟩

  intro p p' γ w hw h hh f hf n a a' k hk
  obtain ⟨h1,h2⟩ := small γ n w hw h hh
  change Index (D false) T (idx p) a n at k
  obtain ⟨_,_,shot⟩ := (ready p false).stage.shoot split (scope γ) k
  obtain ⟨l,hl,hlt,hc,path⟩ := crosses eq hq (ready p false).aim (fit false)
    (ready p false).fit (ready p' true).fit hm h1 hf a' k hk shot
  refine ⟨l,hl,?_,path⟩
  let W₀ := wing false p
  have he (z) : ‖γ.emb.toRingHom z‖ = (place γ).abs z := (scope γ).norm_eq z
  have crit := ((W₀.windows (.first a) n).arch _ _ he).criteria stand.branch (W₀.paired _) hw _ he
  exact crit.collision hc hlt hh h2

open Filter

theorem kiosk [W.U.Aff] (Y : System W) {d : ℕ}
    (hY : Y.IsSolvableCover d) (x : W.U.pts Ω) :
    ∃ F : Sheet W.U, (∃ y, F.φ.onPts Ω y = x) ∧ ∀ s, Safe s → Nonempty (Kiosk Y F s) := by
  have := SmoothOfRelativeDimension.smooth 1 W.U.scheme.hom
  obtain ⟨C⟩ : Nonempty (Cage W.U) := cage
  obtain ⟨A⟩ := director x
  obtain ⟨B,D,hm,fit⟩ := exists_pair W x x A.tracks
  obtain ⟨T⟩ := DoubleTower.exists B.pen Y
  have := pen_ok T
  choose R aim using fun a => (D a).aimed_reel (B.pen.forget ≫ A.q)

  -- Local data at coordinate i for any budget covering a cost profile.
  have he : ∃ p, A.scene.Profile p ∧ ∀ᶠ i in A.scene.base, ∀ a b, 0 ≤ b → b.IsPin →
      p i ≤ b → Opened C A.q (R a) i x (A.point i) b := by
    have hf := eventually_all.mpr fun a => (fit a).2
    have ha : ∀ᶠ i in A.scene.base, ∀ a, Aims (R a) A.q i := by
      simpa only [Aims, eventually_all] using aim
    obtain ⟨p,hp,h⟩ := A.scene.cost_iff.mp (eventually_all.mpr fun a =>
      ((R a).cost_curtain T).and (eventually_all.mpr fun c => eventually_all.mpr fun j =>
        C.cost (((D a).sheet c).tracks j)))

    refine ⟨p,hp,?_⟩
    filter_upwards [hf, ha, h] with i hf ha hi a b hb pin le
    have k (v) := hi v _ (Real.exp_le_exp.mpr (le (.inl v))) a
    exact ⟨(R a).stage hb pin (fun v => (k v).1), ha a, hf a,
      fun c j f hf v => (k v).2 c j f hf⟩

  -- Realize on sheet. Safe set gives one budget.
  obtain ⟨p,hp,h⟩ := he
  obtain ⟨U,eq,hx,idx,hi,pay⟩ := A.extract _ _ h hp
  refine ⟨U,hx,fun s hs => ?_⟩
  obtain ⟨b,hb,pin,cost⟩ := pay s hs
  refine assemble T (splits hY) C eq A.localCoord D R (fun a => (fit a).1) hm
    (fun y => idx y) b hb pin (fun y a => ?_)
  rw [← (hi y).1]
  exact (hi y).2 a b hb pin (cost y y.property)

end Follow
end BSD.P4.Passport

end OAI.NumberTheory.BirchSwinnertonDyer
