module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Conditions
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockProof

/-!
# Mask continuity at a closed state

For an equipped desk, on any closed state the rank from scores admits readable
gates for the approval markings, by the depth conditions on background rows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Shadow Forms CategoryTheory

variable {k : Type} [Field k]

namespace Scores

variable {G : Ground} {A : Arena G} {W : Type} {P : Pool W} {D : Model k P}
  (s : Scores A D.R) [s.Play D] {R : Type} [CommRing R] [Algebra k R]
  (f : R →ₐ[k] D.R)

/-- Rank gauge of an action. -/
def gauge : Gauge R where
  toFun x := s.rank (f x)
  zero := by rw [map_zero, s.rank_zero]
  add _ _ := by rw [map_add]; exact s.rank_add ..
  mul _ _ := by rw [map_mul]; exact s.mul.rank_right ..

lemma gauge_strong [s.Sylvester] : (s.gauge f).Strong := by
  intro x y z
  simp only [gauge, map_mul]
  rw [add_comm, add_comm _ (s.rank (f x))]
  exact s.sylvester ..

lemma dawn [s.LongView] {p : G.Pt} (h : ∀ x, s.StrictAt (A.inc p) (f x)) {u : R}
    (hu : 0 < s.depth (A.inc p) (f u)) :
    Dawn (s.gauge f) u := by
  let d (n : ℕ) : ℝ := n + 1
  let q (n : ℕ) : Gauge R := {
    toFun x := s.q (A.inc p) (d n) (f x)
    zero := by rw [map_zero, s.q_zero]
    add _ _ := by rw [map_add]; exact s.q_add _ (h _) (h _)
    mul _ _ := by rw [map_mul]; exact s.mul.q_right _ (h _) (h _)
  }
  have hd : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  refine ⟨q, fun _ x => s.q_le _ (h x), fun x => (s.tendsto_rank (h x)).comp hd,
    fun n => ?_⟩
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real hu
  obtain ⟨m, hm⟩ := exists_lt_nsmul (by exact_mod_cast hr : (0:ℝ) < r) (d n)
  refine ⟨m, (s.q_zero_iff (h _) (by unfold d; positivity : 0 < d n)).mpr ?_⟩
  rw [map_pow]
  exact le_trans (by exact_mod_cast hm.le : (↑(d n) : EReal) ≤ m • (r : EReal))
    ((nsmul_le_nsmul_right hr'.le _).trans (s.depth_pow _ (h _).rat _))

end Scores

namespace Forms.Desk

open Sites

variable {R S : CommAlgCat.{0} k}

/-- Clearing a fraction, unbundled version. -/
lemma principal_surj {f : R ⟶ S} {u}
    (h : IsPrincipal f.op u) (x : S) :
    ∃ (a : R) (n : ℕ), x * f (u^n) = f a := by
  let := f.hom.toRingHom.toAlgebra
  have : IsLocalization.Away u S := h
  obtain ⟨⟨a,_,n,rfl⟩,h⟩ := IsLocalization.surj (Submonoid.powers u) x
  exact ⟨_,_,h⟩

section

attribute [local instance] Princ.algebra Princ.localization

/-- Extension of clock continuity allowing local approval.
With local approval there is agreement on a finite cover. A bad region
could be shrunk into one member of the cover; there, use continuity from
global agreement to contradict its persistence. -/
private lemma approval_continuous [HaveComponent k] [ClockRead k]
    {d : Deco R} {C : Set (Component R)} (ha : d.RootApproval C)
    (g : R ⟶ S) (hc : FppfClosed S) {r : Gauge S} (hr : r.Strong)
    (hd : ∀ c ∈ C, (c.map g).Rises r)
    (f : S) {m} (hm : d.trust (g ≫ toAway S f) m) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s, mass s ≤ δ →
      ∃ (a : S) (n : ℕ), m s * toAway S f (f^n) = toAway S f a ∧ r a ≤ ε := by
  rcases ha with hC | hC
  · obtain ⟨c, hg, x, rfl, hx⟩ := (hC _ _).mp hm
    rw [Component.map_comp] at hx
    exact Component.continuous hc hr (hd _ hg) _ hx
  obtain ⟨x, rfl, hx⟩ := (hC _ _).mp hm
  suffices h : x.mask.AC (r.here _ (Submonoid.mem_powers f)) by
    have num := Mask.numerator h
    exact num
  by_contra hn
  obtain ⟨A, hf, hA, t, ht, he⟩ := Mask.bad_region _ hn
  have hf' := hf (Submonoid.mem_powers f)
  obtain ⟨U, hU, H⟩ := hx.finset
  obtain ⟨B, hB, hb, w, hw, l, hl, u, hu, hu'⟩ := Princ.positive_patch hf' hA hU
  obtain ⟨j, hj⟩ := (principal_toAway ..).exists_lift l hu'
  obtain ⟨c, hg, eq⟩ := H u hu
  have e : (x.map l.hom.toRingHom).component = (c.map g).map (toAway S w) := by
    rw [← Clock.map_component, ← hj, Component.map_comp, eq, ← Component.map_comp,
      Category.assoc, hj, Category.assoc, hl, Component.map_comp]
  refine Mask.not_smaller hf' (x := x.mask) ht he l.hom.toRingHom
    (by exact ConcreteCategory.congr_hom hl) hB hw hb ?_
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (hd _ hg).ac hc hr e ε hε
  exact ⟨δ, hδ, fun s hs =>
    (r.localize_anti _ _ _ le_rfl (Submonoid.powers_le.mpr hw) _).trans (h s hs)⟩

end

variable {X : Desk k}

abbrev decoration (X : Desk k) (T : X.B.State) := X.d.push (X.put T)

@[simp] lemma observe_put (T : X.B.State) (x) : X.observe T (X.put T x) = X.act x := rfl

namespace Equipped

variable (H : X.Equipped)
include H

lemma exists_closed : ∃ T, FppfClosed (X.state T) := by
  obtain ⟨_,_,_,h⟩ := H.close ⊥
  exact ⟨_,h⟩

lemma rational_see (T) : (X.see T).Rational := by
  intro x
  obtain ⟨_,hx⟩ := T.cover x
  exact H.background.rat ((T.mem_word ..).mp hx).bg

lemma observe_injective (T : X.B.State) : Function.Injective (X.observe T) := by
  classical
  intro x y h
  obtain ⟨I,hx⟩ := T.cover x
  obtain ⟨J,hy⟩ := T.cover y
  apply T.values_injective
  exact H.background.inj (I := I ⊔ J)
    (X.B.mono le_sup_left ((T.mem_word ..).mp hx).bg)
    (X.B.mono le_sup_right ((T.mem_word ..).mp hy).bg) h

lemma act_injective : Function.Injective X.act := by
  intro x y h
  exact X.B.values_injective (congrArg (⊥ : X.B.State).values
    (H.observe_injective ⊥ (a₁ := X.put ⊥ x) (a₂ := X.put ⊥ y) h))

variable [X.Valid] [HaveComponent k] [ClockRead k]

lemma state_continuous {T} (hT : FppfClosed (X.state T)) (g : X.state T)
    {m} (hm : (X.decoration T).trust (toAway _ g) m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, mass s ≤ δ →
      ∃ (a : X.state T) (n : ℕ), m s * toAway _ g (g^n) = toAway _ g a ∧
        X.s.rank (X.observe T a) ≤ ε := by
  have := H.longView
  have := H.sylvester
  obtain ⟨C,hC,hc⟩ := H.marked.clocks
  apply approval_continuous hC (X.put T) hT (X.s.gauge_strong (X.observe T)) _ _ hm _ hε
  intro c hc'
  apply Set.infinite_univ.mono
  intro i _
  obtain ⟨u,p,hi,hp,h⟩ := hc c hc' i
  refine ⟨X.put T u, ?_, X.s.dawn _ (p := p) ?_ hp⟩
  · rw [Component.locus_map]
    exact fun _ hx => hi hx
  · intro y
    obtain ⟨_,hy⟩ := T.cover y
    exact h _ _ ((T.mem_word ..).mp hy).bg

omit H [X.Valid] [HaveComponent k] [ClockRead k] in
lemma away_injective {A : CommAlgCat.{0} k} (g : A) (i : A →ₐ[k] X.D.R)
    (hi : Function.Injective i) (hg : IsUnit (i g)) :
    Function.Injective (toAway A g) := by
  intro x y h
  obtain ⟨⟨_,n,rfl⟩,he⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
    (Localization.Away g)).mp h
  exact hi ((hg.pow n).mul_right_inj.mp
    (by rw [← map_pow, ← map_mul, ← map_mul, he]))

omit H [HaveComponent k] [ClockRead k] in
lemma rank_action {x b : X.D.R} (hb : IsUnit b) : X.s.rank x ≤ X.s.rank (x*b) := by
  obtain ⟨b,rfl⟩ := hb
  simpa using X.s.mul.rank_left (x*↑b) (↑b⁻¹)

lemma continuous {f : X.R ⟶ S} {u} (hf : IsPrincipal f.op u)
    (i : S →ₐ[k] X.D.R) (hi : ∀ x, i (f x) = X.act x)
    {m} (hm : X.d.trust f m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, mass s ≤ δ → X.s.rank (i (m s)) ≤ ε := by
  obtain ⟨T,hT⟩ := H.exists_closed
  let g := X.put T u
  have hu : IsUnit (X.act u) := by rw [← hi]; exact hf.map_unit.map i
  have hg : IsUnit (X.observe T g) := hu
  obtain ⟨j,hj⟩ := hf.exists_lift (X.put T ≫ toAway _ g) (toAway_unit _ g)
  have hh := X.d.trust_map f j m hm
  rw [hj] at hh
  obtain ⟨δ,hδ,h⟩ := H.state_continuous hT g hh hε
  refine ⟨δ,hδ,fun s hs => ?_⟩
  obtain ⟨a,n,ha,he⟩ := h s hs
  change j.hom (m s) * _ = _ at ha
  obtain ⟨b,r,hb⟩ := principal_surj hf (m s)
  have hj' x : toAway _ g (X.put T x) = j.hom (f x) :=
    congrArg (fun k => k x) hj.symm
  have hab : X.put T b * g^n = a * X.put T (u^r) := by
    apply away_injective g _ (H.observe_injective T) hg
    change (toAway _ g).hom _ = (toAway _ g).hom _
    rw [map_mul, map_mul, hj', hj', ← hb, map_mul, mul_right_comm, ha]
  apply (rank_action (x := i (m s)) (show IsUnit (i (f (u^r))) from by
    rw [hi, map_pow]; exact hu.pow _)).trans
  rw [← map_mul, hb, hi, ← observe_put T b]
  apply (rank_action (show IsUnit (X.observe T (g^n)) from by rw [map_pow]; exact hg.pow _)).trans
  rw [← map_mul, hab, map_mul]
  exact (X.s.mul.rank_left ..).trans he
