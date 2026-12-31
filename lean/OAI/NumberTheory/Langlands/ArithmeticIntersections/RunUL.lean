module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run
public import OAI.NumberTheory.Langlands.RankLimit.RelaxExists
public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Relaxing trial degrees

In an ultralimit we take relaxed degrees, maximizing over representatives.
For the mixed inequality we need representatives simultaneously nested
and attaining; see `joint`. For direct sum additivity we must handle arbitrary
representatives too, via restriction and projection; see `Pricing.le_split`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

theorem Elim.Pricing.le_split {C : Ac} [Tensor C] {W : WireSys C} {S : Symbols C}
    (P : Pricing S W) {A B : C} (x : S.sym A) (y : S.sym B) (p : W.pred (bip A B)) :
    P.degree (S.sum x y) p ≤ P.degree x (W.pre bip.inl p) + P.degree y (W.map bip.snd p) := by
  have k := (P.degree (S.sum x y)).supermod (W.prod ⊤ ⊥) p
  have hl : W.prod ⊤ ⊥ ⊓ p = W.prod (W.pre bip.inl p) ⊥ := by
    rw [W.prod_bot, W.prod_bot, W.map_pre]
  have hr : W.prod ⊤ ⊥ ⊔ p = W.prod ⊤ (W.map bip.snd p) := by
    rw [W.top_prod, W.top_prod, W.pre_map]
  rw [hl, hr, P.degree_prod, P.degree_prod, P.degree_prod, Degree.bot, add_zero, add_zero,
    ← Degree.coe_total, add_assoc, add_comm (P.degree y _)] at k
  exact (EReal.addLECancellable_coe _).add_le_add_iff_left.mp k

namespace Linearize.Run

open Elim
open Filter Topology

variable {C : Ac.{0}} [Tensor C] {W : WireSys C} {S : Symbols C} {I : Initial S W}
  {ι : Type} {U : UFrame ι} {ε : ι → ℝ} {T : ∀ i, Run I (ε i)}
  {A B : C}

structure UL (U : UFrame ι) (T : ∀ i, Run I (ε i)) where
  small : Tendsto ε U.f (𝓝 0)
  V : WireSys C
  complete : V.Complete
  q : WireSys.UL U (fun i => (T i).V) V

attribute [instance] UL.complete

namespace UL

variable (m : UL U T)

def lim (A) : RankLimit U (fun i => (T i).V.pred A) (fun _ => 1) (m.V.pred A) where
  toFun := m.q.cls
  map_top' := m.q.cls_top
  map_bot' := m.q.cls_bot
  map_inf' := m.q.cls_inf
  map_sup' := m.q.cls_sup
  nonneg := .of_forall fun _ => zero_le_one
  tendsto_rk' x := by simpa only [one_mul] using m.q.tendsto_rk x

def d (x : S.sym A) : m.V.pred A → EReal :=
  (m.lim A).relax (fun i => (T i).D x)

theorem le_d (x : S.sym A) (w : ∀ i, (T i).V.pred A) {c : EReal}
    (h : Tendsto (fun i => (T i).D x (w i)) U.f (𝓝 c)) :
    c ≤ m.d x (m.q.cls w) := (m.lim A).le_relax _ w (by simpa)

variable [U.CI]

theorem relaxes (x : S.sym A) : (m.lim A).Relaxes (fun i => (T i).D x) (m.d x) :=
  (m.lim A).relaxes_relax _

theorem upper (x : S.sym A) (w : ∀ i, (T i).V.pred A) :
    ∃ c ≤ m.d x (m.q.cls w), Tendsto (fun i => (T i).D x (w i)) U.f (𝓝 c) := by
  simpa using! (m.relaxes x).upper w

theorem attain (x : S.sym A) (p : m.V.pred A) :
    ∃ w, m.q.cls w = p ∧ Tendsto (fun i => (T i).D x (w i)) U.f (𝓝 (m.d x p)) := by
  have hp : p ∈ Set.range (m.lim A) := m.q.surj p
  simpa using! (m.lim A).relax_attain (fun i => (T i).D x) hp

theorem lower (x : S.sym A) (w : ∀ i, (T i).V.pred A)
    {c : ι → EReal} {r : EReal} (hc : Tendsto c U.f (𝓝 r))
    (h : ∀ᶠ i in U.f, c i ≤ (T i).D x (w i)) :
    r ≤ m.d x (m.q.cls w) := by
  obtain ⟨_, h₁, h₂⟩ := m.upper x w
  exact (le_of_tendsto_of_tendsto hc h₂ h).trans h₁

theorem bounds {x : S.sym A} (hx : I.N x) (y : S.sym A) (p : m.V.pred A) :
    m.d y p ≤ ↑(I.K x y * rk p) ∧
    m.d y p ≤ ↑((I.P.degree y).total + I.K x y * (m.V.mass A - rk p)) := by
  obtain ⟨w, rfl, h⟩ := m.attain y p
  have hc : Tendsto (fun i => ε i + I.K x y) U.f (𝓝 (I.K x y)) := by
    simpa using m.small.add_const (I.K x y)
  have hr := m.q.tendsto_rk w
  constructor
  · exact le_of_tendsto_of_tendsto' h (EReal.tendsto_coe.mpr (hc.mul hr))
      (fun i => ((T i).bounds hx y _).1)
  · apply le_of_tendsto_of_tendsto' h
      (EReal.tendsto_coe.mpr ((hc.mul ((m.q.tendsto_mass A).sub hr)).const_add _))
    intro i
    simpa only [(T i).total] using ((T i).bounds hx y (w i)).2

theorem ne_top (x : S.sym A) (p : m.V.pred A) : m.d x p ≠ ⊤ :=
  let ⟨_, hy⟩ := I.N_exists A
  ((m.bounds hy x p).1.trans_lt (EReal.coe_lt_top _)).ne

theorem bot (x : S.sym A) : m.d x ⊥ = 0 := by
  obtain ⟨_, hy⟩ := I.N_exists A
  refine le_antisymm (by simpa using (m.bounds hy x ⊥).1) ?_
  rw [← m.q.cls_bot]
  exact m.le_d x _ (by simp)

theorem top (x : S.sym A) : m.d x ⊤ = ↑(I.P.degree x).total := by
  obtain ⟨_, hy⟩ := I.N_exists A
  refine le_antisymm (by simpa using (m.bounds hy x ⊤).2) ?_
  rw [← m.q.cls_top]
  apply m.le_d
  refine tendsto_const_nhds.congr fun i => ?_
  rw [← (T i).total, Degree.coe_total]

omit [U.CI] in
theorem ev (_ : UL U T) (x : S.sym A) :
    ∀ᶠ i in U.f, Supermodular ((T i).D x) :=
  .of_forall fun _ => Degree.supermod _

def degree (x : S.sym A) : Degree (m.V.pred A) where
  toFun := m.d x
  bot := m.bot x
  top_ne_bot := by rw [m.top]; exact EReal.coe_ne_bot _
  bounded := by
    obtain ⟨y, hy⟩ := I.N_exists A
    refine ⟨|I.K y x| * m.V.mass A, fun p => (m.bounds hy x p).1.trans ?_⟩
    exact EReal.coe_le_coe <| mul_le_mul (le_abs_self _) (m.V.rk_le_mass p) (rk_nonneg p)
      (abs_nonneg _)
  supermod := (m.relaxes x).supermodular (m.ne_top x) (m.ev x)
  usc := (m.lim A).usc_relax _

theorem total (x : S.sym A) : (m.degree x).total = (I.P.degree x).total := by
  change (m.d x ⊤).toReal = _
  rw [m.top, EReal.toReal_coe]

private theorem match_le {x : S.sym A} {y : S.sym B} {e : IsoA A B} (h : S.Match e x y)
    (p : m.V.pred A) :
    m.d x p ≤ m.d y (m.V.map e.hom p) := by
  obtain ⟨w, rfl, hw⟩ := m.attain x p
  rw [← m.q.cls_map]
  exact m.le_d _ _ (hw.congr fun i => ((T i).D_match h _).symm)

theorem d_match {x : S.sym A} {y : S.sym B} {e : IsoA A B} (h : S.Match e x y)
    (p : m.V.pred A) :
    m.d y (m.V.map e.hom p) = m.d x p := by
  apply le_antisymm _ (m.match_le h p)
  refine (m.match_le (S.match_symm h) _).trans ?_
  rw [IsoA.symm_hom, m.V.map_inv_hom]

omit [U.CI] in
theorem tsum {a b : EReal} {f g : ι → EReal}
    (hf : Tendsto f U.f (𝓝 a)) (hg : Tendsto g U.f (𝓝 b)) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    Tendsto (fun i => f i + g i) U.f (𝓝 (a + b)) :=
  Tendsto.comp (EReal.continuousAt_add (.inl ha) (.inr hb)) (hf.prodMk_nhds hg)

theorem d_prod (x : S.sym A) (y : S.sym B) (p : m.V.pred A) (q : m.V.pred B) :
    m.d (S.sum x y) (m.V.prod p q) = m.d x p + m.d y q := by
  apply le_antisymm
  · obtain ⟨w, hw, h⟩ := m.attain (S.sum x y) (m.V.prod p q)
    obtain ⟨a, ha, ha'⟩ := m.upper x fun i => (T i).V.pre bip.inl (w i)
    obtain ⟨b, hb, hb'⟩ := m.upper y fun i => (T i).V.map bip.snd (w i)
    rw [m.q.cls_pre, hw, m.V.pre_inl_prod] at ha
    rw [m.q.cls_map, hw, m.V.map_snd_prod] at hb
    have ha₀ := ne_top_of_le_ne_top (m.ne_top _ _) ha
    have hb₀ := ne_top_of_le_ne_top (m.ne_top _ _) hb
    refine le_trans ?_ (add_le_add ha hb)
    exact le_of_tendsto_of_tendsto' h (tsum ha' hb' ha₀ hb₀) (fun i => (T i).price.le_split ..)
  · obtain ⟨u, rfl, hu⟩ := m.attain x p
    obtain ⟨v, rfl, hv⟩ := m.attain y q
    rw [m.V.prod_eq_inf, ← m.q.cls_pre, ← m.q.cls_pre, ← m.q.cls_inf]
    exact m.le_d _ _ ((tsum hu hv (m.ne_top _ _) (m.ne_top _ _)).congr fun i =>
      ((T i).D_prod ..).symm)

theorem narrow {x : S.sym A} (hx : I.N x) (p : m.V.pred A) :
    m.d x p ≤ 0 := by
  obtain ⟨w, rfl, h⟩ := m.attain x p
  simpa using le_of_tendsto_of_tendsto' h
    (EReal.tendsto_coe.mpr (m.small.mul (m.q.tendsto_rk w))) (fun i => ((T i).narrow hx _).1)

theorem joint (x : S.sym A) {p p' : m.V.pred A} (h : p ≤ p') (hp : m.d x p ≠ ⊥)
    (hp' : m.d x p' ≠ ⊥) :
    ∃ u v, m.q.cls u = p ∧ m.q.cls v = p' ∧
      Tendsto (fun i => ((T i).D x (u i)).toReal) U.f (𝓝 (m.d x p).toReal) ∧
      Tendsto (fun i => ((T i).D x (v i)).toReal) U.f (𝓝 (m.d x p').toReal) ∧
      ∀ᶠ i in U.f, u i ≤ v i ∧ (T i).D x (u i) ≠ ⊥ ∧ (T i).D x (v i) ≠ ⊥ := by
  obtain ⟨u, v, huv, hu, hv⟩ :=
    (m.relaxes x).exists_gets_pair (m.ne_top x) (m.ev x) hp hp' h
  refine ⟨u, v, hu.lim, hv.lim, ?_⟩
  have tu : Tendsto (fun i => (T i).D x (u i)) U.f (𝓝 (m.d x p)) := by simpa using hu.tendsto
  have tv : Tendsto (fun i => (T i).D x (v i)) U.f (𝓝 (m.d x p')) := by simpa using hv.tendsto
  refine ⟨Tendsto.comp (EReal.tendsto_toReal (m.ne_top _ _) hp) tu,
    Tendsto.comp (EReal.tendsto_toReal (m.ne_top _ _) hp') tv, ?_⟩
  filter_upwards [tu.eventually_ne hp, tv.eventually_ne hp'] with i hi hi'
  exact ⟨huv i, hi, hi'⟩

section
omit [U.CI]

def e : W.Emb m.V := m.q.lift fun i => (T i).e

theorem even (q : W.pred B) : m.V.EvenCut (m.e q) := by
  intro A p
  obtain ⟨w, rfl⟩ := m.q.surj p
  rw [e, m.q.lift_app, ← m.q.cls_rect]
  exact tendsto_nhds_unique (m.q.tendsto_rk _)
    (((m.q.tendsto_rk w).mul (m.q.tendsto_rk _)).congr fun i => ((T i).even q _).symm)

theorem edge (u v : ∀ i, (T i).V.pred A) (q : W.pred B) :
    m.V.ten.edge (m.q.cls u) (m.q.cls v) (m.e q) =
      m.q.cls (fun i => (T i).V.ten.edge (u i) (v i) ((T i).e q)) := by
  simp only [e, TensorPP.edge, m.q.lift_app, m.q.cls_sup, m.q.cls_rect, m.q.cls_cyl]

theorem share (y : S.sym B) (u v : ∀ i, (T i).V.pred A) (q : W.pred B) :
    Tendsto (fun i => I.share y q (rk (u i)) (rk (v i))) U.f
      (𝓝 (I.share y q (rk (m.q.cls u)) (rk (m.q.cls v)))) :=
  ((m.q.tendsto_rk u).mul_const _).add
    (((m.q.tendsto_rk v).sub (m.q.tendsto_rk u)).mul_const _)

end

def run : Run I 0 where
  V := m.V
  complete := m.complete
  e := m.e
  even := m.even
  D := m.degree
  total := m.total
  D_match := m.d_match
  D_prod := m.d_prod
  narrow hx p := by
    rw [zero_mul, zero_mul, EReal.coe_zero]
    exact ⟨m.narrow hx p, m.narrow hx p⟩
  mixed {A B} x y p p' q h hp hp' hq := by
    obtain ⟨u, v, rfl, rfl, tu, tv, ev⟩ := m.joint x h hp hp'
    rw [m.edge]
    have t := (((tu.const_mul (W.mass B - rk q)).add (tv.const_mul (rk q))).add
      (m.share y u v q))
    refine m.lower _ _ (EReal.tendsto_coe.mpr t) ?_
    filter_upwards [ev] with i hi
    exact (T i).mixed x y hi.1 hi.2.1 hi.2.2 hq
  variation x y z p p' q h hp hp' hq j := by
    obtain ⟨u, v, rfl, rfl, _, _, ev⟩ := m.joint x h hp hp'
    rw [m.edge]
    obtain ⟨w, rfl, tw⟩ := m.attain (S.tensor x z) j
    obtain ⟨c, hc, tc⟩ := m.upper (S.tensor x y) w
    refine le_trans ?_ (add_le_add hc le_rfl)
    refine le_of_tendsto_of_tendsto tw
      (tsum tc (EReal.tendsto_coe.mpr (((m.share z u v q).sub (m.share y u v q)).add
        ((m.q.tendsto_dist w _).const_mul _)))
        (ne_top_of_le_ne_top (m.ne_top _ _) hc) (EReal.coe_ne_top _)) ?_
    filter_upwards [ev] with i hi
    exact (T i).variation x y z hi.1 hi.2.1 hi.2.2 hq _

end UL

/-- Existence of wire ultralimits on C. -/
def HasUL (C : Ac.{0}) [Tensor C] : Prop :=
  ∀ {ι : Type} (U : UFrame ι) [U.CI] (V : ι → WireSys C), WireSys.Bdd U V →
    ∃ Z : WireSys C, Z.Complete ∧ Nonempty (WireSys.UL U V Z)

theorem exists_UL (h : HasUL C) (U : UFrame ι) [U.CI] (T : ∀ i, Run I (ε i))
    (small : Tendsto ε U.f (𝓝 0)) : Nonempty (UL U T) := by
  obtain ⟨V, hV, ⟨q⟩⟩ := h U (fun i => (T i).V) (fun A =>
    ⟨W.mass A, .of_forall fun i => ((T i).mass_eq A).le⟩)
  exact ⟨⟨small, V, hV, q⟩⟩

end Linearize.Run
end OAI.NumberTheory.Langlands.ArithmeticIntersections
