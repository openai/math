module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Law

/-!
# Volume geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {K R X : Type} [Field K] [Finite R] [Finite X]

open Gen

variable {C : Tariff K} {r : ℝ} {g h : Gen K R}

namespace Law

variable (L : Law Site C) (r)

lemma v_cvx {j : Gen K R} (hg : g.Full) (hh : h.Full) (hj : j.Full)
    {a b : ℝ} (hab : a + b = 1)
    (hyp : ∀ (P : Price Site C) J, P.hubReal r j J ≤ a * P.hubReal r g J + b * P.hubReal r h J) :
    L.vol r j ≤ a * L.vol r g + b * L.vol r h := by
  refine le_of_tendsto_of_tendsto' (L.net_lim r hj)
    (((L.net_lim r hg).const_mul a).add ((L.net_lim r hh).const_mul b)) fun J => ?_
  rw [← avg_net, ← avg_net, ← avg_net, ← avg_const_mul, ← avg_const_mul, ← avg_add]
  refine L.mono (Price.net_bnd ..) (((Bounded.const _).mul (Price.net_bnd ..)).add
    ((Bounded.const _).mul (Price.net_bnd ..))) fun P _ => ?_
  obtain rfl : a = 1 - b := by linarith
  unfold Price.net; linarith [hyp P J]

lemma v_convex (hg : g.Full)
    {s t u} (hs : g.view.Score s) (ht : g.view.Score t) (hu : g.view.Score u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : u = a • s + b • t) :
    L.vol r (g.rescore u hu) ≤ a * L.vol r (g.rescore s hs) + b * L.vol r (g.rescore t ht) := by
  subst u
  apply L.v_cvx r _ _ _ hab
  · intro P J
    exact P.real_convex (Ctx.sep_place g r (hub J))
      (Ctx.sc_place (g.rescore _ hs) ..) (Ctx.sc_place (g.rescore _ ht) ..) g.tensor ha hb hab
  all_goals exact hg

lemma v_joint (hc : ¬ C.arch)
    {S : Type} {V : View S X} (hV : V.Separates)
    {s t u} (hs : V.Score s) (ht : V.Score t) (hu : V.Score u)
    {T : Matrix R X K} (hT : LinearIndependent K T)
    (f g : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : u = a • s + b • t) :
    L.vol r (Gen.placed hV T (a • f + b • g) u (hu.map _)) ≤
      a * L.vol r (Gen.placed hV T f s (hs.map _)) +
      b * L.vol r (Gen.placed hV T g t (ht.map _)) := by
  subst u
  apply L.v_cvx r _ _ _ hab
  · intro P J
    let W := (View.atom (none : Option S) R).prod (V.map some)
    let k (q : S → Plane) (x : Option S) := x.elim (hub J) (cloud r ∘ q)
    have hk : a • k f + b • k g = k (a • f + b • g) := by
      funext x
      cases x
      · simp [k, ← add_smul, hab]
      · apply WithLp.ofLp_injective
        simp [k, cloud, smul_add, smul_comm r]
    have sc {z} (hz : V.Score z) : W.Score (z ∘ Prod.snd) :=
      (hz.map _).comap _ (fun _ _ _ e => e.2)
    have hw : W.Separates := (View.separates_atom ..).prod (sep_map hV _)
    have q := P.real_joint hc hw (sc hs) (sc ht) (k f) (k g)
      (fun i => T i.1 i.2) ha hb hab
    rw [hk] at q
    simp only [Price.hubReal, Price.hubPrice, place, placed, View.map_map]
    simp only [W, View.map_prod, View.map_atom, View.map_map] at q
    exact q
  all_goals exact hT

lemma v_collapse (hg : g.Full) :
    L.vol r g.collapse ≤ C.lam * Real.log (C.F g.tensor) - C.c * Real.log (Nat.card R) := by
  have vp : g.collapse.place r (hub 0) = View.atom 0 (R × g.X) := by
    unfold place collapse
    simp only [move, rescore, View.map_map, show cloud r ∘ (fun _ : Plane => 0) = (fun _ => 0)
      from funext fun _ => by simp [cloud], Price.squeezed]
    ext a i j; simp [Prod.ext_iff, show hub 0 = 0 by rfl, imp_and]
  have he (P : Price Site C) : P.hubReal r g.collapse 0 = C.lam * Real.log (C.F g.tensor) := by
    change (P.score _ 0 g.tensor).unbotD 0 = _
    rw [vp, P.sc_atom, C.marks_zero_score, Tariff.mass]
    by_cases h : C.F g.tensor = 0
    · simp [h]
    rw [C.charge_of_ne h]; rfl
  have hh : g.collapse.Full := hg
  simpa only [net, rent, zero_add, hubReal, he, L.const] using L.net_ge r hh 0

lemma v_offset_le [Nonempty R] (hg : g.Full) (e : Plane) (J : ℝ) :
    L.net r g (2 * J) ≤
      (L.score (g.place r (hub J + cloud r e)) (g.s ∘ Prod.snd) g.tensor - rent C R J) +
        (dist (hub J) (cloud r e) - J) * Real.log (Nat.card R) := by
  let a := hub J + cloud r e
  have k := Price.bounded_sc C (Ctx.sep_place g r a) (Ctx.sc_place ..) g.tensor
  have q := L.mono (Price.hub_bnd r g (2 * J))
    (k.add (.const (dist a (hub (2 * J)) * Real.log (Nat.card R)))) (fun P _ => by
      rw [← WithBot.coe_le_coe, P.hub_coe r hg.tensor_ne_zero, WithBot.coe_add,
        P.coe_sc (Ctx.sep_place ..) _ hg.tensor_ne_zero]
      exact ((P.flux_atom _ _).prod_right _).score (Ctx.sc_place ..) _)
  have d : dist a (hub (2 * J)) = dist (hub J) (cloud r e) := by
    rw [show hub (2 * J) = hub J + hub J by apply WithLp.ofLp_injective; simp [hub, two_mul],
      dist_comm]
    exact dist_add_left ..
  rw [avg_add, L.const, d] at q
  unfold net hubReal score rent
  dsimp [a] at q
  linarith

lemma v_transl_le (hl : L.Good) (hg : g.Full) (e : Plane) :
    L.vol r (g.move (· + e)) ≤ L.vol r g := by
  cases isEmpty_or_nonempty R
  · rw [v_empty, v_empty]
  let h := g.move (· + e)
  have hh : h.Full := hg
  have q := (L.net_lim r hg).add ((dist_cloud_lim r e).mul_const (Real.log (Nat.card R)))
  rw [zero_mul, add_zero] at q
  refine ge_of_tendsto' q fun J => (L.net_ge r hh (2 * J)).trans ((L.v_offset_le r hh e J).trans ?_)
  have eq : h.place r (hub J + cloud r e) = (g.place r (hub J)).map (· + cloud r e) := by
    simp only [place, h, move, View.map_prod, View.map_atom, View.map_map]
    congr 2
    funext x; apply WithLp.ofLp_injective; simp [cloud, smul_add]
  change (L.score _ (g.s ∘ Prod.snd) g.tensor - _) + _ ≤ _
  rw [eq, hl.transl (Ctx.sep_place ..) (Ctx.sc_place ..)]
  exact le_rfl

lemma v_transl (hl : L.Good) (hg : g.Full) (e : Plane) :
    L.vol r (g.move (· + e)) = L.vol r g := by
  refine le_antisymm (L.v_transl_le r hl hg e) ?_
  have h := L.v_transl_le r hl (hg.move (· + e)) (-e)
  rw [show (g.move (· + e)).move (· + -e) = g by
    simp only [move, View.map_map, show (· + -e) ∘ (· + e) = id by ext; simp, View.map_id]] at h
  exact h

/-- Scale generator scores and sites. -/
def enlarge (g : Gen K R) (a : ℝ) : Gen K R :=
  (g.rescore _ (g.hs.smul a)).move (a • ·)

lemma v_enlarge_pos (L : Law Site (Tariff.cold K)) (hl : L.Exact)
    (hg : g.Full) {a : ℝ} (ha : 0 < a) :
    L.vol r (enlarge g a) = a * L.vol r g := by
  cases isEmpty_or_nonempty R
  · rw [v_empty, v_empty, mul_zero]
  let h := enlarge g a
  have hh : h.Full := hg
  refine tendsto_nhds_unique ((L.net_lim r hh).comp (tendsto_id.const_mul_atTop ha))
    (((L.net_lim r hg).const_mul a).congr fun J => ?_)
  have place_eq : h.place r (hub (a * J)) = (g.place r (hub J)).map (a • ·) := by
    simp only [place, h, enlarge, rescore, move, View.map_prod, View.map_atom, View.map_map,
      show hub (a * J) = a • hub J by apply WithLp.ofLp_injective; simp [hub]]
    congr 2
    funext x; apply WithLp.ofLp_injective; simp [cloud, smul_comm r]
  have av := L.avg_congr (Price.hub_bnd r h (a * J))
    ((Bounded.const a).mul (Price.hub_bnd r g J)) (fun P hp => by
      obtain ⟨H, rfl⟩ := hl P hp
      have sc := H.sc_hom (Ctx.sep_place g r (hub J)) (Ctx.sc_place ..) g.tensor ha.le
      rw [← place_eq] at sc
      rw [← WithBot.coe_eq_coe, H.hub_coe r hh.tensor_ne_zero, ← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
        H.hub_coe r hg.tensor_ne_zero]
      exact sc)
  rw [avg_const_mul] at av
  simp only [Function.comp_apply, id_eq, net, hubReal, av, rent, Tariff.cold_c]
  ring

lemma v_enlarge (L : Law Site (Tariff.cold K)) (hl : L.Exact)
    (hg : g.Full) {a : ℝ} (ha : 0 ≤ a) :
    L.vol r (enlarge g a) = a * L.vol r g := by
  rcases ha.eq_or_lt with rfl | ha
  · have hh : (enlarge g 0).Full := hg
    have q := L.v_enlarge_pos r hl hh (a := 2) (by norm_num)
    rw [show enlarge (enlarge g 0) 2 = enlarge g 0 by
      simp only [enlarge, move, rescore, View.map_map, Function.comp_def, zero_smul,
        smul_zero]
      congr 1
      exact smul_zero _] at q
    linarith
  exact L.v_enlarge_pos r hl hg ha

end Law

end OAI.NumberTheory.HeckeWeil.T
