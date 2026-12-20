module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Fan
import OAI.NumberTheory.HeckeWeil.T.Score.Joint

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Fan

open OAI.NumberTheory.BSD.RADCOM.Layout OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K : Type} [Field K] {C : Tariff K} (P : Price Site C)


lemma extend {x y : Site} (h : 0 < dist x y) (m : Site) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Site, 0 < dist p q ∧ (1/2:ℝ) • p + (1/2:ℝ) • q = m ∧
      dist x y + dist x p + dist y q ≤ dist p q + ε := by
  let v := m - (1/2:ℝ) • (x+y)
  let t := ‖v‖^2 / (dist x y * ε)
  let z := t • (x-y)
  have ht : 0 ≤ t := by unfold t; positivity
  have hz : ‖z‖ = t * dist x y := by
    simp [z, norm_smul, abs_of_nonneg ht, dist_eq_norm]
  let p := x + (z+v)
  let q := y - (z-v)
  have d : dist p q = (1+2*t) * dist x y := by
    rw [dist_eq_norm, show p-q = (1+2*t) • (x-y) by unfold p q z; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), dist_eq_norm]
  refine ⟨p,q,by rw [d]; positivity, by unfold p q v; module, ?_⟩
  have db : ‖z‖ * ε = ‖v‖^2 := by rw [hz]; unfold t; field_simp
  have hsq : (‖z+v‖ + ‖z-v‖)^2 ≤ (2*‖z‖ + ε)^2 := by
    linarith only [parallelogram_law_with_norm ℝ z v, sq_nonneg (‖z+v‖ - ‖z-v‖), db,
      sq_nonneg ε]
  rw [d, show dist x p = ‖z+v‖ by simp [p], show dist y q = ‖z-v‖ by simp [q]]
  linarith [le_of_sq_le_sq hsq (by positivity)]

variable {X B : Type} [Finite X] {V : View Site X} {s : X → ℝ}

lemma copy_mid (na : ¬ C.arch) (hs : V.Score s) {f : X → B}
    {p q m : Site} (hm : (1/2:ℝ) • p + (1/2:ℝ) • q = m)
    (hp : View.copy p f ≤ V) (hq : View.copy q f ≤ V) (T : X → K) :
    P.score (V ⊔ View.copy m f) s T ≤ P.score V s T := by
  let d (x : Site) := (x,x)
  have hW : (V.map d ⊔ View.copy (p,q) f).Score s := (hs.map d).mono le_sup_left
  have ha : 0 ≤ (1/2:ℝ) := by norm_num
  have hab : (1/2:ℝ) + 1/2 = 1 := by norm_num
  have h := P.sc_interpolation hW hW Prod.fst Prod.snd
    ((1/2:ℝ) • Prod.fst + (1/2:ℝ) • Prod.snd) T ha ha
    (fun _ U => P.vval_joint na _ _ _ U ha ha hab)
  have eq : ((1/2:ℝ) • Prod.fst + (1/2:ℝ) • Prod.snd) ∘ d = id := by
    funext x; norm_num [d, ← add_smul]
  simpa only [View.map_sup, View.map_map, View.map_copy, eq,
    show Prod.fst ∘ d = id from rfl, show Prod.snd ∘ d = id from rfl, View.map_id,
    Pi.add_apply, Pi.smul_apply, hm, sup_eq_left.mpr hp, sup_eq_left.mpr hq,
    ← add_smul, hab, one_smul, Price.mix_self hab] using h


lemma fiber_copy (f : X → B) (T : X → K) (p : Site) (i : B) :
    P.score (V ⊔ View.copy p f) s ({x | f x = i}.indicator T) =
      P.score V s ({x | f x = i}.indicator T) := by
  refine P.sc_congr ?_ (fun _ _ => rfl)
  intro x hx y hy r
  simp [Set.indicator] at hx hy
  exact and_iff_left (fun _ => hx.1.trans hy.1.symm)

def Good (f : X → B) (u : Finset Site) (V : View Site X) : Prop :=
  ∀ p ∈ V.supp, p ∉ u → View.copy p f ≤ V

omit [Finite X] in
lemma Good.copy {f : X → B} {u : Finset Site} (g : Good f u V) (p : Site) :
    Good f u (V ⊔ View.copy p f) := by
  intro a ha h
  rw [View.supp_sup] at ha
  rcases ha with h'|h'
  · exact (g a h' h).trans le_sup_left
  · have : a = p := View.supp_copy p f h'
    subst a; exact le_sup_right

lemma approx_le {x y : WithBot ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ↑(ε * d : ℝ)) :
    x ≤ y := by
  cases y with
  | bot => simpa using h 1 one_pos
  | coe y =>
    cases x with
    | bot => exact bot_le
    | coe x =>
      refine WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add fun ε hε => ?_)
      let t := ε/(d+1)
      have ht : 0 < t := by unfold t; positivity
      have hh := h t ht
      rw [← WithBot.coe_add, WithBot.coe_le_coe] at hh
      have : t*(d+1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith

lemma spread [Fintype B] [Nonempty B] (na : ¬C.arch)
    (u : Finset Site) (hs : V.Score s) (T : X → K) (f : X → B)
    (g : Good f u V) (c : WithBot ℝ)
    (fiber : ∀ i, P.score V s ({x | f x = i}.indicator T) = c)
    {x y : Site} (h : 0 < dist x y) (hx : View.copy x f ≤ V) (hy : View.copy y f ≤ V) :
    c + ↑(dist x y * Real.log (Nat.card B)) ≤ P.score V s T := by
  have nn : 0 ≤ Real.log (Nat.card B) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  induction u using Finset.induction_on generalizing V x y with
  | empty =>
    let s' := insert x (insert y V.fin.toFinset)
    have hf : ∀ a ∈ s', V.Has a f := by
      intro a ha
      have k : View.copy a f ≤ V := by
        simp [s'] at ha
        rcases ha with rfl | rfl | h'
        · exact hx
        · exact hy
        · exact g a h' (by simp)
      exact fun _ _ e => k e rfl
    have hw : dist x y ≤ width s' := by
      rw [← width_pair]
      exact width_mono (by simp [s'])
    rw [P.sc_fiber (Finset.insert_nonempty ..) _ hs hf, funext fiber, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const,
      C.c_nonarch na, add_zero, ← Nat.card_eq_fintype_card]
    · exact add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hw nn))
    · intro i hi
      simp; exact Or.inr (Or.inr hi)
  | @insert m u _ ih =>
    refine approx_le nn fun ε hε => ?_
    obtain ⟨p,q,h',hm,d⟩ := extend h m hε
    let W := V ⊔ View.copy p f ⊔ View.copy q f
    have sw : W.Score s := hs.mono (le_sup_left.trans le_sup_left)
    let Z := W ⊔ View.copy m f
    have hp : View.copy p f ≤ W := le_sup_right.trans le_sup_left
    have hq : View.copy q f ≤ W := le_sup_right
    have good : Good f u Z := by
      intro a ha h
      by_cases eq : a = m
      · subst a; exact le_sup_right
      exact ((g.copy p).copy q).copy m a ha (by simp [eq,h])
    have k := ih (sw.mono le_sup_left) good (fun i => by
      rw [fiber_copy, fiber_copy, fiber_copy, fiber]) h'
      (hp.trans le_sup_left) (hq.trans le_sup_left)
    replace k := k.trans (copy_mid P na sw hm hp hq T)
    have flux := ((P.flux_copy f x p).sup_left V).sup (P.flux_copy f y q)
    rw [sup_eq_left.mpr hx, sup_eq_left.mpr hy] at flux
    replace k := k.trans (flux.score hs T)

    refine (WithBot.add_le_add_iff_right
      (z := ↑(dist x p * Real.log (Nat.card B) +
        dist y q * Real.log (Nat.card B))) WithBot.coe_ne_bot).mp ?_
    rw [add_right_comm (P.score ..)]
    refine le_trans ?_ (add_le_add k le_rfl)
    rw [add_assoc, add_assoc, ← WithBot.coe_add, ← WithBot.coe_add]
    exact add_le_add le_rfl (WithBot.coe_le_coe.mpr (by
      linarith only [mul_le_mul_of_nonneg_right d nn]))

variable {τ : Type} {D : Decor τ} {L : Layout τ}

lemma relabel_rel (e : Hom L L) (p : Plane) (r s : D.Let L) :
    (D.view L).rel p r s ↔
      (D.view L).rel p (e.relabel D.alpha r) (e.relabel D.alpha s) := by
  simp [Decor.view, Hom.relabel_apply]
  symm
  rw [← e.e.forall_congr_right]
  refine forall_congr' fun i => ?_
  rw [e.tag_map, Equiv.symm_apply_apply]

lemma quote_bound (na : ¬C.arch) [Finite B] [Nonempty B]
    (σ : B → Hom L L) (g : Card K D L) {a : ℝ} (ha : 0 < a) :
    D.quote P g + ↑(a * Real.log (Nat.card B)) ≤ D.quote P (D.fan a σ g) := by
  let := Fintype.ofFinite B
  let G := D.fan a σ g
  let W := ((D.view L).prod G.view).map (cloud 1)
  let f : D.Let L × (g.X × B) → B := fun i => i.2.2
  have hs : W.Score (G.s ∘ Prod.snd) :=
    (G.hs.comap (W := (D.view L).prod G.view) Prod.snd (fun _ _ _ e => e.2)).map _
  have d : dist (cloud 1 0) (cloud 1 (D.spot a)) = a := by
    simp [dist_cloud, Decor.spot, norm_smul, D.unit, abs_of_pos ha]
  change _ ≤ P.score W _ G.tensor
  nth_rw 1 [← d]
  refine spread P na W.fin.toFinset hs G.tensor f
    (fun p hp h => (h (W.fin.mem_toFinset.mpr hp)).elim) _ ?_ (d.symm ▸ ha)
    (fun _ _ _ e he => (e _ he.symm).2.2.1 rfl)
    (fun _ _ _ e he => (e _ he.symm).2.2.2 rfl)
  intro i
  symm
  unfold Decor.quote
  refine P.sc_embed (fun (r,x) => ((σ i).relabel D.alpha r, x, i)) ?_ ?_
    (fun _ _ => rfl) ?_ ?_
  · rintro ⟨r,x⟩ ⟨s,y⟩
    simp
    exact fun h k => ⟨h, (Prod.mk.inj k).1⟩
  · rintro z ⟨r,x⟩ ⟨s,y⟩
    simp [W, G, Decor.fan, Decor.fanView, ← relabel_rel]
  · rintro ⟨r,x⟩
    rw [Set.indicator_of_mem (by exact rfl)]
    change g.T r x = g.T (((σ i).relabel D.alpha).symm _) x
    rw [Equiv.symm_apply_apply]
  · rintro ⟨r,x,j⟩ h
    have hji : j = i := without_expected_type Set.mem_of_indicator_ne_zero h
    subst j
    refine ⟨(((σ i).relabel D.alpha).symm r, x), ?_⟩
    simp

public theorem bounds : FanBound where
  quote na P _ _ _ _ _ _ σ g _ ha := quote_bound P na σ g ha
  movement := by
    intro K _ C _ τ D L B _ _ σ g a b h P z
    let W (x : ℝ) : View Site (z.X × (g.X × B)) :=
      (z.view.prod (g.view.prod (two 0 (D.spot x) B))).map (cloud 1)
    have d : dist (cloud 1 (D.spot a)) (cloud 1 (D.spot b)) = b - a := by
      rw [dist_cloud]
      simp [dist_eq_norm, Decor.spot, neg_add_eq_sub, ← sub_smul,
        norm_smul, D.unit, abs_of_nonneg (sub_nonneg.mpr h)]
    have flux : Flux P (W a) (W b) ((b-a)*Real.log (Nat.card B)) := by
      simp only [W, two, View.map_prod, View.map_sup, View.map_atom, ← d]
      exact (((P.flux_atom _ _).sup_left _).prod_left _).prod_left _
    exact flux.score ((z.hs.prod (D.fan a σ g).hs).map (cloud 1)) _

end OAI.NumberTheory.BSD.RADCOM.Stamp.Fan
