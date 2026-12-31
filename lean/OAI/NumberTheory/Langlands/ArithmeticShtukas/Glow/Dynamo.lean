module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Light
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Cast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fade
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Glow dynamo

Lighting from a jump-functor intertwining the arrows after display,
fresh probe readings and controlled cost.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications.Sweep UpperHalfPlane Probe

/-- Change the height unit to (at least) u. We will use u ≥ 1. -/
@[expose] def swell (u : ℝ) (z : ℍ) : ℍ :=
  ⟨(max 1 u) • (z : ℂ), by
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul,add_zero]
    exact mul_pos (by positivity) z.im_pos⟩

lemma swell_coe {u} (hu : 1 ≤ u) (z : ℍ) : (swell u z : ℂ) = u • (z : ℂ) := by
  change max 1 u • _ = _
  rw [max_eq_right hu]

lemma swell_height {u} (hu : 1 ≤ u) (x) : (swell u (center x)).im = u := by
  change Complex.im _ = _
  rw [swell_coe hu]
  simp [Complex.real_smul, center]

variable [PricingAPI]

variable {C : DGCat.{0}} [Stable C] {D E : TriCat.{0}}
  {A T : Enh C C}

variable {N : DGCat.{0}} [Stable N]

/-- A drum ready for the normalized argument. Senses are functors after the
intertwining display. The broad-width expense constants are integers;
required for all sufficiently large u. -/
structure Dynamo (P : ℍ → Price C.triCat) (Q : ℍ → Price D) (R : ℍ → Price E)
    (a : Bow C.triCat) (b : Bow D) (J : C.triCat ⥤ D) (F : D ⥤ E)
    (f : C.Obj → ℂ) (d : ℕ) (V : Drum N) : Prop where
  cont : ContinuousOn (fun u => P (swell u (center 0))) (Set.Ici 1)
  exact : TriCat.Exact J
  display (z) : (Q z).Display (R z) F
  bridge : Nonempty (Bridge a b J F)
  cost : ∃ k : ℝ, ∀ u, 1 ≤ u → k ≤ u → ∀ x,
    (P (swell u (center 0))).Sends (Q (swell u (center x))) J k ∧
    ∀ X, (Q (swell u (center 0))).mass (J.obj X) ≤ k * (P (swell u (center 0))).mass X
  defect : ∃ r, ∀ u, 1 ≤ u → r ≤ u → ∀ p X,
    (P (swell u (center 0))).Ioc (p-0.066) (p+0.066) X →
    ‖f X‖ ≤ r * (Q (swell u (center 0))).mass (J.obj X)
  integral : V.P.IsIntegral
  sense : ∃ l : ℝ, ∀ u : ℚ, 1 ≤ u → l ≤ u →
    ∃ (good : ℚ → D → Prop) (G : E ⥤ (axle d N).triCat),
      (∀ z, (R (swell u z)).Display (V.sound d z) G) ∧
      (∀ x (t : ℚ), x + l < t → Generates (Q (swell u (center x))) (good t)) ∧
      ∀ t, ∀ e : TriCat.Exact ((F ⋙ G) ⋙ tap d N t),
        (shutter b _ e).Fresh V.P (good t) J

namespace Dynamo

open Filter Topology

omit [PricingAPI] in
private lemma push {Q : Price D} {F : D ⥤ D} (s : ℝ)
    (e : TriCat.Exact F) (h : Q.Sends Q F 0) (z : ∀ X, Q.Z (F.obj X) = s • Q.Z X)
    (p : ℝ) {X Y} (f : X ⟶ Y) :
    Q.rk p (F.map f) = s * Q.rk p f := by
  have d (p : ℝ) (X) : Q.D p (F.obj X) = s * Q.D p X := by
    have k := Q.cut p X
    have g : Q.Ge p (F.obj (Q.upper p X)) := by simpa using h.ge (Q.high_ge k.high)
    rw [Q.D_add_low (k.ext.map e) (by simpa using h.low k.low), Q.D_ge g, Q.D_eq k,
      z, turnIm_smul]
  obtain ⟨_,_,t⟩ := D.cone f
  rw [Q.rk_cone p (e t), Q.rk_cone p t,d,d,d,mul_sub,mul_add]

variable {d : ℕ} (V : Drum N) [FadeAPI]

private lemma consume {A B} (f : A ⟶ B) (x : ℚ) (p : ℝ) :
    Tendsto (fun n => (V.sound d (fade x n)).rk p f) atTop
      (𝓝 (V.P.rk p ((tap d N x).map f))) := by
  have z : (tap d N x).map (0 : A ⟶ B) = 0 := (eval_exact ..).map_zero
  simpa only [miss,z,Price.rk_zero,sub_zero,sub_sub_cancel] using
    (FadeAPI.limitMiss V (0 : A ⟶ B) x p).sub (FadeAPI.limitMiss V f x p)

private lemma passive {Q : ℍ → Price D} {g : ℕ} {b : Bow D} {w : ℝ}
    (h : Drive Q g b w) (u)
    {G : D ⥤ (axle d N).triCat}
    (s : ∀ z, (Q (swell u z)).Display (V.sound d z) G)
    (t : ℚ) (p : ℝ) {X Y} (f : X ⟶ Y)
    (k : V.P.rk p ((tap d N t).map (G.map f)) = 0) :
    V.P.rk p ((tap d N t).map (G.map (b.A.map f))) = 0 := by
  obtain ⟨a,-,hp⟩ := h.passive
  refine (tendsto_nhds_unique_of_eventuallyEq (consume V ..)
    ((consume V (G.map f) t p).const_mul a) ?_).trans (by rw [k,mul_zero])
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [(s _).rk, (s _).rk]
    exact push _ b.exactA (h.sends _) (hp _) p f

variable {V} {P : ℍ → Price C.triCat} {Q : ℍ → Price D} {R : ℍ → Price E}
  {b : Bow D} {J : C.triCat ⥤ D} {F : D ⥤ E}
  {f : C.Obj → ℂ}

omit [PricingAPI] [FadeAPI] in
private lemma bridge_post {a} {N' : TriCat.{0}} (v : Bridge a b J F)
    (G : E ⥤ N') : Nonempty (Bridge a b J (F ⋙ G)) := by
  refine ⟨⟨Functor.isoWhiskerRight v.A G, Functor.isoWhiskerRight v.T G, ?_⟩⟩
  intro X
  have h := congrArg (fun y => G.map y) (v.comm X)
  erw [G.map_comp, G.map_comp] at h
  exact h

theorem lit [FundingAPI] {β : A ⟶ T} {w g} (sh : Shine)
    (h : Dynamo P Q R (castBow β) b J F f d V)
    (c : Drive P g (castBow β) w) (e : Drive Q g b w) :
    ∃ M, 0 < M ∧ Lit (fun u => P (swell u (center 0))) g (castBow β) w f 0.435 M := by
  obtain ⟨k,hk⟩ := h.cost
  obtain ⟨l,hl⟩ := h.sense
  obtain ⟨r,hr⟩ := h.defect
  obtain ⟨s,hs⟩ := c.loss
  obtain ⟨t,ht⟩ := e.loss
  obtain ⟨K,k',l',r',s',t'⟩ : ∃ K : ℕ, k ≤ K ∧ l ≤ K ∧ r ≤ K ∧ s ≤ K ∧ t ≤ K := by
    simpa only [← max_le_iff] using exists_nat_ge (max k (max l (max r (max s t))))
  obtain ⟨M,m,go⟩ := light sh d K (gauge (one d)).rates K (by positivity) K
  refine ⟨M,m,go _ _ _ _ _ h.cont ?_⟩
  intro j hj u hu ju
  have up : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have le : (K : ℝ) ≤ u :=
    (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast hj : (1:ℝ) ≤ j))).trans ju
  obtain ⟨good,G,dis,gen,fresh⟩ := hl u hu (l'.trans le)
  have pr (z) := (h.display _).trans (dis z)
  have u0 := hk u up (k'.trans le)
  have b0 (x) := ht j hj (swell u (center x)) (by
    rw [swell_height up]; exact (mul_le_mul_of_nonneg_right t' (by positivity)).trans ju)
  refine ⟨⟨D,b,J,V.slot d,F ⋙ G,fun x => Q (swell u (center x)),good⟩,Drive.slack j,
    (Drive.slack_mul hj).le, ?_, ?_⟩
  · exact {
      weight := c.pos
      loss := (Drive.slack_pos hj).le
      budget := (model ..).toView.slot_budget (fun _ hz => funded _ _ hz)
      integral := h.integral
      display x := pr _
      bridge := bridge_post h.bridge.some G
      exact := h.exact
      sends x := (u0 x).1.mono k'
      mass X := ((u0 0).2 X).trans (mul_le_mul_of_nonneg_right k' ((P _).mass_nonneg _))
      active := c.sends _
      slide := (hs j hj _ (by
        rw [swell_height up]; exact (mul_le_mul_of_nonneg_right s' (by positivity)).trans ju)).1
      susp := castBow_pow_susp β _
      shadow x := (b0 x).1
      upper x := (b0 x).2.1
      lower := (b0 0).2.2
      gen x v g := gen _ _ (lt_of_le_of_lt (by gcongr) g)
      fresh := fresh
      passive t := passive V e u pr t _
    }
  · intro p X x
    exact (hr _ up (r'.trans le) _ _ x).trans
      (mul_le_mul_of_nonneg_right r' ((Q _).mass_nonneg _))

end Dynamo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
