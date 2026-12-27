module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Transfer.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Ferry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Box

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
open P2

open P2.H _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat
open scoped SimpleScore

variable {A : Arith} [Shifts A] {V N : A.C} {k : Knob} {s : Stage k} {K : Level}
    {Y α : Type} [AddCommGroup Y] {b : BinGame s K Y}

set_option maxHeartbeats 50000
namespace Transfer
attribute [-simp] End.one_def End.mul_def

open SimpleScore
open scoped RHom

variable {X M : A.C} {m : Mask V N α b}

variable {d : Grain} {O : Type} {p : Packet d b O} {r : Probe b M}

/-!
# Landing

Comparing specialized scores: contraction, skipping rows, and
exporting transfers from the hull formalism.
-/

section
omit [Shifts A]
variable [Bundle X]

variable {F : SimpleScore (Cut X)} (D : Depth A) (hf : F.Rational)
    (U W Z : RIso X X)

/-- Specialized separation between two motions applied to the same signal. -/
def sep : ℝ :=
  ((U ▶ᵣ F).spec D (hf.act U)).d₁ ((W ▶ᵣ F).spec D (hf.act W))

lemma sep_triangle :
    sep D hf U Z ≤ sep D hf U W + sep D hf W Z :=
  d₁_triangle ..

lemma sep_le : sep D hf U W ≤ D.cost * (U ▶ᵣ F).d₁ (W ▶ᵣ F) :=
  d₁_spec_le ..

private lemma sp_equal {F' : SimpleScore (Cut X)} (hf' : F'.Rational)
    (e : F = F') : F.spec D hf = F'.spec D hf' := by subst_vars; rfl

lemma sep_mul (hz : Z.Valid D.zone) :
    sep D hf (Z*U) (Z*W) = sep D hf U W := by
  unfold sep
  rw [sp_equal _ _ ((hf.act U).act Z) (RIso.act_mul ..),
      sp_equal _ (hf.act (Z*W)) ((hf.act W).act Z) (RIso.act_mul ..)]
  exact RIso.d₁_spec_act_act hz _ _

lemma sep_chart [Bundle M] (e : RIso X M) {G : SimpleScore (Cut M)}
    (hg : G.Rational) (he : e.Valid D.zone) (h : e ▶ᵣ F = G) :
    sep D hg (e.conjIso U) (e.conjIso W) = sep D hf U W := by
  subst G
  unfold sep
  rw [sp_equal _ _ ((hf.act U).act e) (e.conjIso_act F U),
      sp_equal _ _ ((hf.act W).act e) (e.conjIso_act F W)]
  exact RIso.d₁_spec_act_act he _ _

/-- Compare two motions by showing their quotient fixes levels after
skipping some low-rank rows. -/
lemma sep_skip {c : ℝ} (hc : 0 < c) (h0 : 0 ≤ F)
    (h1 : F ≤ SimpleScore.const c)
    (hu : U.Valid D.zone) (hv : (U⁻¹ * W).Valid D.zone)
    {E G : RHom X X} (he : E.Valid D.zone)
    (ha : Agree D ((1-E) * (U⁻¹ * W).hom) G)
    (hg : F.Maps G.gen F) :
    sep D hf U W ≤ D.cost * (2 * c * E.rank) := by
  rw [← sep_mul D hf U W U⁻¹ hu.symm, inv_mul_cancel, sep,
      d₁_comm, RIso.spec_act hv,
      sp_equal _ (hf.act 1) hf (RIso.act_one _)]
  have move : (F.spec D hf).Maps (((U⁻¹ * W).red D hv).hom ≫ (𝟙 _ - E.red D)) (F.spec D hf) := by
    have h := RHom.maps_red ha.rv hf hf hg
    rw [← ha.eq, RHom.red_mul ((.one _ : RHom.Valid _ _).sub he) hv.hom,
      RHom.red_sub (.one _) he, RHom.red_one] at h
    exact h
  exact (discarded _ _ hc (spec_const_le D hf h0) (spec_le_const D hf h1) move).trans
    ((mul_le_mul_of_nonneg_left (RHom.rank_red_le he) (by positivity)).trans_eq (by ring))

end

variable (h : Hull m X)

lemma Hull.rational_beat (M : A.C) : (h.beat M).Rational := h.rational.cylL _

lemma Hull.zero_le_beat (M : A.C) : 0 ≤ h.beat M := by
  rw [beat, ← cylL_zero]
  exact cylL_mono h.base

lemma Hull.beat_le (M : A.C) : h.beat M ≤ SimpleScore.const (3*s.L) := by
  rw [beat, ← cylL_const]
  exact cylL_mono h.cap

lemma Hull.maps_beat (D : RHom M M) : (h.beat M).Maps (D.left X).gen (h.beat M) := by
  intro t
  rw [beat, level_cylL]
  change (D.left X).push _ ≤ _
  rw [RHom.push_left]
  exact tensorCut_mono le_rfl le_top

variable [Bundle X] [Bundle M]

lemma Line.skip (n : Line α p r) (hx : mass X = 1)
    {v z z'} (hv : v ∈ b.test) (hs : p.Skips v z z')
    {t} (pos : 0 < t) (le : t ≤ s.P) :
    let D := A.shiftAt K (.finite v) t
    sep D (h.rational_beat M) (n.move h z) (n.move h z') ≤
      D.cost * (2 * (3 * s.L) * (4 * s.P ^ (-100 * d.x k))) := by
  intro D
  let R := n.rig.V z * (n.rig.V z')⁻¹
  obtain ⟨E, exc⟩ := n.lift.skips hv hs
  have eq : (n.move h z)⁻¹ * n.move h z' = n.load h R := by
    rw [Line.move, Line.move, ← map_inv, ← map_mul, Line.back, Line.back,
      mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have ue : E.Valid D.zone := exc.valid.mono le_top
  have hu := (n.valid h z v hv).zone t
  have ur : R.Valid D.zone :=
    ((n.lift.valid z v hv).mul (n.lift.valid z' v hv).symm).zone t
  have ha : Agree D ((1 - E.left X) * ((n.move h z)⁻¹ * n.move h z').hom)
      (((1-E)*R.hom).left X) := by
    have sub : (1-E).left X = 1 - E.left X := by
      change RHom.leftEnd X M _ = _
      rw [map_sub, map_one]
      rfl
    rw [eq, ← sub]
    apply h.agree_discard
    · exact fun i => (Commute.one_left _).sub_left (exc.sites i).symm
    · intro i
      have vr : ((1-E)*R.hom).Valid D.zone :=
        ((RHom.Valid.one _).sub ue).mul ur.hom
      have vp : (n.rig.sites.rat.p i).Valid D.zone := by rw [Blocks.rat_p]; exact .map ..
      exact ⟨vr.mul vp, vp.mul vr, congrArg End.coeHom (exc.localEq i t pos le)⟩
  refine (sep_skip D (h.rational_beat M) _ _
    (by positivity) (h.zero_le_beat _) (h.beat_le _)
    hu (hu.symm.mul ((n.valid h z' v hv).zone t))
    (ue.left X) ha (h.maps_beat _)).trans ?_
  rw [RHom.rank_left, hx, one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exc.small (by positivity))
    D.cost_nonneg

structure Trip (plan : Plan b α) (T : plan.Tuple → Motion X M) : Prop where
  safe (x) {D : A.C} (c : Cut (D ⊗ X))
      (stable : ∀ f, (RHom.left D (RHom.map (h.gate f).hom)).push c = c) :
    Safe c (T x)
  valid (x v) : v ∈ b.test → (T x).Valid (A.shiftAt K (.finite v)).zone
  pole (x) : (T x).hom.pole ⊤ ≤ s.P ^ (0.6 - 10 * k.a)
  arc {x y v κ} : plan.Walk v κ x y →
    Arc s (A.shiftAt K (.finite v)) κ (T x ▶ᵣ h.beat M) (T y ▶ᵣ h.beat M)
  arrive {v x f} : plan.Match v x f →
    ∀ t, 0 < t → t ≤ s.P →
    let D := A.shiftAt K (.finite v) t
    sep D (h.rational_beat M) (T x) (h.radio M f) ≤ D.cost * s.L ^ (-30:ℝ)

lemma ferry [Bundle V] [Bundle N] {plan : Plan b α}
    {M : A.C} [Neutral M] (hm : mass M = 1)
    (T : ∀ {X : A.C}, Hull m X → plan.Tuple → Motion X M)
    (send : ∀ {X} (h : Hull m X) x,
      (h.chart.right M).conjIso (T h x) = T (plain m) x)
    (go : ∀ {X} [Bundle X] (h : Hull m X), Trip h plan (T h)) :
    Nonempty (Ferry plan m) := by
  have u := go (plain m)
  exact ⟨{
    M := M
    massM := hm
    move x := assoc (T (plain m) x)
    keeps x _ c stable :=
      (u.safe x (plume c N) (fun f => plume_gate c _ (stable f))).pass_assoc
    valid x v hv := RIso.Valid.conjIso (.map ..) (u.valid x v hv)
    arc hw := by
      have w := (u.arc hw).move (α_ V N M)
      rw [Hull.beat, Hull.signal_plain, ← RIso.act_map, ← RIso.conjIso_act,
        ← RIso.act_map, ← RIso.conjIso_act,
        RIso.act_map, assoc_cyl] at w
      exact w
    robust x S hS g hg := by
      let v := refit S hS g hg
      dsimp only
      have eq := assoc_out (RIso.lattice S hS) (T v x) _ (send v x)
      refine ⟨?_, fun w f hw t pos le => ?_⟩
      · rw [eq, assoc, RIso.conjIso_hom, RIso.Valid.pole_conj (.map ..)]
        exact (go v).pole x
      · let hf := (m.rational.cylL M).cylR (S : A.C)
        let D := A.shiftAt K (.finite w) t
        change sep D hf _ (RIso.map ((g f).after M)) ≤ _
        have e : RIso.map ((g f).after M) = assoc (v.radio M f) :=
          (assoc_gate (g f)).symm
        rw [eq, e, assoc, sep_chart _ (v.rational_beat M) _ _ _ _ (.map ..)]
        · exact (go v).arrive hw _ pos le
        · unfold v
          rw [Hull.beat, signal_refit, RIso.act_map, assoc_cyl]
  }⟩

end Transfer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
