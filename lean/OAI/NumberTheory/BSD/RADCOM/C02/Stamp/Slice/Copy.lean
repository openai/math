module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Slice.Picker
import OAI.NumberTheory.HeckeWeil.T.Score.Joint
import OAI.NumberTheory.HeckeWeil.T.Score.Flux

/-! # Pinning, recoding, copying -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Slice

open Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {K : Type} [Field K] {I : Type 1}
  {τ : Type} {D : Decor τ} {L : Layout τ}

variable {R : Type}

def Same (g h : Gen K R) [Finite R] : Prop :=
  ∀ {C : Tariff K}, ¬ C.arch → ∀ P : Price Site C, ∀ z : Gen K R,
    Gen.pin P z g = Gen.pin P z h

section Recode

variable [Finite R] [ScoreAPI]

omit [ScoreAPI] [Finite R] in
private lemma cover {g : Gen K R} {Z : Type} {x : Z → g.X}
    (h : ∀ r a, g.T r a ≠ 0 → a ∈ Set.range x)
    {z : Gen K R} (p : z.X × g.X)
    (hp : (∑ᶠ r, z.T r p.1 * g.T r p.2) ≠ 0) :
    p ∈ Set.range (fun u : z.X × Z => (u.1, x u.2)) := by
  by_cases hx : p.2 ∈ Set.range x
  · obtain ⟨i,hi⟩ := hx
    exact ⟨(p.1,i), by simp [hi]⟩
  · have H (r) : g.T r p.2 = 0 := not_ne_iff.mp fun hr => hx (h r _ hr)
    simp [H] at hp

lemma recode {g h : Gen K R} {Z : Type} (x : Z → g.X) (y : Z → h.X)
    (cx : ∀ r a, g.T r a ≠ 0 → a ∈ Set.range x)
    (cy : ∀ r a, h.T r a ≠ 0 → a ∈ Set.range y)
    (rel : ∀ p i j, g.view.rel p (x i) (x j) ↔ h.view.rel p (y i) (y j))
    (score : ∀ i, g.s (x i) = h.s (y i))
    (eqn : ∀ r i, g.T r (x i) = h.T r (y i)) :
    Same g h := by
  intro C na P z
  have : C.Full := ⟨fun a => (na a).elim⟩
  refine P.score_congr ((z.sep.prod g.sep).map _) ((z.sep.prod h.sep).map _)
    ((z.hs.prod g.hs).map _) ((z.hs.prod h.hs).map _)
    _ _ ?_ (cover cx) (cover cy) ?_ ?_
  · simp [View.rel_map, View.rel_prod, rel]
  · simp [score]
  · simp [eqn]

lemma cheaper_slice {C : Tariff K} (na : ¬ C.arch)
    {g : Gen K R} {w : g.X → ℕ} (hw : g.view.Has 0 w) (k : ℕ) :
    Gen.Cheaper C (g.slice w k) g 0 := by
  intro P z
  have : C.Full := ⟨fun a => (na a).elim⟩
  rw [WithBot.coe_zero, add_zero]
  let f := fun p : z.X × g.X => if w p.2 = k then (0:ℝ) else 1
  have hf : (z.view.prod g.view).Score f := .site 0 (by
    intro x y h; simp [f,hw h.2])
  refine P.score_face ((z.sep.prod g.sep).map _)
    ((z.hs.prod g.hs).map _) (hf.map _) ?_ ?_
  · intro x _; unfold f; split <;> norm_num
  · intro x
    change (∑ᶠ r, z.T r x.1 * (if w x.2 = k then g.T r x.2 else 0)) = _
    by_cases h : w x.2 = k <;> simp [h,f]

end Recode

variable {A : Type}

private lemma free {C : Tariff K} (P : Price Site C)
    (na : ¬ C.arch) {X : Type} [Finite X] {V : View Site X}
    {s} (hs : V.Score s) {f : X → A} {p q m : Site}
    (hm : m ∈ segment ℝ p q)
    (hp : V.Has p f) (hq : V.Has q f)
    (T : X → K) :
    P.score (V ⊔ View.copy m f) s T = P.score V s T := by
  apply le_antisymm
  · obtain ⟨a,b,ha,hb,hab,hm⟩ := hm
    let d (x : Site) := (x,x)
    have hW : (V.map d ⊔ View.copy (p,q) f).Score s := (hs.map d).mono le_sup_left
    have h := P.sc_interpolation hW hW Prod.fst Prod.snd
      (a • Prod.fst + b • Prod.snd) T ha hb
      (fun _ U => P.vval_joint na _ _ _ U ha hb hab)
    have eq : (a • Prod.fst + b • Prod.snd) ∘ d = id := by
      funext x; simp [d, ← add_smul, hab]
    simpa only [View.map_sup, View.map_map, View.map_copy, eq,
      show Prod.fst ∘ d = id from rfl, show Prod.snd ∘ d = id from rfl, View.map_id,
      Pi.add_apply, Pi.smul_apply, hm, sup_eq_left.mpr hp.copy_le, sup_eq_left.mpr hq.copy_le,
      ← add_smul, hab, one_smul, Price.mix_self hab] using h
  · have le : V ≤ V ⊔ View.copy m f := le_sup_left
    simpa using (P.flux_ultra na le).score (hs.mono le) T

@[instance_reducible] def copy (p : Plane) (g : Gen K R) (f : g.X → A) : Gen K R :=
  { g with
    view := g.view ⊔ View.copy p f
    sep := g.sep.mono le_sup_left
    hs := g.hs.mono le_sup_left }

private lemma copy_spot [Finite R] (g : Gen K R) (f : g.X → A)
    {a J : ℝ} (ha : 0 < a) (h : a ≤ J)
    (h₀ : g.view.Has 0 f) (hJ : g.view.Has (D.spot J) f) :
    Same (copy (D.spot a) g f) g := by
  intro C na P z
  let f' : z.X × g.X → A := fun x => f x.2
  have eqn : z.view.prod (copy (D.spot a) g f).view =
      z.view.prod g.view ⊔ View.copy (D.spot a) f' :=
    View.ext fun _ _ _ => and_assoc.symm
  have pos := ha.trans_le h
  have seg : cloud 1 (D.spot a) ∈ segment ℝ (cloud 1 0) (cloud 1 (D.spot J)) := by
    refine ⟨1-a/J, a/J, sub_nonneg.mpr ((div_le_one pos).mpr h),
      by positivity, sub_add_cancel .., ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext <;> simp [cloud, Decor.spot, smul_smul, div_mul_cancel₀ _ pos.ne']
  unfold Gen.pin
  rw [eqn, View.map_sup, View.map_copy]
  exact free P na (f := f') ((z.hs.prod g.hs).map _) seg
    (View.Has.map (V := z.view.prod g.view) (fun _ _ e => h₀ e.2) _)
    (View.Has.map (V := z.view.prod g.view) (fun _ _ e => hJ e.2) _) _

variable [CharZero K] {S : Setup K I} {s : Spec S} (F : Hand s D)

lemma val_eq {g h : I → Card K D L}
    (cg : Caged S.u g) (ch : Caged S.u h)
    (e : ∀ᶠ i in S.u, Same (g i) (h i)) :
    F.val g = F.val h := by
  refine le_antisymm (F.cheaper_zero cg ch ?_) (F.cheaper_zero ch cg ?_) <;>
    filter_upwards [e] with i hi P z <;> simp [hi (S.na i) P z]

lemma relay_up {a J : ℝ} (ha : 0 < a) (h : a ≤ J)
    (relay : F.Relay a) : F.Relay J := by
  intro L g cg σ hσ
  let G := fun i => copy (D.spot a) (g i) (σ i)
  have cG : Caged S.u G := by
    obtain ⟨B,hB⟩ := cg
    refine ⟨max B ‖D.spot a‖,?_⟩
    filter_upwards [hB] with i hi p hp
    change p ∈ ((g i).view ⊔ View.copy (D.spot a) (σ i)).supp at hp
    rw [View.supp_sup] at hp
    rcases hp with hp|hp
    · exact (hi p hp).trans (le_max_left ..)
    · rw [show p = D.spot a from View.supp_copy _ _ hp]
      exact le_max_right ..
  have both : ∀ᶠ i in S.u, (G i).view.Has 0 (σ i) ∧ (G i).view.Has (D.spot a) (σ i) :=
    hσ.mono fun _ hi => ⟨hi.1.sup_left, (View.has_copy ..).sup_right⟩
  have eq₁ := val_eq F cG cg
    (hσ.mono fun i hi => copy_spot (D := D) (g i) (σ i) ha h hi.1 hi.2)
  rw [← eq₁, ← relay cG σ both]
  symm
  exact val_eq F (by exact cG) (by exact cg)
    (hσ.mono fun i hi => copy_spot (D := D) (D.twirl (g i) (σ i)) _ ha h hi.1 hi.2)

end OAI.NumberTheory.BSD.RADCOM.Stamp.Slice
