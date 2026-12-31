module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Wand.WandSlot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Row

/-!
# H⁰ division transfer

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust


open Filter

variable {I : ℕ → Type}

/-- Rows dividing the universal denominator. -/
def Factor (q : Zrows I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, 0 < q n i ∧ q n i ∣ (dg n : ℤ)

variable {q : Zrows I}

lemma Factor.partner (hq : Factor q) :
    ∃ z : Zrows I, (∀ᶠ n in uf.f, (z*q) n = fun _ => D.rep n) ∧
      ∀ p : Selector I, 0 ≤ (p.eval z).intReal ∧ (p.eval z).intReal ≤ D.intReal := by
  unfold Factor at hq
  let z : Zrows I := fun n i => dg n / q n i
  refine ⟨z, ?_, fun p => ?_⟩
  · have : ∀ᶠ n in uf.f, D.rep n = dg n := UFrame.Germ.rep_cls _
    filter_upwards [this, hq] with n hn hq'
    funext i
    exact (Int.ediv_mul_cancel (hq' i).2).trans hn.symm
  · rw [p.eval_def]
    unfold D
    constructor
    · ultra [p.large, hq] with n hn hq'
      rw [p.fn_eq hn]
      exact_mod_cast Int.ediv_nonneg (Int.natCast_nonneg (dg n)) (hq' (p.pick n hn)).1.le
    · ultra [p.large] with n hn
      rw [p.fn_eq hn]
      exact_mod_cast Int.ediv_le_self (q n (p.pick n hn)) (Int.natCast_nonneg (dg n))

namespace Row

variable {φ : Zrows I →+* F.A.End} (h : a.Row φ)

lemma reflect_slot (hq : Factor q) {r} (hr : 1 ≤ r) {x}
    (hx : ((h.acts q).map K t).f x ∈ (h.toOK.ball K t).b r) :
    x ∈ (h.toOK.ball K t).b r := by
  obtain ⟨z,hz,hz'⟩ := hq.partner
  have hr0 := zero_lt_one.trans_le hr
  have hD := zero_lt_one.trans_le den_D.one_le
  have b : ∀ p : Selector I, QP ((p.eval z).intReal * r / (D.intReal * r)) := by
    intro p
    rw [mul_div_mul_right _ _ hr0.ne']
    exact qp_one.mono (div_nonneg (hz' p).1 hD.le) ((div_le_one hD).mpr (hz' p).2)
  have e : φ z * φ q = a.act D := by
    rw [← map_mul]
    exact (h.ae hz).trans (h.uniform D)
  have id : ((h.acts z).map K t).f (((h.acts q).map K t).f x) =
      (h.toOK.ball K t).hz D x := by
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [Fabric.Goes.map_rf, Fabric.Goes.map_rf, OK.ball_hz_rf]
    apply congrArg
    exact Subtype.ext (congrArg (fun f => f.f x.val) e)
  apply ((h.toOK.ball K t).hz_mem_iff den_D hr).mp
  rw [← id]
  exact h.slot_small K t hr (den_D.raise hr) b hx

private lemma pull {A B C A' B' C' : DC R}
    {u : A ⟶d A'} {v : B ⟶d B'} {w : C ⟶d C'}
    {q : End A'} {q' : End B'} {q'' : End C'}
    (i : B ⟶d A) {j : B' ⟶d A'}
    {p : B ⟶d C} (p' : B' ⟶d C')
    (hA : A'.Nonneg) (hj : Injective j.f) (hp : Surjective (p.H 0))
    (hdiv : ∀ x, ∃ y, u.H 0 x = q.H 0 y)
    (hsat : ∀ y x, j.f x = q.f y → ∃ z, j.f z = y)
    (hi : ∀ x, j.f (v.f x) = u.f (i.f x))
    (hi' : ∀ x, j.f (q'.f x) = q.f (j.f x))
    (hg : ∀ x, p'.f (v.f x) = w.f (p.f x))
    (hg' : ∀ x, p'.f (q'.f x) = q''.f (p'.f x)) :
    ∀ x, ∃ y, w.H 0 x = q''.H 0 y := by
  intro x
  obtain ⟨x,rfl⟩ := hp x
  obtain ⟨x,rfl⟩ := B.mkH_surjective 0 x
  obtain ⟨y,e⟩ := hdiv (A.mkH 0 (i.cycles 0 x))
  obtain ⟨y,rfl⟩ := A'.mkH_surjective 0 y
  rw [Hom.H_mkH, Hom.H_mkH] at e
  have eq : j.f (v.f x.val) = q.f y.val :=
    (hi _).trans (Subtype.ext_iff.mp (hA.inj e))
  obtain ⟨z,hz⟩ := hsat _ _ eq
  have hz' : z ∈ B'.cycles 0 := by
    rw [mem_cycles]
    have hy := mem_cycles.mp y.2
    constructor
    · exact hj (by rw [← j.p_f, hz, hy.1])
    · exact hj (by rw [← j.d_f, hz, hy.2, map_zero])
  have : v.f x.val = q'.f z := hj (by rw [eq, hi', hz])
  use C'.mkH 0 (p'.cycles 0 ⟨z,hz'⟩)
  rw [Hom.H_mkH, Hom.H_mkH, Hom.H_mkH]
  apply congrArg
  apply Subtype.ext
  exact ((hg _).symm.trans (congrArg p'.f this)).trans (hg' z)

end Row

lemma Good.gate_epi (g : a.Good K) (t i) (hv : ((F.piece a.axle).slot K t).Van (i+1)) :
    Surjective ((a.gate_goes.map K t).H i) := by
  intro x
  exact ((g.toOK.gate_vertical.short g.bridge_reg t).exact_H_δ _ _ rfl x).mp (hv.elim _ _)

namespace Row

variable {φ : Zrows I →+* F.A.End} (h : a.Row φ)

/-- Operator on the bridge associated to a QP-thin array. -/
def bridgeOp (hq : Thin q) (K) : a.bridge.Op a.bridge K 0 :=
  ((h.wand hq).carriesBridge (h.acts q).carries).op K

/-- Transfer H⁰ divisibility of a raw operator by a diagonal array
to the integral bridge. -/
lemma divide (g : a.Good K) {u} (hu : (F.slot K u).Nonneg)
    (ht : Surjective ((a.gate_goes.map K t).H 0))
    (hq : Thin q) (hq' : Factor q)
    {f} (w : a.Wand f) {v} (c : F.Carries F f v) (s : t + v ≤ u)
    (hdiv : ∀ x, ∃ y, (c.map K s).H 0 x = ((h.acts q).map K u).H 0 y) :
    ∀ x, ∃ y, ((w.carriesBridge c).map K s).H 0 x = ((h.bridgeOp hq K).diag u).H 0 y := by
  let b := (h.acts q).carries
  have t' : u + 0 ≤ u := (add_zero u).le
  refine pull (a.prior_goes.map K t) (j := a.prior_goes.map K u) (a.gate_goes.map K u)
    hu (g.piece_inj (g.cloud _) u) ht hdiv ?_
    (w.prior_slot c s) ((h.wand hq).prior_slot b t')
    (w.gate_slot c s) ((h.wand hq).gate_slot b t')
  intro y x e
  apply (h.toOK.ball_top y).mp
  apply h.reflect_slot hq' topCut_ge
  exact (h.toOK.ball_top _).mpr ⟨x,e⟩

end Row

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
