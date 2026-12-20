module

public import OAI.NumberTheory.BSD.C05.Energy.Limit.Ultra
public import OAI.NumberTheory.BSD.C11.B.Rinse
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Ultralimits of quaternion degrees

Defined via realification (at parameter β); the result is β-independent
whenever existent, by uniqueness at all PD quaternion tests, where we
have scalar relaxation. Use `QDegree.relax` for a β-free term.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open Filter Topology HeckeWeil.AR Paints QHerm
open scoped Matrix Matrix.Norms.Frobenius Quaternion

variable {κ : Type} [Fintype κ] {ι : Type*} {U : Ultrafilter ι}
    {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
    (R : RLim U 1 L K) (D : ∀ i, QDegree κ (L i)) (E : QDegree κ K)

namespace QDegree

structure Rec (a : ∀ i, L i) (x : K) : Prop where
  lim : R.lim a = x
  reg : E.reg x
  eventually_reg : ∀ᶠ i in (U : Filter ι), (D i).reg (a i)
  d : Tendsto (fun i => (D i).d (a i)) U (𝓝 (E.d x))

lemma rec_bot : Rec R D E ⊥ ⊥ :=
  ⟨R.lim_bot, E.reg_bot, .of_forall fun i => (D i).reg_bot, by simp⟩

def IsLimit (β : Set.Ioc (0:ℝ) 1) : Prop :=
  MatrixDegree.IsLimit R (fun i => (D i).real β) (E.real β)

def relax : QDegree κ K :=
  haveI : Nonempty (QDegree κ K) :=
    ⟨(0 : MatrixDegree (qPaint κ ⟨1,zero_lt_one,le_rfl⟩) K).undye⟩
  Classical.epsilon fun F => ∃ β, IsLimit R D F β

variable {R D E} {a b : ∀ i, L i} {x y : K} {β : Set.Ioc (0:ℝ) 1}
    {T : ι → QHerm κ} {X : QHerm κ}

namespace Rec

lemma real (h : Rec R D E a x) (β : Set.Ioc (0:ℝ) 1) :
    MatrixDegree.Rec R (fun i => (D i).real β) (E.real β) a x :=
  ⟨h.lim, h.reg, h.eventually_reg, tendsto_dye β h.d⟩

lemma of_real (h : MatrixDegree.Rec R (fun i => (D i).real β) (E.real β) a x) :
    Rec R D E a x :=
  ⟨h.lim, h.reg, h.eventually_reg, (tendsto_dye_iff β).mp h.d⟩

variable (h : Rec R D E a x)
include h

lemma len : Tendsto (fun i => len (a i)) U (𝓝 (len x)) := by
  simpa only [h.lim, Pi.one_apply, one_mul] using R.tendsto_len a

lemma scalar_moving (ht : Tendsto T U (𝓝 X)) (hp : ∀ i, 0 ≤ T i) (hx : 0 ≤ X) :
    R.Rec (fun i => (D i).scalar (T i) (hp i)) (E.scalar X hx) a := by
  unfold RLim.Rec
  rw [h.lim]
  exact ⟨h.eventually_reg, h.reg, by simpa using h.d.inner ht⟩

lemma scalar (hx : 0 ≤ X) :
    R.Rec (fun i => (D i).scalar X hx) (E.scalar X hx) a :=
  h.scalar_moving tendsto_const_nhds (fun _ => hx) hx

lemma probe_moving {v : ι → QCol κ} {z} (hv : Tendsto v U (𝓝 z)) :
    R.Rec (fun i => (D i).probe (v i)) (E.probe z) a :=
  h.scalar_moving ((continuous_rankOne.tendsto z).comp hv)
    (fun _ => rankOne_nonneg _) (rankOne_nonneg z)

lemma probe (z : QCol κ) :
    R.Rec (fun i => (D i).probe z) (E.probe z) a :=
  h.probe_moving tendsto_const_nhds

end Rec

namespace IsLimit

variable (h : IsLimit R D E β)
include h

lemma real : MatrixDegree.IsLimit R (fun i => (D i).real β) (E.real β) := h

lemma rec_top : Rec R D E ⊤ ⊤ :=
  .of_real h.real.rec_top

lemma recover (hx : E.reg x) : ∃ a, Rec R D E a x := by
  obtain ⟨a,ha⟩ := h.real.recover hx
  exact ⟨a, .of_real ha⟩

lemma recover_all (hx : E.reg x) : ∃ a, Rec R D E a x ∧ ∀ i, (D i).reg (a i) := by
  obtain ⟨a,ha,ra⟩ := h.real.recover_all hx
  exact ⟨a, .of_real ha, ra⟩

lemma sort (ha : Rec R D E a x) (hb : Rec R D E b y) (hxy : x ≤ y) :
    Rec R D E (a ⊓ b) x ∧ Rec R D E (a ⊔ b) y :=
  have p := h.real.sort (ha.real β) (hb.real β) hxy
  ⟨.of_real p.1, .of_real p.2⟩

lemma limit_lower {b : ι → QHerm κ} {B}
    (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i))
    (ht : Tendsto b U (𝓝 B))
    (hb : ∀ᶠ i in (U : Filter ι), b i ≤ (D i).d (a i)) :
    E.reg (R.lim a) ∧ B ≤ E.d (R.lim a) :=
  have p := h.real.limit_lower ha (tendsto_dye β ht) (hb.mono fun _ hz => dye_mono hz)
  ⟨p.1, dye_le_iff.mp p.2⟩

lemma limit {B} (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i))
    (ht : Tendsto (fun i => (D i).d (a i)) U (𝓝 B)) :
    E.reg (R.lim a) ∧ B ≤ E.d (R.lim a) :=
  h.limit_lower ha ht (.of_forall fun _ => le_rfl)

/-! ### Relaxation and uniqueness -/

lemma scalar_relax_moving (hx : X.PD) (ht : Tendsto T U (𝓝 X)) (hp : ∀ i, 0 ≤ T i) :
    R.Relax (fun i => (D i).scalar (T i) (hp i)) (E.scalar X hx.nonneg) := by
  simpa only [fun i => (D i).view_real_rinse β (hp i), E.view_real_rinse β hx.nonneg] using
    h.real.view_relax_moving (rinse_pd β hx) (tendsto_rinse β ht)

lemma scalar_relax (hx : X.PD) :
    R.Relax (fun i => (D i).scalar X hx.nonneg) (E.scalar X hx.nonneg) :=
  h.scalar_relax_moving hx tendsto_const_nhds _

lemma closed : E.Closed :=
  closed_iff_scalar.mpr fun _ hx => (h.scalar_relax hx).closed

lemma rec_of_scalar_moving (hx : X.PD) (ht : Tendsto T U (𝓝 X)) (hp : ∀ i, 0 ≤ T i)
    (ha : R.Rec (fun i => (D i).scalar (T i) (hp i)) (E.scalar X hx.nonneg) a) :
    Rec R D E a (R.lim a) := by
  apply Rec.of_real
  apply h.real.rec_of_view_moving (rinse_pd β hx) (tendsto_rinse β ht)
  simpa only [fun i => (D i).view_real_rinse β (hp i), E.view_real_rinse β hx.nonneg]

lemma rec_of_scalar (hx : X.PD)
    (ha : R.Rec (fun i => (D i).scalar X hx.nonneg) (E.scalar X hx.nonneg) a) :
    Rec R D E a (R.lim a) :=
  h.rec_of_scalar_moving hx tendsto_const_nhds (fun _ => hx.nonneg) ha

lemma eq_of_relax {F : QDegree κ K}
    (g : ∀ X : QHerm κ, ∀ hx : X.PD,
      R.Relax (fun i => (D i).scalar X hx.nonneg) (F.scalar X hx.nonneg)) :
    E = F := by
  apply real_injective β
  apply h.real.eq_of_relax
  intro Y hy
  simpa only [view_real _ hy.nonneg] using g _ (wash_pd hy)

lemma unique {F : QDegree κ K} {β'} (g : IsLimit R D F β') : E = F :=
  h.eq_of_relax fun _ hx => g.scalar_relax hx

lemma relax_eq : relax R D = E := by
  obtain ⟨β',g⟩ : ∃ β', IsLimit R D (relax R D) β' :=
    Classical.epsilon_spec (p := fun F => ∃ β, IsLimit R D F β) ⟨E, β, h⟩
  exact g.unique h

/-! ### Call and energy convergence -/

variable {s : ι → ℝ} {t : ℝ} {v : ι → QCol κ} {z : QCol κ}

lemma tendsto_callBetween_scalar (ha : Rec R D E a x) (hb : Rec R D E b y)
    (hab : ∀ᶠ i in (U : Filter ι), a i ≤ b i)
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ i, 0 ≤ T i) (hx : 0 ≤ X)
    (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).scalar (T i) (hp i)).callBetween (a i) (b i) (s i)) U
      (𝓝 ((E.scalar X hx).callBetween x y t)) := by
  simpa only [fun i => (D i).view_real_rinse β (hp i), view_real_rinse _ β hx] using
    h.real.tendsto_callBetween (ha.real β) (hb.real β) hab (tendsto_rinse β ht)
      (.of_forall fun i => rinse_nonneg β (hp i)) hs

lemma tendsto_callBetween_probe (ha : Rec R D E a x) (hb : Rec R D E b y)
    (hab : ∀ᶠ i in (U : Filter ι), a i ≤ b i)
    (hv : Tendsto v U (𝓝 z)) (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).probe (v i)).callBetween (a i) (b i) (s i)) U
      (𝓝 ((E.probe z).callBetween x y t)) :=
  h.tendsto_callBetween_scalar ha hb hab ((continuous_rankOne.tendsto z).comp hv)
    (fun _ => rankOne_nonneg _) (rankOne_nonneg z) hs

lemma tendsto_putBetween_scalar (ha : Rec R D E a x) (hb : Rec R D E b y)
    (hab : ∀ᶠ i in (U : Filter ι), a i ≤ b i)
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ i, 0 ≤ T i) (hx : 0 ≤ X)
    (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).scalar (T i) (hp i)).putBetween (a i) (b i) (s i)) U
      (𝓝 ((E.scalar X hx).putBetween x y t)) := by
  simpa only [fun i => (D i).view_real_rinse β (hp i), view_real_rinse _ β hx] using
    h.real.tendsto_putBetween (ha.real β) (hb.real β) hab (tendsto_rinse β ht)
      (.of_forall fun i => rinse_nonneg β (hp i)) hs

lemma tendsto_putBetween_probe (ha : Rec R D E a x) (hb : Rec R D E b y)
    (hab : ∀ᶠ i in (U : Filter ι), a i ≤ b i)
    (hv : Tendsto v U (𝓝 z)) (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).probe (v i)).putBetween (a i) (b i) (s i)) U
      (𝓝 ((E.probe z).putBetween x y t)) :=
  h.tendsto_putBetween_scalar ha hb hab ((continuous_rankOne.tendsto z).comp hv)
    (fun _ => rankOne_nonneg _) (rankOne_nonneg z) hs

lemma tendsto_call_scalar
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ i, 0 ≤ T i) (hx : 0 ≤ X)
    (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).scalar (T i) (hp i)).call (s i)) U
      (𝓝 ((E.scalar X hx).call t)) := by
  simpa only [fun i => (D i).view_real_rinse β (hp i), view_real_rinse _ β hx] using
    h.real.tendsto_call (tendsto_rinse β ht)
      (.of_forall fun i => rinse_nonneg β (hp i)) hs

lemma tendsto_call_probe
    (hv : Tendsto v U (𝓝 z)) (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).probe (v i)).call (s i)) U
      (𝓝 ((E.probe z).call t)) :=
  h.tendsto_call_scalar ((continuous_rankOne.tendsto z).comp hv)
    (fun _ => rankOne_nonneg _) (rankOne_nonneg z) hs

lemma tendsto_put_scalar
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ i, 0 ≤ T i) (hx : 0 ≤ X)
    (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).scalar (T i) (hp i)).put (s i)) U
      (𝓝 ((E.scalar X hx).put t)) := by
  simpa only [fun i => (D i).view_real_rinse β (hp i), view_real_rinse _ β hx] using
    h.real.tendsto_put (tendsto_rinse β ht)
      (.of_forall fun i => rinse_nonneg β (hp i)) hs

lemma tendsto_put_probe
    (hv : Tendsto v U (𝓝 z)) (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).probe (v i)).put (s i)) U
      (𝓝 ((E.probe z).put t)) :=
  h.tendsto_put_scalar ((continuous_rankOne.tendsto z).comp hv)
    (fun _ => rankOne_nonneg _) (rankOne_nonneg z) hs

lemma drift_energy_scalar
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ i, 0 ≤ T i) (hx : 0 ≤ X) :
    Tendsto (fun i => ((D i).scalar (T i) (hp i)).energy - ((D i).scalar X hx).energy) U
      (𝓝 0) := by
  simpa only [fun i => (D i).view_real_rinse β (hp i), view_real_rinse _ β hx] using
    h.real.drift_energy (tendsto_rinse β ht)
      (.of_forall fun i => rinse_nonneg β (hp i))

lemma drift_energy_probe
    (hv : Tendsto v U (𝓝 z)) :
    Tendsto (fun i => ((D i).probe (v i)).energy - ((D i).probe z).energy) U
      (𝓝 0) :=
  h.drift_energy_scalar ((continuous_rankOne.tendsto z).comp hv)
    (fun _ => rankOne_nonneg _) (rankOne_nonneg z)

lemma finite_scalar (hx : 0 ≤ X) : (E.scalar X hx).Finite := by
  rw [← E.view_real_rinse β hx]
  exact h.real.finite_view (rinse_nonneg β hx)

lemma finite_probe (z : QCol κ) : (E.probe z).Finite :=
  h.finite_scalar (rankOne_nonneg z)

end IsLimit

lemma isLimit_relax (h : ∃ E, IsLimit R D E β) : IsLimit R D (relax R D) β := by
  obtain ⟨E,g⟩ := h
  rw [g.relax_eq]
  exact g

end QDegree

/-! ### Descend limits through undye -/

namespace Paints.MatrixDegree

variable {R D} {β : Set.Ioc (0:ℝ) 1} {F : MatrixDegree (qPaint κ β) K}

lemma RankLimit.real_undye (h : RankLimit R (fun i => (D i).real β) F) :
    F.undye.real β = F := by
  refine ext _ _ (fun _ => Iff.rfl) fun x hx => ?_
  obtain ⟨a,ha⟩ := h.recover hx
  have g := tendsto_dye β (tendsto_liftDye β ha.d)
  simp only [QDegree.d_real, liftDye_dye] at g
  exact tendsto_nhds_unique g ha.d

lemma IsLimit.undye (h : IsLimit R (fun i => (D i).real β) F) :
    QDegree.IsLimit R D F.undye β := by
  rw [QDegree.IsLimit, h.real_undye]
  exact h

lemma IsLimit.qrelax (h : IsLimit R (fun i => (D i).real β) F) :
    QDegree.IsLimit R D (QDegree.relax R D) β :=
  QDegree.isLimit_relax ⟨_, h.undye⟩

end Paints.MatrixDegree

end OAI.NumberTheory.BSD
