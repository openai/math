module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Carrier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutOpt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Twin comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat


variable {A : Arith} [Gigs A] {U V : Glass A} {m : Scale}

abbrev Seam (m : Scale) (U V : Glass A) := Frame m (U ⧓ V)

namespace Frame
variable (S : Seam m U V)

def cap (x : Series U) (y : Series V) := res S (fun n => x n ⊞ₑ y n)

def Lc (r : Series V) (x : Cut U) := S.cap (fun _ => x) r

def Rc (r : Series U) (y : Cut V) := S.cap r (fun _ => y)

/-- The seam projects onto the first factor with spectator (the
quotient of V by r). -/
structure LFill (r : Series V) : Prop where
  scale : m.Goes (fun n => cod (r n)) 1
  fill : cod (S.Lc r ⊥) = dim U

/-- Across the twin seam the cut corresponds to itself. -/
def Compatible (S : Seam m U U) (r : Series U) (x : Cut U) :=
  S.Lc r x = S.Rc r x

/-- Twin comparison: the two kernels agree. -/
structure Twin (S : Seam m U U) (r : Series U) : Prop where
  left : S.LFill r
  cheap : Cheap m r
  bot : S.Compatible r ⊥

lemma cap_mono {x x' : Series U} {y y' : Series V}
    (h : ∀ᶠ n in ultra, x n ≤ x' n ∧ y n ≤ y' n) :
    S.cap x y ≤ S.cap x' y' :=
  S.mono (h.mono fun _ h => plus_mono h.1 h.2)

lemma cap_dr (x : Series U) (y : Series V) (a : Series U) (b : Series V) :
    m.Goes (fun n => dirDist (S.d n ⊓ (x n ⊞ₑ y n)) (a n ⊞ₑ b n))
      (dirDist (S.cap x y) (S.cap a b)) :=
  S.dr _ _

lemma cap_cod (x : Series U) (y : Series V) :
    m.Goes (fun n => dirDist (S.d n) (x n ⊞ₑ y n))
      (cod (S.cap x y)) :=
  S.cod_res _

@[simp] theorem Lc_top (r : Series V) : S.Lc r ⊤ = ⊤ := by simp [Lc,cap,res_top]

theorem Lc_inf (r : Series V) (x y : Cut U) :
    S.Lc r (x ⊓ y) = S.Lc r x ⊓ S.Lc r y := by
  simp only [Lc,cap,inf_plus,res_inf]

theorem Rc_inf (r : Series U) (x y : Cut V) :
    S.Rc r (x ⊓ y) = S.Rc r x ⊓ S.Rc r y := by
  simp only [Rc,cap,plus_inf,res_inf]

theorem Lc_mono (r : Series V) {x y : Cut U} (h : x ≤ y) :
    S.Lc r x ≤ S.Lc r y :=
  S.cap_mono (Eventually.of_forall fun _ => ⟨h, le_rfl⟩)

lemma fill_of {k : Series V}
    (unit : m.Goes (fun n => cod (k n)) 1)
    (h : m.Goes (fun n => cod (S.d n ⊔ ⊥ ⊞ₑ k n)) 0) :
    S.LFill k := by
  refine ⟨unit,(S.cap_cod _ _).eq ?_⟩
  simp only [dirDist_cod,cod_plus,cod_bot]
  simpa using (unit.const_mul (dim U)).sub h

variable {S} {r : Series V}

namespace LFill
variable (h : S.LFill r)
include h

lemma dr_le (x y) : dirDist (S.Lc r x) (S.Lc r y) ≤ dirDist x y := by
  simpa only [mul_one,Lc] using (S.cap_dr (fun _ => x) r (fun _ => y) r).le
    (h.scale.const_mul (dirDist x y)) (Eventually.of_forall fun _ =>
      (dirDist_mono_left inf_le_right _).trans_eq (dirDist_plus_left ..))

lemma cod_eq (x) : cod (S.Lc r x) = cod x := by
  have g := h.dr_le x ⊥
  rw [dirDist_cod,sup_of_le_left (S.Lc_mono r bot_le),h.fill,
    dirDist_cod,cod_bot,sup_bot_eq,sub_le_sub_iff_left] at g
  exact (by simpa using h.dr_le ⊤ x : cod (S.Lc r x) ≤ cod x).antisymm g

def lens : Lens U (carrier S) where
  app := S.Lc r
  top := S.Lc_top r
  dr x y := by rw [dirDist_cod', ← Lc_inf,h.cod_eq,h.cod_eq,dirDist_cod']

lemma amp (cheap : Cheap m r) :
    ∃ P : Amp U (Gigs.limit A), ∃ d : Drop (carrier S) P.room,
      ∀ x, pre d (P.view x) = S.Lc r x := by
  simpa only [pre_refl,Lc,cap] using
    Gigs.cover S (reflDrop _) r cheap h.scale (by simp only [pre_refl]; exact h.fill)

end LFill
variable {S : Seam m U U} {r : Series U} {x y : Cut U}

theorem Compatible.inf (hx : S.Compatible r x) (hy : S.Compatible r y) :
    S.Compatible r (x ⊓ y) := by
  unfold Compatible at *
  rw [Lc_inf, Rc_inf, hx, hy]

namespace Twin
variable (h : S.Twin r)
include h

/-- Clear identification of two amplified copies, recognizing
compatibility as identification under the isomorphism. -/
lemma comparison :
    ∃ P Q : Amp U (Gigs.limit A), ∃ k : Drop P.room Q.room, IsIso k.emb ∧
      ∀ x, S.Compatible r x ↔ P.view x = Q.view.through k x := by
  obtain ⟨P,d,ed⟩ := h.left.amp h.cheap
  obtain ⟨Q,g,eg⟩ : ∃ Q : Amp U (Gigs.limit A), ∃ g : Drop (carrier S) Q.room,
      ∀ x, pre g (Q.view x) = S.Rc r x := by
    simpa only [← swap.eq_def,swap_plus,Rc,cap] using
      Gigs.cover S (swapDrop _ _) r h.cheap h.left.scale
        (by simp only [← swap.eq_def,swap_plus]
            change cod (S.Rc r ⊥) = _
            rw [← h.bot,h.left.fill])
  obtain ⟨k,hk,_,i⟩ := d.equate g
    (by rw [← P.full, ← Q.full,ed,eg]; exact h.bot)
  refine ⟨P,Q,k,i,fun x => ?_⟩
  rw [Compatible,← ed,← eg,← hk,pre_chain,pre_eq_pre,Lens.through_app]

lemma sup (hx : S.Compatible r x) (hy : S.Compatible r y) :
    S.Compatible r (x ⊔ y) := by
  obtain ⟨P,Q,k,_,e⟩ := h.comparison
  rw [e] at *
  rw [P.view.sup,hx,hy,Lens.sup]

lemma closed : IsClosed {x | S.Compatible r x} := by
  obtain ⟨P,Q,k,_,e⟩ := h.comparison
  simp_rw [e]
  exact isClosed_eq P.view.continuous (Lens.continuous _)

lemma iSup {ι : Type*} (f : ι → Cut U) (g : ∀ i, S.Compatible r (f i)) :
    S.Compatible r (⨆ i, f i) :=
  h.closed.mem_of_tendsto (tendsto_finset_sup f)
    (Eventually.of_forall fun _ =>
      Finset.sup_induction h.bot (fun _ hx _ => h.sup hx) (fun i _ => g i))

end Twin
end Frame

namespace Lens.Pure

open MeasureTheory

variable {B : Arith} {W : Glass B} {f : Lens U W} {x : Cut U}
omit [Gigs A]

private lemma wins (p : f.Pure) (hx : Ratl x) {y} {d : ℝ} (h : Wins ⊥ (pr x) d (pr y)) :
    Wins ⊥ (pr (f x)) d (pr (f y)) := by
  have hy : Ratl y := h.rational
  refine ⟨p.rat hy,bot_le,f.mono h.upper,?_⟩
  have g := congrFun (p.grade hx.band_top) d
  rw [f.top,put_top,put_top] at g
  change _ = Hcut _ d
  rw [g,Hcut,← h.value,cutChi,cutChi,← cod_pr,f.cod_eq,cod_pr y,
    neg_inj.mp (p.pay hy)]

private lemma winner_unique (hx : Ratl x) {s : ℝ} (na : sigma (layer x ⊤) {s} = 0)
    {y} (h : Wins ⊥ (pr x) (-s) y) :
    y = betweenGE ⊥ (pr x) s := by
  refine eq_of_le_of_size_le h.le_GE (le_trans ?_ (size_mono h.GT_le))
  have e : Set.Ici s \ {s} = Set.Ioi s := by ext; simp
  have r : (sigma (layer x ⊤)).real (Set.Ioi s) = (sigma (layer x ⊤)).real (Set.Ici s) := by
    rw [Measure.real,Measure.real,← e,measure_sdiff_null na]
  rw [hx.band_top.open_tail,hx.band_top.tail,sub_left_inj] at r
  exact r.ge

private lemma nonatoms (μ : Measure ℝ) [SFinite μ] (s : ℝ) :
    ∃ᶠ t in 𝓝[<] s, μ {t} = 0 := by
  intro no
  obtain ⟨a,ha,h⟩ := (nhdsLT_basis s).mem_iff.mp no
  have bad : (Set.Ioo a s).Countable :=
    (Measure.countable_meas_level_set_pos (μ := μ) measurable_id).mono fun _ ht =>
      pos_iff_ne_zero.mpr (h ht)
  have v := bad.measure_zero volume
  rw [Real.volume_Ioo] at v
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne' v

/-- Pure embedding preserves threshold cuts. At a nonatom
by uniqueness, elsewhere by one-sided limits. -/
lemma high_nat (p : f.Pure) (hx : Ratl x) (d : ℝ) :
    f (high x d) = high (f x) d := by
  let a (s : ℝ) := du U (betweenGE ⊥ (pr x) s)
  have u : Tendsto a (𝓝[<] (-d)) (𝓝 (high x d)) :=
    let b := hasRational_bot (pr x)
    b.tendsto_GE b.winsGE _
  refine tendsto_nhds_unique_of_frequently_eq ((f.continuous.tendsto _).comp u)
    (g := fun s => du W (betweenGE ⊥ (pr (f x)) s))
    (let b := hasRational_bot (pr (f x)); b.tendsto_GE b.winsGE _) ?_
  exact (nonatoms _ _).mono fun s na =>
    winner_unique (p.rat hx) na (p.wins hx (y := a s) ((hasRational_bot _).winsGE s))

end Lens.Pure

lemma Frame.Twin.high {S : Seam m U U} {r : Series U} (h : S.Twin r) {x}
    (hx : S.Compatible r x) (rx : Ratl x) (d : ℝ) :
    S.Compatible r (high x d) := by
  obtain ⟨P,Q,k,_,e⟩ := h.comparison
  rw [e] at hx ⊢
  rw [P.pure.high_nat rx,(Q.pure.through k).high_nat rx,hx]

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
