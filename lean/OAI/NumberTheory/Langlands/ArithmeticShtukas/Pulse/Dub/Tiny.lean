module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Dynamic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Harvest
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Small bars
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}


/-- Short, then young after length. -/
def small : Filter Bar where
  sets := {s | ∃ d > 0, ∀ l : ℝ, 0 < l → l < d → ∃ a > 0, ∀ b : Bar,
    b.len = l → b.age < a → b ∈ s}
  univ_sets := ⟨1,zero_lt_one,fun _ _ _ => ⟨1,zero_lt_one,by simp⟩⟩
  sets_of_superset := by
    rintro _ _ ⟨d,p,h⟩ f
    refine ⟨d,p,fun l hp hs => ?_⟩
    obtain ⟨a,q,k⟩ := h l hp hs
    exact ⟨a,q,fun b m n => f (k b m n)⟩
  inter_sets := by
    rintro _ _ ⟨d,p,h⟩ ⟨d',p',h'⟩
    refine ⟨_,lt_min p p',fun l hp hs => ?_⟩
    obtain ⟨a,q,k⟩ := h l hp (lt_min_iff.mp hs).1
    obtain ⟨a',q',k'⟩ := h' l hp (lt_min_iff.mp hs).2
    exact ⟨_,lt_min q q',fun b m n => ⟨k b m (lt_min_iff.mp n).1,k' b m (lt_min_iff.mp n).2⟩⟩

namespace Bar

instance : small.NeBot := by
  refine ⟨fun eq => ?_⟩
  obtain ⟨d,p,h⟩ : ∅ ∈ small := by simp [eq]
  obtain ⟨l,lp,ls⟩ := exists_between p
  obtain ⟨a,q,k⟩ := h l lp ls
  obtain ⟨z,zp,zs⟩ := exists_between q
  exact k ⟨l,z,lp,zp⟩ rfl zs

lemma length : Tendsto len small (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a p => Eventually.of_forall fun b => p.trans b.span,fun a p => ?_⟩
  exact ⟨a,p,fun _ _ h => ⟨1,zero_lt_one,fun b eq _ => eq.trans_lt h⟩⟩

lemma young : Tendsto age small (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a p => Eventually.of_forall fun b => p.trans b.thick,fun a p => ?_⟩
  exact ⟨1,zero_lt_one,fun _ _ _ => ⟨a,p,fun _ _ s => s⟩⟩

lemma massless (E : GField) : Tendsto (fun b : Bar => b.mass E) small (𝓝 0) := by
  simpa [mass] using (young.mul length).div_const (voices E)

def widen (b : Bar) : Bar :=
  ⟨2*b.len,3*b.age,mul_pos (by norm_num) b.span,mul_pos (by norm_num) b.thick⟩

lemma wide_mass (b : Bar) (E : GField) : b.widen.mass E = 6*b.mass E := by
  dsimp [mass,widen]; ring

lemma wide : Tendsto widen small small := by
  rintro s ⟨d,p,h⟩
  change widen ⁻¹' s ∈ small
  refine ⟨d/2,half_pos p,fun l lp ls => ?_⟩
  obtain ⟨a,q,k⟩ := h (2*l) (by positivity) (by linarith)
  refine ⟨a/3,by positivity,fun b eq sm => k b.widen ?_ ?_⟩
  · simp [widen,eq]
  · dsimp [widen]; linarith

end Bar

open _root_.MeasureTheory
variable {Ω : Type} [MeasureSpace Ω]

namespace Loop

/-- Contacts with pulse echo both from the high and low band. -/
structure Reverb (L : Loop B Ω) (E : GField) (ε α : ℝ) (b : Bar) (x : ℝ) : Prop where
  up : ∀ r, ∀ᶠ y in atTop, Harvest (fun v : FinPlace E => fun d =>
      Contact v 1 b x 1 b.widen y 1 d ∧ L.Heard ε r x y v d) (α * exp y)
  down : ∀ᶠ c in small, ∀ r, ∀ᶠ y in atTop, Harvest (fun v : FinPlace E => fun d =>
      Contact v (-1) c y 1 b x 1 d ∧ L.Heard ε r y x v d) (α * exp y)

variable [B.Regular] {L : Loop B Ω}

private lemma trim {P Q : FinPlace E → ℝ → Prop} {a η : ℝ}
    (g : Harvest P (a+η))
    (h : ∀ (s : Finset (FinPlace E)) (d : FinPlace E → ℝ),
      (∀ v ∈ s, 0 < d v ∧ P v (d v) ∧ ¬ Q v (d v)) →
      ∑ v ∈ s, (pl B v).weight * d v ≤ η) :
    Harvest (fun v d => P v d ∧ Q v d) a := by
  classical
  obtain ⟨s,d,k,t⟩ := g
  refine ⟨s.filter (fun v => Q v (d v)),d,fun v hv => ?_,?_⟩
  · obtain ⟨m,l⟩ := Finset.mem_filter.mp hv
    exact ⟨(k v m).1,(k v m).2,l⟩
  have b := h (s.filter (fun v => ¬ Q v (d v))) d (by
    intro v hv
    obtain ⟨m,l⟩ := Finset.mem_filter.mp hv
    exact ⟨(k v m).1,(k v m).2,l⟩)
  have eq (v : FinPlace E) : (pl B v).weight = weight v := Base.Regular.weight _ _
  simp only [eq] at b
  rw [← Finset.sum_filter_add_sum_filter_not s (fun v => Q v (d v))] at t
  linarith only [t,b]

omit [B.Regular] in
private lemma probe_up {x y δ d : ℝ} {v : FinPlace E} {b : Bar}
    (g : Contact v 1 b x 1 b.widen y 1 d)
    (s : b.widen.len ≤ δ) (a : b.widen.age ≤ δ) (p : 0 < d) :
    Probe δ x y v d := by
  refine ⟨g.ordinary,by simpa using g.frob.symm,?_,p,g.width.trans ?_⟩
  · have l := g.left
    have r := g.right
    push_cast at *
    rw [abs_le]
    constructor <;> linarith [b.span]
  · have vp := logPrime_pos v.p
    push_cast
    rw [one_mul,min_eq_left (one_le_exp_iff.mpr vp.le),mul_one]
    gcongr
    linarith [b.thick]

omit [B.Regular] in
private lemma probe_down {x y δ d : ℝ} {v : FinPlace E} {b c : Bar}
    (g : Contact v (-1) c y 1 b x 1 d)
    (s : b.len ≤ δ) (a : b.age * exp b.len ≤ δ) (p : 0 < d) :
    Probe δ x y v d := by
  have l := g.left
  have r := g.right
  push_cast at l r
  have le : y + -logPrime v.p ≤ x + b.len := by linarith [c.span]
  refine ⟨g.ordinary,by simpa using g.frob.symm,?_,p,g.width.trans ?_⟩
  · rw [abs_le]; constructor <;> linarith
  have vp := logPrime_pos v.p
  push_cast
  rw [neg_one_mul,min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr vp.le)),
      mul_right_comm, mul_assoc _ (exp y), ← exp_add]
  apply mul_le_mul_of_nonneg_right _ vp.le
  apply le_trans _ (mul_le_mul_of_nonneg_right a (exp_pos x).le)
  rw [mul_assoc,mul_comm (exp b.len), ← exp_add]
  have := b.thick
  gcongr
  linarith [c.thick]

lemma reverb [Source E] (u : L.Dynamic E) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ b in small, ∀ᶠ x in atBot, ∀ α < b.mass E, L.Reverb E ε α b x := by
  obtain ⟨δ,p,h⟩ := u.echo ε hp
  have a : Tendsto (fun b => b.age * exp b.len) small (𝓝 0) := by
    simpa using Bar.young.mul Bar.length.rexp
  filter_upwards [Bar.length (ge_mem_nhds p), Bar.wide (Bar.length (ge_mem_nhds p)),
    a (ge_mem_nhds p), Bar.wide (Bar.young (ge_mem_nhds p))]
    with b short short' thin thin'
  filter_upwards [h] with x budget
  intro α lt
  obtain ⟨k,lo,hi⟩ := exists_between lt
  constructor
  · intro r
    obtain ⟨K,z⟩ := contacts_up b b.widen (1 : E.G) 1
    filter_upwards [budget r _ (sub_pos.mpr lo),eventually_ge_atTop (K+x)] with y f g
    apply trim (B := B) (η := (k-α)*exp y)
    · apply (z (by linarith only [g])).mono
      have eq : yield E b b.widen = b.mass E := by dsimp [yield,Bar.widen,Bar.mass]; ring
      rw [eq]
      linarith only [mul_lt_mul_of_pos_right hi (exp_pos y)]
    intro s d l
    refine f s d fun v m => ?_
    obtain ⟨p,t,n⟩ := l v m
    exact ⟨probe_up t short' thin' p,fun w => n w.1⟩
  · have lim : Tendsto (fun c => yield E c b) small (𝓝 (b.mass E)) := by
      simpa [yield,Bar.mass] using (((tendsto_const_nhds (x := b.age)).mul
        ((tendsto_const_nhds (x := b.len)).sub Bar.length)).sub
        (Bar.young.mul (tendsto_const_nhds (x := b.len)))).div_const (voices E)
    filter_upwards [lim.eventually (le_mem_nhds hi)] with c le
    intro r
    obtain ⟨K,z⟩ := contacts_down c b (1 : E.G) 1
    filter_upwards [budget r _ (sub_pos.mpr lo),eventually_ge_atTop (K+x)] with y f g
    apply trim (B := B) (η := (k-α)*exp y)
    · apply (z (by linarith only [g])).mono
      change k ≤ yield E c b at le
      linarith only [mul_le_mul_of_nonneg_right le (exp_pos y).le]
    intro s d l
    refine f s d fun v m => ?_
    obtain ⟨p,t,n⟩ := l v m
    exact ⟨probe_down t short thin p,fun w => n w.2⟩

end Loop
end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
