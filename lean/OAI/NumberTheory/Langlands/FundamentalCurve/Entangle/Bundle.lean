module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.JoinAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Probes.Pieces
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Probes.ProbeDensity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models

/-! Decomposing an integer probe family into degrees. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {ι : Type} [Fintype ι]
  {a b : Chart L ι} {D : (ι → ℤ) → Degree L}
  {κ : Fin 2 → ℝ} {e : Form (Test ι)}
variable {I K : Type} [Fintype I] [Fintype K]

open Chart

theorem bonusDeg_apply (u : K → L) (s : K → ℝ≥0) (x) :
    bonusDeg u s x = bill u (fun k => s k) x := by
  simp [bonusDeg,Degree.sum_apply,bill,Models.coe_sum,mul_comm]

theorem Models.add_bonus {p : L → Prop} {d : L → ℝ} {A : Degree L}
    (h : Models p d A) (u : K → L) (s : K → ℝ≥0) :
    Models p (d + bill u (fun k => s k)) (A + bonusDeg u s) :=
  h.add fun _ _ => bonusDeg_apply ..

theorem sum_bonus (u : K → L) (F : I → Degree L) (s : K → I → ℝ≥0) :
    ∑ i, (F i + bonusDeg u (fun k => s k i)) =
      (∑ i, F i) + bonusDeg u (fun k => ∑ i, s k i) := by
  rw [Finset.sum_add_distrib]
  unfold bonusDeg
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm (f := fun i k => s k i • Degree.cut (u k))]

namespace Join

/-- Splitting the probes of a pd test. -/
structure Bundle (a b : Chart L ι) (D : (ι → ℤ) → Degree L)
    (X : Probes ι I) where
  pd : X.test ∈ interior (tests ι)
  A : Degree L
  model : Models a.reg (a.d X.test) A
  z : I → ι → ℤ
  coord : ∀ i, X.foot i = fun k => (z i k : ℝ)
  full : ∀ v, (∀ i, D (z i) v ≠ ⊥) → b.reg v

private def arrange (q : K → ι → ℤ) : Probes ι K :=
  ⟨fun _ => 1, fun k i => q k i⟩

lemma deck (h : Pairing a b D κ e) :
    ∃ n, ∃ Z : Probes ι (Fin n), Z.Integral ∧
      ∀ {I} [Fintype I] (X : Probes ι I), X.Carries Z →
      X.test ∈ interior (tests ι) → Nonempty (Bundle a b D X) := by
  obtain ⟨n,q,hq⟩ := h.deck
  refine ⟨n,arrange q,fun k => ⟨q k,rfl⟩,?_⟩
  intro I _ X hX hp
  have ht (i) : ∃ z : ι → ℤ, X.foot i = fun k => (z k : ℝ) := by
    by_cases hi : X.block i = 1
    · simpa only [Probes.foot,hi,ite_true] using hX.integral i
    · exact ⟨0,by ext; simp [Probes.foot,hi]⟩
  choose z hz using ht
  obtain ⟨A,hA⟩ := h.closedA _ hp
  refine ⟨hp,A,hA,z,hz,fun v hv => hq v (fun k => ?_)⟩
  obtain ⟨i,hi,he⟩ := hX.contains k
  have ez := hz i
  change X.block i = 1 at hi
  rw [Probes.foot, ite_eq_left hi,he] at ez
  have eq : q k = z i := by
    funext j
    exact Int.cast_injective (α:=ℝ) (congrFun ez j)
  rw [eq]
  exact hv i

namespace Bundle

variable {X : Probes ι I} (f : Bundle a b D X) (h : Pairing a b D κ e)

def part : Option I → Degree L
  | none => f.A
  | some i => D (f.z i)

def B := ∑ i, D (f.z i)

def total := ∑ i, f.part i

omit [CutOK L] in
lemma total_eq : f.total = f.A + f.B := by rw [total,Fintype.sum_option]; rfl

omit [CutOK L] in
lemma probe (i) : X.piece (some i) = probeB (f.z i) := by
  rw [Probes.piece,f.coord]; rfl

include h

lemma modelB : Models b.reg (b.d X.test) f.B where
  on {x} hx := by
    rw [B,Degree.sum_apply,d,←X.piece_sum,map_sum,Fintype.sum_option]
    have hz : b.deg x (X.piece none) = 0 := h.only.zero (by decide) hx _
    simp [hz,Models.coe_sum,f.probe,h.on _ x hx]
  off {x} hx := by
    classical
    have hf := mt (f.full x) hx
    push Not at hf
    obtain ⟨i,hi⟩ := hf
    rw [B,←Finset.add_sum_erase _ _ (Finset.mem_univ i),Degree.add_apply,hi]
    simp

lemma modelTotal :
    Models (a.plus b).reg ((a.plus b).d X.test) f.total where
  on hx := by
    rw [f.total_eq,Degree.add_apply, f.model.on hx.1, (f.modelB h).on hx.2,
      ←EReal.coe_add]
    rfl
  off {x} hx := by
    rw [f.total_eq,Degree.add_apply]
    by_cases ha : a.reg x
    · have hb : ¬ b.reg x := fun hb => hx ⟨ha,hb⟩
      rw [(f.modelB h).off hb]; simp
    · rw [f.model.off ha]; simp

lemma modelHead :
    Models a.reg (a.d X.head.test) f.A := by
  rw [X.head_test]
  exact f.model.congr fun _ hx => (h.onlyA _ hx _).symm

lemma d_head {x} (hx : (a.plus b).reg x) :
    (a.plus b).d (X.piece none) x = a.d X.head.test x := by
  rw [X.head_test,d,d,Probes.piece,plus_deg_zero h.onlyA h.only hx,h.onlyA _ hx.1]

lemma d_foot {x} (hx : (a.plus b).reg x) (i) :
    (a.plus b).d (X.piece (some i)) x = b.d (probeB (f.z i)) x := by
  rw [d,d,f.probe,probeB,←focus_probe,plus_deg_one h.onlyA h.only hx,h.only _ hx.2]

lemma part_on (i) {x} (hx : (a.plus b).reg x) :
    f.part i x = (a.plus b).d (X.piece i) x := by
  cases i with
  | none => rw [d_head h hx]; exact (f.modelHead h).on hx.1
  | some i => rw [f.d_foot h hx]; exact h.on _ _ hx.2

variable {J : Type} [Fintype J] {Y : Probes ι J} (g : Bundle a b D Y)
    {u : K → L} (r : K → Lor (I × J))
    (s : K → Option I → ℝ≥0) (t : K → Option J → ℝ≥0)

lemma costB (hu : ∀ k, (a.plus b).reg (u k)) (i j) :
    X.cost Y (a.plus b) κ e u r s t (some i) (some j) =
      e (probeB (f.z i)) (probeB (g.z j)) +
      sideCost u (b.d (probeB (f.z i))) (fun k => s k (some i))
        (b.d (probeB (g.z j))) (fun k => t k (some j)) -
      tailCost u (b.d (mixedB κ (f.z i) (g.z j)))
        (fun k => X.footTail Y (r k) i j) := by
  rw [Probes.cost,sideCost_congr _ _ _
      (fun k => f.d_foot h (hu k) i) (fun k => g.d_foot h (hu k) j),
    f.probe,g.probe]
  refine congrArg (_ - ·) (tailCost_congr _ _ fun k => ?_)
  rw [f.coord,g.coord]
  have he : focus 1 (mixedB κ (f.z i) (g.z j)) = mixedB κ (f.z i) (g.z j) := by
    simp [mixedB]
  change (a.plus b).deg _ (mixedB _ _ _) = _
  rw [←he,plus_deg_one h.onlyA h.only (hu k),he]
  rfl

lemma costA (hu : ∀ k, (a.plus b).reg (u k))
    {κ' : Fin 2 → ℝ} {e' : Form (Test ι)}
    (he : e (focus 0 X.test) (focus 0 Y.test) ≤ e' (focus 0 X.test) (focus 0 Y.test))
    (hk : κ 0 = κ' 0) :
    X.cost Y (a.plus b) κ e u r s t none none ≤
      ((a.packet κ' e' X.head Y.head).charge u
        (fun k => X.headRate Y (r k) (s k) (t k))).e := by
  rw [Packet.charge_cost, Probes.cost,
    sideCost_congr _ _ _
      (fun k => d_head (X:=X) h (hu k)) (fun k => d_head (X:=Y) h (hu k)),
    Probes.deduction]
  refine sub_le_sub (add_le_add ?_ le_rfl)
    (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  · simpa only [packet,Probes.head_test,Probes.piece] using he
  · symm
    refine tailCost_congr _ _ fun i => ?_
    change (a.plus b).deg (u i) (X.head.z Y.head κ k) =
      a.deg (u i) (X.head.z Y.head κ' k)
    rw [←X.focus_head_z Y κ k,plus_deg_zero h.onlyA h.only (hu i),
      X.head_z_congr Y _ _ hk]

end Bundle
end Join
