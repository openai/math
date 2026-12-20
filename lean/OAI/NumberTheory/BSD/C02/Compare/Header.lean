module

public import OAI.NumberTheory.BSD.C02.Compare.Pluck
public import OAI.NumberTheory.BSD.C02.RackFormat

/-!
# The finite prize

A header takes an arbitrary family of lanes and assembles them via a
rack and the permutation marking. Bounds on the prize and
antitonicity along motions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal
open HeckeWeil.T Wisp
open scoped Classical

variable {K : Type} [Field K] {c : Tariff K}
variable {D : Catalog Arena2}

/-- Data of a pluck, before pricing and assembling. -/
structure Tone (K : Type) (S : Slot) where
  line : Signal K S
  base : Wisp K

namespace Tone

variable {A S : Slot}

def rent (x : Tone K S) (P : Price Arena2 c) : ℝ :=
  x.base.real P

structure Good (P : Price Arena2 c) (x : Tone K S) (b : ℝ) : Prop where
  live : x.base.Live
  near : Near P b x.line (x.base.inflate _ * record K 0 S)

theorem Good.coe [Dry c] {P : Price Arena2 c} {x : Tone K S} {b}
    (h : Good P x b) : x.base.cost P = ↑(x.rent P) :=
  (h.live.coe P).symm

structure Motion (P : Price Arena2 c) (x : ℝ → Tone K S) (b : ℝ) : Prop where
  good : ∀ d : ℝ, 0 < d → Good P (x d) b
  line : Deform (fun d => (x d).line)
  rent : Straight (fun d => (x d).rent P)

def struck (x : Signal K A) (b : Comb K (A*S)) : Tone K S :=
  ⟨x.pluck b, x.cap⟩

theorem good_struck [Dry c] (P : Price Arena2 c)
    {b : Comb K (A*S)} (hb : Mild c b) {B : ℝ} (h : ∀ i, |b.score i| ≤ B)
    {x : Signal K A} (hx : x.cap.Live) :
    Good P (struck x b) B :=
  ⟨hx, near_pluck P hb h x⟩

end Tone

/-- Rack outputs. -/
def outs (R : Rack D) (K : Type) [Field K] : Signal K R :=
  ∏ j, (record K (D.site (R.kind j)) (D.alphabet (R.kind j))).pull (fun r => R.decode r j)

def mass (R : Rack D) : ℝ :=
  ∑ j, ‖D.site (R.kind j)‖ * Real.log (Fintype.card (D.alphabet (R.kind j)))

theorem cost_outs (P : Price Arena2 c) [Dry c] (R : Rack D) :
    (cap (A := R.slot) (outs R K)).cost P = ↑(mass R) := by
  rw [outs, cap_pi (f := fun j r => R.decode r j) R.decode.bijective,
    cost_prod, mass, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun _ _ => cost_cap_record ..

theorem bound_outs [Dry c] {P : Price Arena2 c} (R : Rack D)
    {x : Tone K R.slot} {b} (hx : x.Good P b) :
    let y := (x.line * outs R K).trace
    y.Live ∧ |y.real P - x.rent P| ≤ b + |mass R| := by
  have eq : (x.base.inflate _ * record K 0 R.slot * outs R K).trace.cost P =
      ↑(x.rent P + mass R) := by
    rw [mul_assoc, trace_inflate_mul, cost_mul, hx.coe, mul_comm, ← cap, cost_outs, WithBot.coe_add]
  obtain ⟨live,h⟩ := (hx.near.mul_right _).bound eq
  refine ⟨live, ?_⟩
  rw [← sub_sub] at h
  exact le_trans (abs_sub_le _ (x.rent P + mass R) _) (add_le_add (by rwa [← sub_sub]) (by simp))

variable {ι : Type}

/-- Pack lanes `i`, each producing `S i` signals, into one rack. -/
structure Header (S : ι → Slot) where
  book : Catalog Arena2
  rack : Rack book
  get : (i : ι) → rack → S i
  pack : Function.Bijective (fun r i => get i r)
  a : ℝ
  pos : 0 < a

namespace Header
variable {S : ι → Slot} (h : Header S)

abbrev tag : Slot := .of h.rack.Aut
abbrev alphabet : Slot := h.tag * h.rack.slot

def scramble (u : h.alphabet) : h.rack :=
  u.1.perm.symm u.2

def route (i : ι) : h.alphabet → S i :=
  h.get i ∘ h.scramble

theorem bijective :
    Function.Bijective (fun u : h.alphabet => (u.1, fun i => h.route i u)) := by
  constructor
  · rintro ⟨e,r⟩ ⟨e',r'⟩ w
    obtain ⟨he,hr⟩ := Prod.mk.inj w
    change e = e' at he
    subst e'
    obtain rfl : r = r' := e.perm.symm.injective (h.pack.injective hr)
    rfl
  · rintro ⟨e,s⟩
    obtain ⟨r,rfl⟩ := h.pack.surjective s
    exact ⟨(e,e.perm r), by simp [route, scramble]⟩

def display (K : Type) [Field K] : Signal K h.alphabet :=
  (record K (wall h.a) h.tag).pull Prod.fst * (outs h.rack K).pull Prod.snd

def shell (K : Type) [Field K] : Signal K h.alphabet :=
  (record K 0 h.tag).pull Prod.fst * h.display K

def tagFee : ℝ :=
  h.a * Real.log (Fintype.card h.rack.Aut)

def mass : ℝ :=
  h.tagFee + Rehearsal.mass h.rack

variable [Fintype ι]

def play (x : ∀ i, Signal K (S i)) : Signal K h.alphabet :=
  h.shell K * ∏ i, (x i).pull (h.route i)

def total (x : ∀ i, Tone K (S i)) : Wisp K :=
  (h.play (fun i => (x i).line)).trace

def prize (P : Price Arena2 c) (x : ∀ i, Tone K (S i)) : ℝ :=
  (h.total x).real P - ∑ i, (x i).rent P

theorem play_wire :
    h.play (fun i => record K 0 (S i)) = h.display K * record K 0 h.alphabet := by
  rw [play, shell, record_mark_pi (M := h.tag) h.bijective, ← mul_assoc (h.display K),
    mul_comm (h.display K)]

theorem play_default (y : ι → Wisp K) :
    (h.play (fun i => (y i).inflate _ * record K 0 (S i))).trace =
      (∏ i, y i) * (h.display K).cap := by
  rw [cap, ← play_wire, play, play]
  simp only [pull_mul, pull_inflate, Finset.prod_mul_distrib, ← inflate_prod]
  rw [mul_left_comm, trace_inflate_mul]

variable {P : Price Arena2 c} [Dry c]

omit [Fintype ι] in
theorem cost_display :
    (h.display K).cap.cost P = ↑h.mass := by
  rw [display, cap_pair (A := h.alphabet) (B := h.tag) (C := h.rack.slot) (f := Prod.fst) (g := Prod.snd)
    Function.bijective_id, cost_mul, cost_cap_record, cost_outs,
    wall.norm_map, Real.norm_eq_abs, abs_of_pos h.pos, mass, WithBot.coe_add, tagFee]

variable {b : ι → ℝ}

def limit (b : ι → ℝ) : ℝ := (∑ i, b i) + |h.mass|

theorem bound {x : ∀ i, Tone K (S i)} (hx : ∀ i, (x i).Good P (b i)) :
    (h.total x).Live ∧ |h.prize P x| ≤ h.limit b := by
  let v := ∑ i, (x i).rent P
  have eq : (h.play (fun i => (x i).base.inflate _ * record K 0 (S i))).trace.cost P =
      ↑(v + h.mass) := by
    rw [play_default, cost_mul, cost_display, WithBot.coe_add, cost_prod]
    simp only [(hx _).coe, WithBot.coe_sum, v]
  obtain ⟨live,g⟩ :=
    ((Near.prod (fun i => (hx i).near.pull (h.route i))).mul_left (h.shell K)).bound eq
  refine ⟨live, ?_⟩
  rw [prize, limit]
  exact le_trans (abs_sub_le _ (v + h.mass) _) (add_le_add g (by simp [v]))

theorem convex {x : ℝ → ∀ i, Tone K (S i)}
    (hx : ∀ i, Tone.Motion P (fun d => x d i) (b i)) :
    ConvexOn ℝ (Set.Ioi 0) (fun d => h.prize P (x d)) := by
  have ht : Deform (fun d => h.total (x d)) :=
    (Deform.mul (.const _) (.prod fun i => (hx i).line.pull (h.route i))).map _
  exact (ht.convex _).sub (Straight.sum fun i => (hx i).rent).concave

open Filter Topology

theorem anti_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {B} (hb : ∀ z, 0 < z → f z ≤ B) :
    AntitoneOn f (Set.Ioi 0) := by
  intro x hx y _ hxy
  have ht : Tendsto (fun b => (1-b) * f x + b * B) (𝓝[>] (0:ℝ)) (𝓝 (f x)) := by
    have h0 : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := 1)).sub h0 |>.mul_const (f x)).add (h0.mul_const B)
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 from one_pos)] with b h
  have hz : 0 < x + (y-x)/b :=
    add_pos_of_pos_of_nonneg hx (div_nonneg (sub_nonneg.mpr hxy) h.1.le)
  have g := hf.2 hx hz (sub_nonneg.mpr h.2) h.1.le (sub_add_cancel ..)
  rw [show (1-b) • x + b • (x + (y-x)/b) = y by
    simp only [smul_eq_mul]; rw [mul_add, mul_div_cancel₀ _ h.1.ne']; ring] at g
  exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb _ hz) h.1.le))

theorem antitone {x : ℝ → ∀ i, Tone K (S i)}
    (hx : ∀ i, Tone.Motion P (fun d => x d i) (b i)) :
    AntitoneOn (fun d => h.prize P (x d)) (Set.Ioi 0) :=
  anti_of_convex (h.convex hx) (fun d hd =>
    (le_abs_self _).trans (h.bound (fun i => (hx i).good d hd)).2)

end Header
end OAI.NumberTheory.BSD.C02.Rehearsal
