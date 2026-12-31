module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ruler
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Torque

/-!
# Transfer gauge on a submodule
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

open Filter

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}}
variable (T : Transfer src κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]

namespace Gauge
variable {P : ∀ i, ℝ → Set (V i)}

private theorem level (p : ℕ) :
    levelImage (T.hz V) ⊤ p = (T.hz V (Level p)).range := by
  rw [levelImage, Submodule.map_top]

theorem ruler (h : Gauge src P) (hc : Clean (T.hz V)) :
    Ruler (T.hz V) ⊤ (h.b T) where
  hz_mem _ _ _ := trivial
  le _ := le_top
  clip r := by
    ext v
    change T.Smudge P (max (max r 1) 1) v ↔ T.Smudge P (max r 1) v
    rw [max_assoc,max_self]
  small hr hs hd he := (h.ball T).small hr hs hd he
  reflect hd _ hr _ _ := (h.ball T).reflect hd hr
  cover hd v _ := by obtain ⟨y,k⟩ := (h.ball T).cover hd v; exact ⟨y,trivial,k⟩
  gap hp := by
    rw [level]
    exact (h.level_ker T hc hp).le.trans (h.ball T).tor_le
  sync hp hq := by
    rw [level,level]
    exact (h.level_ker T hc hp).le.trans (hc _ (den_Level hq))

theorem plumb (h : Gauge src P) (hc : Clean (T.hz V)) (hs : Short (T.hz V)) :
    Plumb (T.hz V) ⊤ (h.b T) where
  low hp := by rw [level]; exact (h.one_eq T hs).le.trans (hc _ (den_Level hp))
  high hp := by rw [level]; exact ((h.ball T).level_cover hs hp).ge

end Gauge

variable (A : ∀ i, Submodule (src i).R (V i))
variable (P : ∀ i, ℝ → Set (V i))

/-- The ambient predicate restricted. -/
def restricted (i : ℕ) (r : ℝ) : Set (A i) := Subtype.val ⁻¹' P i r

namespace Transfer

/-- Transfer of the inclusion. -/
def carry : T.Obj (fun i => A i) →ₗ[T.target.R] T.Obj V :=
  T.lin fun i => (A i).subtype

open Classical in
/-- Ambient b radius. Junk value unless the input gauge on A holds. -/
def lobe (r : HR) : Submodule T.target.R (T.Obj V) :=
  if h : Gauge src (restricted A P) then (h.b T r).map (T.carry A) else ⊥

theorem carry_range : LinearMap.range (T.carry A) = T.submodule A := by
  rw [carry, ← T.submodule_range]
  simp_rw [Submodule.range_subtype]

theorem carry_inj : Injective (T.carry A) := by
  rw [← LinearMap.ker_eq_bot,carry, ← T.submodule_ker]
  simp_rw [Submodule.ker_subtype]
  rw [T.submodule_bot]

theorem carry_mem (v) : T.carry A v ∈ T.submodule A := T.carry_range A ▸ ⟨v,rfl⟩

theorem carry_onto {v} (hv : v ∈ T.submodule A) : ∃ w, T.carry A w = v :=
  show v ∈ (T.carry A).range from (T.carry_range A).symm ▸ hv

lemma rep_carry (v) :
    ∀ᶠ ω in T.env, T.rep (T.carry A v) ω = T.rep v ω :=
  T.rep_lin (fun i => (A i).subtype) v

theorem carry_hz (a v) : T.carry A (T.hz _ a v) = T.hz V a (T.carry A v) := T.lin_hz _ _ _

theorem submodule_hz {v} (hv : v ∈ T.submodule A) (a) : T.hz V a v ∈ T.submodule A := by
  obtain ⟨v,rfl⟩ := T.carry_onto A hv
  rw [← T.carry_hz]; exact T.carry_mem A _

theorem lobe_le (r) : T.lobe A P r ≤ T.submodule A := by
  unfold lobe
  split
  · rintro _ ⟨v,-,rfl⟩; exact T.carry_mem A _
  · exact bot_le

variable {A P}

theorem carry_lobe (h : Gauge src (restricted A P)) {v r} :
    T.carry A v ∈ T.lobe A P r ↔ v ∈ h.b T r := by
  rw [lobe, dite_eq_left h]
  constructor
  · rintro ⟨w,hw,k⟩
    exact T.carry_inj A k ▸ hw
  · exact fun hv => ⟨v,hv,rfl⟩

theorem lobe_dial (h : Gauge src (restricted A P)) :
    Dial (T.hz V) (T.submodule A) (T.lobe A P)
      (T.hz _) ⊤ (h.b T) (fun v w => T.carry A w = v) where
  le := T.lobe_le A P
  right hv := by obtain ⟨v,k⟩ := T.carry_onto A hv; exact ⟨v,trivial,k⟩
  left _ := ⟨_,T.carry_mem A _,rfl⟩
  null e := e.symm.trans (map_zero _)
  sub h k := by rw [map_sub,h,k]
  hz_mem a _ hv := T.submodule_hz A hv a
  act a _ _ h := by rw [carry_hz,h]
  match_b e _ := by rw [← e]; exact T.carry_lobe h

theorem lobe_ruler (h : Gauge src (restricted A P)) (hc : Clean (T.hz fun i => A i)) :
    Ruler (T.hz V) (T.submodule A) (T.lobe A P) :=
  (T.lobe_dial h).ruler (h.ruler T hc)

theorem lobe_plumb (h : Gauge src (restricted A P)) (hc : Clean (T.hz fun i => A i))
    (hs : Short (T.hz fun i => A i)) :
    Plumb (T.hz V) (T.submodule A) (T.lobe A P) :=
  (T.lobe_dial h).plumb (h.plumb T hc hs)


theorem carry_low (A : ∀ i, Submodule (src i).R (V i)) (P : ∀ i, ℝ → Set (V i))
    {v r} : T.Low P r (T.carry A v) ↔ T.Low (restricted A P) r v := by
  have e (s : ℕ → ℝ) :
      T.carry A v ∈ T.set (fun i => P i (s i)) ↔ v ∈ T.set (fun i => restricted A P i (s i)) := by
    rw [T.mem_set,T.mem_set]
    exact eventually_congr ((T.rep_carry A v).mono fun ω hw => by rw [hw]; rfl)
  simp_rw [Low,e]

theorem lobe_mem (h : Gauge src (restricted A P)) {r v} (hr : 1 ≤ r) :
    v ∈ T.lobe A P r ↔ v ∈ T.submodule A ∧ T.Smudge P r v := by
  by_cases hv : v ∈ T.submodule A
  · rw [and_iff_right hv]
    obtain ⟨v,rfl⟩ := T.carry_onto A hv
    rw [T.carry_lobe h,h.mem_b hr]
    simp_rw [Smudge, ← carry_hz, carry_low]
  · exact iff_of_false (fun k => hv (T.lobe_le _ _ _ k)) (fun k => hv k.1)

variable {V' : ℕ → Type} [∀ i, AddCommGroup (V' i)] [∀ i, Module (src i).R (V' i)]
variable {A' : ∀ i, Submodule (src i).R (V' i)} {P' : ∀ i, ℝ → Set (V' i)}

theorem lobe_read (h : Gauge src (restricted A P)) (h' : Gauge src (restricted A' P'))
    {x : T.Obj V} {z : T.Obj V'} (hz : z ∈ T.submodule A')
    {l : ℕ → ℝ} (hl : ∀ᶠ i in uf.f, 1 ≤ l i)
    (hf : ∀ᶠ ω in T.env, ∀ (a : ℤ) (t : ℝ), 1 ≤ t → a • T.rep x ω ∈ P (T.idx ω) t →
      (src (T.idx ω)).Force 1
        (fun m => m • a • T.rep z ω ∈ P' (T.idx ω) (l (T.idx ω) * t)))
    {r r' c : HR} (hr : 1 ≤ r) (hr' : 1 ≤ r') (hc : QP c) (hle : uf.cls l * r ≤ c*r')
    (hx : x ∈ T.lobe A P r) :
    z ∈ T.lobe A' P' r' := by
  obtain ⟨x,rfl⟩ := T.carry_onto A (T.lobe_le _ _ _ hx)
  obtain ⟨z,rfl⟩ := T.carry_onto A' hz
  refine (T.carry_lobe h').mpr (h.b_read h' hl ?_ hr hr' hc hle ((T.carry_lobe h).mp hx))
  filter_upwards [hf,T.rep_carry A x,T.rep_carry A' z] with ω f e g
  rw [e,g] at f
  exact f

end Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
