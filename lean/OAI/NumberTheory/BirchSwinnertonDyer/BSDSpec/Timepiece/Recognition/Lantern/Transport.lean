module

public import OAI.NumberTheory.BirchSwinnertonDyer.Arrows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Power

/-!
# Transport of diagrams and solutions

Coefficient change (`Push`), including lifting through injective
unit-reflecting maps when the coefficients land in the image.
Solutions split into a script and two conditions on a script.
Construction of solutions by descent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open scoped LaurentSeries
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)} {g f : WeilGroup p}
  {H K U : Level p} {σ : J p}
  {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

abbrev Board (W : Subgroup (WeilGroup p)) (A : Type*) [CommRing A] :=
  Diagram (enamel p) W A
abbrev Script (p : Nat.Primes) (A : Type*) [CommRing A] :=
  ∀ H : Level p, stage H →+* A⸨X⸩

structure Solution (D : Board W R) (s : Script p R) : Prop where
  bound {H : Level p} {n : ℤ} (x : stage H) : Order H n x → Lv n (s H x)
  law {g : _} {H K : _} (h : Cross W g H K) (x : stage H) (y : stage K) :
    (y: Tilt p) = twist g x → D.φ g H K (s H x) = s K y

def Solved (D : Board W R) := ∃! s, Solution D s

variable
  {D : Board W R} {D' : Board W S} {u : R →+* S} {s : Script p R}

theorem Solution.exact (hs : Solution D s) (x : stage H) {n} (h : Order H n x) :
    Exact n (s H x) := by
  have ne : x ≠ 0 := by
    rintro rfl
    rw [order_valp, ZeroMemClass.coe_zero, (valp p).map_zero] at h
    exact WithTop.coe_ne_top h.symm
  refine exact_iff.mpr ⟨hs.bound x h, s H (x⁻¹), ?_⟩
  exact ⟨hs.bound _ (order_inv h), by rw [← map_mul,mul_inv_cancel₀ ne,map_one],
    by rw [← map_mul,inv_mul_cancel₀ ne,map_one]⟩

theorem reads [CharP R p] : Solution D s ↔ Reads (enamel p) W D s := by
  constructor
  · intro hs
    refine ⟨fun _ _ x => hs.exact x, ?_, ?_⟩
    · rintro H x ⟨m,hm,hx⟩
      exact ⟨_,constant_of_pow p hm (by rw [← map_pow, hx])⟩
    · intro _ _ _ h x
      exact ⟨⟨_,h.twist_stage x.2⟩,rfl,hs.law h x _ rfl⟩
  · intro hs
    refine ⟨fun x h => (hs.valuation _ _ x h).lv, ?_⟩
    intro g H K h x y e
    obtain ⟨z,hz,law⟩ := hs.equivariant h x
    exact law.trans (congrArg (s K) (Subtype.ext (hz.trans e.symm)))

abbrev mv (D : Board W R) (g : WeilGroup p) (H K : Level p) := D.φ g H K

theorem subst (D : Board W R) (h : Cross W g H K) :
    Substitution (spanDeg g H K) (mv D g H K) := D.parameter h

theorem mul (D : Board W R) (hf : Cross W f K U) (hg : Cross W g H K) (x) :
    mv D (f * g) H U x = mv D f K U (mv D g H K x) :=
  D.composition hg hf x

theorem subst_turn (D : Board W R) (hw : g ∈ W) (hd : g.deg ≤ 0) (H) :
    Substitution ((p : ℕ) ^ (-g.deg).toNat) (mv D g H (turn g H)) := by
  rw [← spanDeg_turn g H]
  exact subst D (cross_turn hw hd H)

theorem subst_one (D : Board W R) (h : K ≤ H) :
    Substitution (rel H K) (mv D 1 H K) := by
  rw [← spanDeg_one h]
  exact subst D (cross_one W h)

theorem subst_stable (D : Board W R) (hw : Admits W) (h : Stable H σ.val) :
    Substitution 1 (mv D σ.val H H) := by
  simpa [σ.property.1, h.turn] using subst_turn D (hw.mem σ) σ.property.1.le H

/-- Push relation: substitutions respect coefficient change at arrows. -/
def Push (u : R →+* S) (D : Board W R) (D' : Board W S) : Prop :=
  ∀ ⦃g H K⦄, Cross W g H K → ∀ x,
    send u (mv D g H K x) = mv D' g H K (send u x)

namespace Push

theorem param (h : Push u D D') (hg : Cross W g H K) :
    send u (mv D g H K (T R)) = mv D' g H K (T S) := by rw [h hg, send_T]

theorem comp {D'' : Board W A} {v : S →+* A}
    (h : Push u D D') (k : Push v D' D'') :
    Push (v.comp u) D D'' := by
  intro g H K hg x
  rw [send_comp, send_comp, h hg, k hg]

theorem triangle {D'' : Board W A} {v : S →+* A}
    (h : Push u D D') (k : Push (v.comp u) D D'') :
    Push v D' D'' := by
  intro g H K hg
  apply (subst D' hg).send (subst D'' hg) hg.positive
  rw [← h.param hg, ← send_comp, k.param hg]

theorem solution (h : Push u D D') (hs : Solution D s) :
    Solution D' (fun H => (send u).comp (s H)) := by
  refine ⟨fun x hx => (hs.bound x hx).send u, ?_⟩
  intro g H K hg x y eq
  exact (h hg _).symm.trans (congrArg _ (hs.law hg x y eq))

end Push

section CreateBoard

/-- Choose the maps on arrows, with arbitrary fallback off-arrow. -/
private theorem choose_maps (P : WeilGroup p → Level p → Level p →
    (R⸨X⸩ →+* R⸨X⸩) → Prop)
    (h : ∀ g H K, Cross W g H K → ∃ f, P g H K f) :
    ∃ φ : WeilGroup p → Level p → Level p → (R⸨X⸩ →+* R⸨X⸩), ∀ ⦃g H K⦄, Cross W g H K → P g H K (φ g H K) := by
  have aux g H K : ∃ f, Cross W g H K → P g H K f := by
    by_cases hg : Cross W g H K
    · exact (h g H K hg).imp fun _ hf _ => hf
    · exact ⟨.id _,fun e => (hg e).elim⟩
  choose φ h using aux
  exact ⟨φ,h⟩

/-- Constructor in actual field notation. -/
abbrev mkBoard
    (φ : WeilGroup p → Level p → Level p → (R⸨X⸩ →+* R⸨X⸩))
    (param : ∀ ⦃g H K⦄, Cross W g H K → Substitution (spanDeg g H K) (φ g H K))
    (comp : ∀ ⦃g H K f U⦄, Cross W g H K → Cross W f K U → ∀ x,
      φ (f*g) H U x = φ f K U (φ g H K x))
    (triv : ∀ ⦃σ : J p⦄ ⦃H : Level p⦄, σ ∈ H → ∀ x, φ σ.val H H x = x)
    (br : ∀ ⦃H K⦄, Step H K → ∀ ⦃σ : J p⦄, σ ∈ H → σ ∉ K →
      ∀ ⦃b : ℕ⦄, Lower K σ b → Exact (b+1) (φ σ.val K K (T R) - T R)) :
    Board W R :=
  ⟨φ,@param,@comp,@triv,@br⟩

theorem push (hw : Admits W) (u : R →+* S) (D : Board W R) : ∃ D', Push u D D' := by
  obtain ⟨φ,hφ⟩ := choose_maps (W := W) (fun g H K F =>
      Substitution (spanDeg g H K) F ∧ ∀ x, send u (mv D g H K x) = F (send u x)) (by
    intro g H K hg
    obtain ⟨F,h,t⟩ := ((subst D hg).leading.send u).substitution hg.positive
    exact ⟨F,h,(subst D hg).send h hg.positive u t.symm⟩)
  refine ⟨mkBoard φ (fun _ _ _ hg => (hφ hg).1) ?_ ?_ ?_, ?_⟩
  · intro g H K f U hg hf
    have ha := hf.mul hg
    have rhs := (hφ hf).1.comp (hφ hg).1
    rw [← hf.product hg] at rhs
    exact (hφ ha).1.ext rhs ha.positive (by
      rw [RingHom.comp_apply, ← send_T u, ← (hφ ha).2, ← (hφ hg).2, ← (hφ hf).2, mul D hf hg])
  · intro σ H hm
    have ha := hw.cross_mem hm
    have hd : spanDeg σ.val H H = 1 := by
      simpa [σ.property.1,(stable_mem hm).turn] using spanDeg_turn σ.val H
    exact (hφ ha).1.ext (g := .id _) (by
      rw [hd]
      exact Substitution.of_scales (fun _ => rfl) (fun _ _ hx => by simpa)) ha.positive (by
        rw [RingHom.id_apply, ← send_T u, ← (hφ ha).2]
        exact congrArg _ (D.trivial hm _))
  · intro H K hk σ hm gen b hb
    rw [← send_T u, ← (hφ (hw.cross_stable ((under_step hk).stable hm))).2, ← map_sub]
    exact (D.breaks hk hm gen hb).send u
  · intro _ _ _ hg
    exact (hφ hg).2

theorem exact_reflect [IsLocalHom u] (hu : Injective u)
    {n : ℤ} {x} (h : Exact n (send u x)) : Exact n x :=
  ⟨fun i hi => hu (by rw [map_zero]; exact h.lv i hi), (isUnit_map_iff u _).mp h.2⟩

theorem pull (hw : Admits W) [IsLocalHom u] (hu : Injective u)
    (lands : ∀ ⦃g H K⦄, Cross W g H K → ∀ i, ∃ r, u r = (mv D' g H K (T S)).coeff i) :
    ∃ D, Push u D D' := by
  obtain ⟨φ,hφ⟩ := choose_maps (W := W) (fun g H K F =>
      Substitution (spanDeg g H K) F ∧ ∀ x, send u (F x) = mv D' g H K (send u x)) (by
    intro g H K hg
    obtain ⟨x,hx⟩ := exists_send _ _ (lands hg)
    obtain ⟨F,h,t⟩ := (exact_reflect hu (hx.symm ▸ (subst D' hg).leading)).substitution hg.positive
    exact ⟨F,h,h.send (subst D' hg) hg.positive u (by rw [t,hx])⟩)
  refine ⟨mkBoard φ (fun _ _ _ hg => (hφ hg).1) ?_ ?_ ?_, ?_⟩
  · intro g H K f U hg hf x
    apply send_injective hu
    rw [(hφ (hf.mul hg)).2, (hφ hf).2, (hφ hg).2, mul D' hf hg]
  · intro σ H hm x
    apply send_injective hu
    rw [(hφ (hw.cross_mem hm)).2]
    exact D'.trivial hm _
  · intro H K hk σ hm gen b hb
    apply exact_reflect hu
    rw [map_sub, (hφ (hw.cross_stable ((under_step hk).stable hm))).2, send_T]
    exact D'.breaks hk hm gen hb
  · intro _ _ _ hg
    exact (hφ hg).2

end CreateBoard

section Descent

variable {I : Type*} {v : I → R →+* S} {B : I → Board W S}

theorem send_sep (sep : ∀ a b, (∀ i, v i a = v i b) → a = b) {x y}
    (e : ∀ i, send (v i) x = send (v i) y) : x = y :=
  HahnSeries.ext (funext fun n =>
    sep _ _ (fun i => congrArg (fun z => z.coeff n) (e i)))

/-- Construct solutions from solutions after a separating family of maps:
it suffices to descend each coefficient individually. -/
theorem create {t : I → Script p S}
    (sep : ∀ a b, (∀ i, v i a = v i b) → a = b)
    (pushes : ∀ i, Push (v i) D (B i))
    (sol : ∀ i, Solution (B i) (t i))
    (lift : ∀ H x n, ∃ r, ∀ i, v i r = (t i H x).coeff n) :
    ∃ s, Solution D s ∧ ∀ i H x, send (v i) (s H x) = t i H x := by
  choose coeff h using lift
  have build (H) (x) : ∃ z, ∀ i, send (v i) z = t i H x := by
    by_cases hx : x = 0
    · exact ⟨0,by simp [hx]⟩
    obtain ⟨n,e⟩ := discrete x.2 (show x.val ≠ 0 from fun eq => hx (Subtype.ext eq))
    obtain ⟨z,hz⟩ := exists_series (coeff H x) n (fun k hk => sep _ _ fun i => by
      rw [h,map_zero]; exact (sol i).bound x e k hk)
    exact ⟨z,fun i => HahnSeries.ext (funext fun k => by rw [send_coeff,hz,h])⟩
  choose z hz using build
  let s : Script p R := fun H => {
    toFun := z H
    map_zero' := send_sep sep fun _ => by simp [hz]
    map_one' := send_sep sep fun _ => by simp [hz]
    map_add' := fun _ _ => send_sep sep fun _ => by simp [hz]
    map_mul' := fun _ _ => send_sep sep fun _ => by simp [hz] }
  refine ⟨s,⟨?_,?_⟩,fun i H x => hz H x i⟩
  · intro H n x hx m hm
    refine sep _ _ fun i => ?_
    rw [map_zero]
    change (send (v i) (z H x)).coeff _ = _
    rw [hz]
    exact (sol i).bound x hx m hm
  · intro g H K hg x y eq
    refine send_sep sep fun i => ?_
    change send (v i) (mv D g H K (z H x)) = send (v i) (z K y)
    rw [pushes i hg,hz,hz]
    exact (sol i).law hg x y eq

theorem solved_by_sep
    (sep : ∀ a b, (∀ i, v i a = v i b) → a = b)
    (pushes : ∀ i, Push (v i) D (B i))
    (sol : ∀ i, Solved (B i)) (exists_sol : ∃ s, Solution D s) :
    Solved D := by
  obtain ⟨s,hs⟩ := exists_sol
  refine ⟨s,hs,fun t ht => funext fun H => RingHom.ext fun x => send_sep sep fun i => ?_⟩
  have e := ExistsUnique.unique (sol i) ((pushes i).solution ht) ((pushes i).solution hs)
  exact DFunLike.congr_fun (congrFun e H) x

theorem pull_solution (hu : Injective u) (h : Push u D D') {t} (sol : Solution D' t)
    (lift : ∀ H x n, ∃ r, u r = (t H x).coeff n) :
    ∃ s, Solution D s ∧ ∀ H x, send u (s H x) = t H x := by
  obtain ⟨s,hs,e⟩ := create (I := Unit)
    (fun _ _ h => hu (h ())) (fun _ => h) (fun _ => sol)
    (fun H x n => (lift H x n).imp fun _ h _ => h)
  exact ⟨s,hs,e ()⟩

theorem solved_pull (hu : Injective u) (h : Push u D D')
    (lift : ∀ t, Solution D' t → ∀ H x n, ∃ r, u r = (t H x).coeff n) :
    Solved D ↔ Solved D' := by
  constructor
  · rintro ⟨s,hs,un⟩
    refine ⟨_, h.solution hs, fun t ht => ?_⟩
    obtain ⟨r,hr,e⟩ := pull_solution hu h ht (lift t ht)
    rw [← un r hr]
    exact funext fun _ => RingHom.ext fun _ => (e ..).symm
  · intro sol
    refine solved_by_sep (I := Unit) (fun _ _ h => hu (h ())) (fun _ => h) (fun _ => sol) ?_
    obtain ⟨t,ht,-⟩ := sol
    exact (pull_solution hu h ht (lift t ht)).imp fun _ => And.left

end Descent

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
