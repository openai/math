module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BuildAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymBridgeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostCompare

/-!
# Alternating symmetrizations with budget
A single geometric and a sequence of local sheets give a sequence
of panels, via arbitrary but recursively compatible choices of sticky
symmetrizations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Topology
set_option autoImplicit false

namespace Schedule

variable {F : Type} [Field F] [NumberField F]
  {U : Ultrafilter ℕ+} {v : FinPlace F} {G : Sheet F}

/-- Bundle per-scale local volumes. -/
def localSheet (v : FinPlace F) (top : U.toFilter ≤ atTop) {r : ℝ} (hr : 0 < r)
    (raw : ℕ+ → Raw F) (law : ∀ K, (raw K).Law
      (v.toPlace.tariffAt (r / K.val) (div_pos hr (Nat.cast_pos.mpr K.2)))) :
    Sheet F := by
  have hp (K : ℕ+) : 0 < r / K.val := div_pos hr (Nat.cast_pos.mpr K.2)
  have tend : Tendsto (fun K : ℕ+ => (K.val : ℝ)) U atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply Tendsto.mono_left _ top
    exact tendsto_atTop.2 fun n => (eventually_ge_atTop (⟨n+1, Nat.succ_pos _⟩ : ℕ+)).mono
      fun K hk => le_trans (Nat.le_succ n) hk
  exact {
    U := U
    abs := fun _ => v.toPlace.abv
    nonarch := fun _ => v.isNonarchimedean
    scale := fun K => r / K.val
    pos := hp
    tiny := fun d => by
      have t := (tendsto_const_nhds (x := r)).div_atTop tend
      simpa using t.mul_const (Real.log (v.toPlace.abv (d.val : F)⁻¹))
    raw := raw
    law := law
  }

/-- The local neighbor at rate r. -/
lemma neighbor [VolAPI] (h : Charged U v G) (top : U.toFilter ≤ atTop)
    {r : ℝ} (hr : 0 < r) :
    ∃ L : Sheet F, (∀ K, L.abs K = v.toPlace.abv) ∧
      (∀ K, L.scale K = r / K.val) ∧ JointSheets G L v r := by
  have hp (K : ℕ+) : 0 < r / K.val := div_pos hr (Nat.cast_pos.mpr K.2)
  choose g μ eq joint law using fun K => h.joint K _ (hp K)
  let L := localSheet v top hr (fun K => Raw.mean (μ K)) (fun K => (VolAPI.mean (law K) rfl).law)
  exact ⟨L, fun _ => rfl, fun _ => rfl, hr, h.filter.symm, by rw [h.filter]; exact top,
    fun K => ⟨_, _, eq K, rfl, joint K⟩⟩

variable {B : Type} {s : Assay F B} {p : B → ℕ+}

section Link
variable {U : Ultrafilter ℕ+} {S T : Sheet F}

/-- One symmetrization step, including stickiness of the destination. -/
structure Link (U : Ultrafilter ℕ+) (H : S.Sym s p) (K : T.Sym s p) (Q : T.Palette p) (m : ℝ) : Prop where
  sticky : K.Against Q.vol
  whole {A} (x : s.Page p A) (hx : x.Small) : K.val x = H.val x
  price {A D} (x : s.Page p A) (hx : x.Small) (π : A.Proj D) :
    K.val (x.proj π) ≤ H.val (x.proj π) + m * s.unitCost U π

lemma link [SymAPI] (c : s.CostLaw U) {H : S.Sym s p} {P : S.Palette p} {Q : T.Palette p}
    (hh : H.Against P.vol) (m : ℝ)
    (eq : ∀ {A} (x : s.Page p A), x.Small → Q.vol x = P.vol x)
    (price : ∀ {A D} (x : s.Page p A), x.Small → ∀ (π : A.Proj D),
      Q.vol (x.proj π) ≤ P.vol (x.proj π) + m * s.unitCost U π) :
    ∃ K : T.Sym s p, Link U H K Q m := by
  obtain ⟨K, h₁, h₂, h₃⟩ := SymAPI.step hh Q
    (fun π => m * s.unitCost U π) (fun A => by simp [Assay.unitCost, c.rules.refl]) (by
      intro A D A' D' π τ
      unfold Assay.unitCost
      rw [c.rules.mul, Row.dim_mul]
      have := D.dim_ne_zero
      have := D'.dim_ne_zero
      field_simp) eq price
  exact ⟨K, h₁, h₂, h₃⟩

end Link

/-- Geometric and local palettes are comparable by probe costs. -/
structure Round (s : Assay F B) (v : FinPlace F) (r : ℝ)
    {L : Sheet F} (P : G.Palette p) (Q : L.Palette p) : Prop where
  eq : L.U = G.U
  abs (K) : L.abs K = v.toPlace.abv
  scale (K) : L.scale K = r / K.val
  le {A} (x : s.Page p A) : Q.vol x ≤ P.vol x
  probe {A D} (x : s.Page p A) (π : A.Proj D) (hx : x.Small) :
    P.vol (x.proj π) ≤ Q.vol (x.proj π) + (r / v.toPlace.weight) * s.unitCost G.U π

variable [SymAPI] {P : G.Palette p}

lemma interval (c : s.CostLaw G.U) {L : Sheet F} {r : ℝ}
    {Q : L.Palette p} (j : Round s v r P Q)
    {H : G.Sym s p} (hh : H.Against P.vol) :
    ∃ (K : L.Sym s p) (H' : G.Sym s p), Link G.U H K Q 0 ∧ Link G.U K H' P (r / v.toPlace.weight) := by
  have e {A} (x : s.Page p A) (hx : x.Small) : Q.vol x = P.vol x := by
    refine le_antisymm (j.le x) ?_
    simpa [Assay.Page.proj_refl, Assay.unitCost, c.rules.refl] using j.probe x (.refl _) hx
  obtain ⟨K,k⟩ := link c hh 0 e (fun x _ π => by simpa using (j.le (x.proj π)))
  obtain ⟨H',h⟩ := link c k.sticky _ (fun x hx => (e x hx).symm)
    (fun x hx π => j.probe x π hx)
  exact ⟨K,H',k,h⟩

lemma sequence (c : s.CostLaw G.U) (L : ℕ → Sheet F)
    {Q : ∀ n, (L n).Palette p} (joint : ∀ n, Round s v (Step.rate n) P (Q n))
    {H : G.Sym s p} (hh : H.Against P.vol) :
    ∃ (A : ℕ → G.Sym s p) (D : ∀ n, (L n).Sym s p), A 0 = H ∧
      (∀ n, Link G.U (A n) (D n) (Q n) 0) ∧
      (∀ n, Link G.U (D n) (A (n+1)) P (Step.rate n / v.toPlace.weight)) := by
  let State := {a : G.Sym s p // a.Against P.vol}
  choose d a down up using fun n (z : State) => interval c (joint n) z.2
  let f : ℕ → State := Nat.rec ⟨H,hh⟩ (fun n z => ⟨a n z, (up n z).sticky⟩)
  exact ⟨fun n => (f n).1, fun n => d n (f n), rfl, fun n => down n _, fun n => up n _⟩

/-- Alternating schedule from an initial calibration. -/
theorem spin [SymBridgeAPI] [CostAPI] (top : G.U.toFilter ≤ atTop)
    (tr : G.Trivial) (pg : ∀ K, (P.ink K).HasPG)
    {H : G.Sym s p} (sticky : H.Against P.vol)
    (round : ∀ r : ℝ, 0 < r → ∃ (L : Sheet F) (Q : L.Palette p), Round s v r P Q) :
    ∃ D : Deck s p G.U v, D.panel (.geo 0) = ⟨G,H⟩ := by
  choose L Q joint using fun n => round _ (Step.rate_pos n)
  obtain ⟨A,D,rfl,down,up⟩ := sequence (CostAPI.law s top) L joint sticky
  let panel : Step → Panel s p
    | .geo n => ⟨G,A n⟩
    | .loc n => ⟨L n, D n⟩
  refine ⟨⟨panel, ?_, fun _ => tr, fun n => (joint n).abs, fun n => (joint n).scale,
    fun n => SymBridgeAPI.bridge P pg (A n) (match n with
      | 0 => sticky
      | m+1 => (up m).sticky), ?_, ?_⟩, rfl⟩
  · rintro (n|n)
    · exact rfl
    · exact (joint n).eq
  · intro i j _ x hx
    have h (n) : (A n).val x = (A 0).val x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [(up n).whole x hx, (down n).whole x hx, ih]
    have h' (k) : (panel k).sym.val x = (A 0).val x := by
      cases k with
      | geo n => exact h n
      | loc n => exact ((down n).whole x hx).trans (h n)
    exact (h' i).trans (h' j).symm
  · intro i j r e _ _ x hx π
    cases e with
    | down n => exact (down n).price x hx π
    | up n => exact (up n).price x hx π

end Schedule

open Schedule

theorem Schedule.prove [VolAPI] [SymAPI] [SymBridgeAPI] [CostAPI] [CostComparisonAPI] :
    ScheduleAPI := by
  constructor
  rintro F B _ _ s p U v top ⟨G,H⟩ charge sticky
  change Charged U v G at charge
  change H.Sticky at sticky
  obtain rfl := charge.filter
  refine spin (P := G.mono p) top charge.trivial
    (fun K => Raw.HasPG.unplaced (charge.pg K)) sticky (fun r hr => ?_)
  obtain ⟨L,abs,scale,j⟩ := neighbor charge top hr
  have w := CostComparisonAPI.comparison j
  exact ⟨L,L.mono p, j.eq,abs,scale,w.le,w.probe⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
