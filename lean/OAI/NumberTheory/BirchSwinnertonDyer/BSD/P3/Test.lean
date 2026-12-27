module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.KerCost

/-! # Testing approximate kernel implications

A test captures at once:
* continuity needed to extend actions;
* the stamp;
* place compatibility;
* the rebound inequality at coefficient p.

The data for one test are a pair f,g in the hub, and a proposed endpoint
(such as a window shortening from d to e). Only the marker actions need
to be available on the measured window. We require, for expressions r,s
approximating f,g, that the kernel of r maps negligibly through s and
then to the specified endpoint.

This formulation eases transfer across comparisons and grid detections:
on the endpoint side one just needs joint detection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter Topology TopologicalSpace

namespace BSD.P3
open Marker SharedCat P2 Common.Hodge
open scoped NNReal

variable {p : Nat.Primes} {d : ℝ≥0} {n : ℕ}

namespace Jump

/-- Which endpoint a test uses. -/
inductive Endpt (p : Nat.Primes) (d : ℝ≥0)
  | full
  | sector (s : Clopens (PhasePlace p))
  | short (e : ℝ≥0) (he : e ≤ d)

namespace Endpt

variable {I P S : Type*}
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]

def cut (q : Endpt p d) (i : I) : Cut (Twist I P S) :=
  match q with
  | .full => window p i d
  | .sector s => wsector s i d
  | .short e _ => window p i e


lemma cut_le (q : Endpt p d) (i : I) : q.cut (P := P) (S := S) i ≤ window p i d := by
  cases q with
  | full => exact le_rfl
  | sector s => exact wsector_le_window ..
  | short e he => exact (window p i).monotone' he

end Endpt

section Stamp

variable {R S : Type*} [Ring R] [Ring S] (A : WindowActions p R)

/-- Relations imposed by a stamp. -/
inductive Vanish (n : ℕ) (D : ℝ) : R → Prop
  | zero : Vanish n D 0
  | killed : Vanish n D ((p : R)^n)
  | depth (a : TiltInt p) (B : Set ℝ)
        (h : ∀ t ∈ B, ↑(D * Real.exp t) ≤ Tilt.v (a : Tilt p)) :
        Vanish n D (A.t (AInf.teich a) * A.time B)
  | leap {u : Ori} {I J} {a : Qbar} {s : Clopens (PhasePlace p)}
        {j : ℤ} {B : Set ℝ} {r : ℝ} {b z : TiltInt p}
        (ha : PInt p a) (hb : ∀ w ∈ s, w.read a = (TiltInt.sharp b : Cp p))
        (hz : TiltInt.sharp z = p)
        (hi : I ≤ u.span) (hj : J ≤ u.span)
        (h : ∀ t ∈ B, Leap n D I J r (Phase.wave p j t)) (rev : Bool) :
        Vanish n D
          (let l := A.t ((AInf.phi^j) (AInf.teich b))
           (if rev then A.marker.tay u.flip a r * (l * A.marker.repl u 1 J - 1)
            else A.marker.tay u a r * (A.marker.repl u 1 J - l)) *
            A.marker.proj u I * (A.t (jumpFactor n j z) * (A.time B * A.place s)))


lemma stamp_iff_vanish (φ : R →+* S) {D : ℝ} :
    (A.map φ).Stamp n D ↔ ∀ g, Vanish A n D g → φ g = 0 := by
  constructor
  · intro h g van
    cases van with
    | zero => simp
    | killed => simpa using h.killed
    | depth a B hb => rw [map_mul]; exact h.depth a B hb
    | leap ha hb hz hi hj hk rev =>
      obtain ⟨h₁,h₂⟩ := h.jump ha hb hz hi hj hk
      cases rev
      · simpa using h₁
      · simpa using h₂
  · intro h
    refine ⟨by simpa using h _ .killed,?_,?_⟩
    · intro a B hb
      simpa using h _ (.depth a B hb)
    · intro u I J a s j B r b z ha hb hz hi hj hk
      constructor
      · simpa using h _ (.leap ha hb hz hi hj hk false)
      · simpa using h _ (.leap ha hb hz hi hj hk true)

/-- Which pairs of elements to test. -/
inductive Test (n : ℕ) : Endpt p d → R → R → Prop
  | full {g} (h : Vanish A n d g) : Test n .full 0 g
  | place (s) : Test n (.sector sᶜ) 0 (A.place s)
  | rebound (hn : n = 1) {e : ℝ≥0} (he : e ≤ d) (a : TiltInt p) (B : Set ℝ)
      (h : ∀ t ∈ B, Tilt.v a.val ≤ ↑(((d:ℝ) - e) * Real.exp t)) :
      Test n (.short e he) (A.t (AInf.teich a) * A.time B) (A.time B)

end Stamp
end Jump

namespace WindowHub
open Jump
open scoped ERankMetric ENNReal

variable (H : WindowHub p)

def near (f : H.ring) : Filter (Ops.Expr Qbar) :=
  comap H.acts.marker.eval (𝓝 f)

instance near_neBot (f : H.ring) : (H.near f).NeBot := by
  let F := H.acts.marker.eval
  have h : f ∈ closure (Set.range F) :=
    H.all (S := F.range.topologicalClosure) isClosed_closure
      (fun u a I => subset_closure (show _ ∈ F.range from ⟨FreeRing.of (u,a,I),Ops.eval_of ..⟩)) f
  refine comap_neBot fun s hs => ?_
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (eventually_mem_set.mpr hs)).exists
  exact ⟨z,hz⟩

lemma near_zero : H.near 0 = H.vanishing := rfl

lemma tendsto_near {R : Type*} [Ring R] [TopologicalSpace R]
    (φ : H.ring →+* R) (hc : Continuous φ) (f) :
    Tendsto (H.acts.marker.map φ).eval (H.near f) (𝓝 (φ f)) := by
  rw [Ops.eval_map]
  exact (hc.tendsto f).comp tendsto_comap

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]
  {X Y : C}

def cost (O : Ops Qbar (End X)) (a : X ⟶ Y)
    (z : Ops.Expr Qbar × Ops.Expr Qbar) : ℝ≥0∞ :=
  kerCost (O.eval z.1).coeHom ((O.eval z.2).coeHom ≫ a)

/-- Success for tests, via approximation. -/
def Score (n : ℕ) (q : Endpt p d) (O : Ops Qbar (End X)) (a : X ⟶ Y) : Prop :=
  ∀ f g, Test H.acts n q f g → Tendsto (cost O a) (H.near f ×ˢ H.near g) (𝓝 0)


variable {H} {O : Ops Qbar (End X)} {q : Endpt p d} {a : X ⟶ Y}

lemma Score.detects (h : H.Score n (.full (d := d)) O (𝟙 _)) :
    H.Detects O := by
  have h0 : Tendsto (fun _ : Ops.Expr Qbar => 0) H.vanishing (H.near 0) :=
    tendsto_comap_iff.mpr (by simpa [Function.comp_def] using! tendsto_const_nhds)
  have ht := (h 0 0 (.full .zero)).comp (h0.prodMk tendsto_id)
  suffices Tendsto (fun z => (O.eval z).coeHom) H.vanishing (𝓝 (0 : X ⟶ X)) from this
  rw [tendsto_iff_erk]
  simpa [Function.comp_def,cost] using! ht

lemma score_iff (φ : H.ring →+* End X) (hc : Continuous φ)
    (hm : H.acts.marker.map φ = O) :
    H.Score n q O a ↔ ∀ f g, Test H.acts n q f g → KerLE (φ f).coeHom ((φ g).coeHom ≫ a) := by
  refine forall_congr' fun f => forall_congr' fun g => forall_congr' fun _ => ?_
  subst O
  let read (x) := ((H.acts.marker.map φ).eval x).coeHom
  have lim (b) : Tendsto read (H.near b) (𝓝 (φ b).coeHom) :=
    H.tendsto_near φ hc b
  have ht := (continuous_kerCost.tendsto _).comp
    (((lim f).comp (tendsto_fst (g := H.near g))).prodMk_nhds
      (((ERankMetric.lipschitzWith_post a).continuous.tendsto _).comp ((lim g).comp tendsto_snd)))
  rw [← kerCost_eq_zero]
  exact ⟨fun h => tendsto_nhds_unique ht h, fun e => e ▸ ht⟩

section Transfer

def EvalHom {X' : C} (O : Ops Qbar (End X)) (O' : Ops Qbar (End X')) (s : X ⟶ X') : Prop :=
  ∀ f, (O.eval f).coeHom ≫ s = s ≫ (O'.eval f).coeHom

namespace Score

section
variable {ι : Type} {X' Y' : ι → C}
    {O' : ∀ i, Ops Qbar (End (X' i))} {a' : ∀ i, X' i ⟶ Y' i}

lemma many [Finite ι] (s : ∀ i, X ⟶ X' i)
    (hs : ∀ i, EvalHom O (O' i) (s i))
    (ha : ∀ T (x : T ⟶ X), (∀ i, x ≫ s i ≫ a' i = 0) → x ≫ a = 0)
    (h : ∀ i, H.Score n q (O' i) (a' i)) :
    H.Score n q O a := by
  intro f g t
  let := Fintype.ofFinite ι
  have lim := tendsto_finsetSum Finset.univ (fun i _ => h i f g t)
  rw [Finset.sum_const_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => bot_le) (fun z => ?_)
  unfold cost
  refine kerCost_compare_many s (fun i => ?_) ?_
  · rw [← hs i]
    exact kerLE_comp _ _
  · intro T x hx
    rw [← Category.assoc]
    exact ha T _ fun i => by rw [Category.assoc,← Category.assoc _ (s i),hs i,Category.assoc,hx i]


lemma of_squares [Finite ι] (s : ∀ i, X ⟶ X' i) (t : ∀ i, Y ⟶ Y' i)
    (hs : ∀ i, EvalHom O (O' i) (s i))
    (ha : ∀ i, a ≫ t i = s i ≫ a' i)
    (ht : ∀ T (x : T ⟶ Y), (∀ i, x ≫ t i = 0) → x = 0)
    (h : ∀ i, H.Score n q (O' i) (a' i)) :
    H.Score n q O a :=
  many s hs (fun _ _ hx => ht _ _ fun i => by rw [Category.assoc,ha,hx]) h

end

section
variable {X' Y' : C}
    {O' : Ops Qbar (End X')} {a' : X' ⟶ Y'}

lemma one (s : X ⟶ X') (hs : EvalHom O O' s)
    (ha : KerLE (s ≫ a') a) (h : H.Score n q O' a') :
    H.Score n q O a :=
  many (fun _ : Unit => s) (fun _ => hs) (fun _ _ hx => ha _ _ (hx ())) (fun _ => h)

lemma of_square (s : X ⟶ X') (t : Y ⟶ Y') [Mono t]
    (hs : EvalHom O O' s) (ha : a ≫ t = s ≫ a') (h : H.Score n q O' a') :
    H.Score n q O a :=
  one s hs (fun _ _ hx => by rw [← cancel_mono t,Category.assoc,ha,hx,zero_comp]) h

end

lemma binary {X₁ X₂ Y₁ Y₂ : C}
    {O₁ : Ops Qbar (End X₁)} {a₁ : X₁ ⟶ Y₁}
    {O₂ : Ops Qbar (End X₂)} {a₂ : X₂ ⟶ Y₂}
    (s : X ⟶ X₁) (t : X ⟶ X₂)
    (hs : EvalHom O O₁ s) (ht : EvalHom O O₂ t)
    (ha : ∀ T (x : T ⟶ X), x ≫ s ≫ a₁ = 0 → x ≫ t ≫ a₂ = 0 → x ≫ a = 0)
    (h₁ : H.Score n q O₁ a₁) (h₂ : H.Score n q O₂ a₂) :
    H.Score n q O a :=
  many (X' := Bool.rec X₁ X₂) (Y' := Bool.rec Y₁ Y₂)
    (O' := Bool.rec O₁ O₂) (a' := Bool.rec a₁ a₂) (Bool.rec s t)
    (Bool.rec hs ht)
    (fun T x h => ha T x (h false) (h true))
    (Bool.rec h₁ h₂)

lemma approx
    (h : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (X' Y' : C) (O' : Ops Qbar (End X')) (a' : X' ⟶ Y') (s : X ⟶ X') (t : Y ⟶ Y'),
        EvalHom O O' s ∧ a ≫ t = s ≫ a' ∧ elen (kernel t) < ε ∧ H.Score n q O' a') :
    H.Score n q O a := by
  intro f g p
  refine tendsto_order.2 ⟨fun b hb => (not_lt_bot hb).elim,?_⟩
  intro ε hε
  obtain ⟨X',Y',O',a',s,t,hs,ha,hk,h'⟩ := h ε hε
  filter_upwards [((h' f g p).add_const (elen (kernel t))).eventually
      (gt_mem_nhds (show 0 + elen (kernel t) < ε by simpa))] with z hz
  refine lt_of_le_of_lt ?_ hz
  unfold cost
  exact kerCost_square (hs _) (by rw [Category.assoc,ha,← Category.assoc,hs,Category.assoc])

end Score
end Transfer
end WindowHub
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
