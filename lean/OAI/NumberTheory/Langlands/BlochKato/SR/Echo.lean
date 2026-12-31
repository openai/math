module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Impact

/-!
# Zero discrepancy criterion on the core

An echo is a limit of directed discrepancy distances. Think:
axis/leg increments minus ray increments of a calibration test,
in a phase mean. The discrepancy is controlled by test fees for
a pair of models. If the control has a vanishing prefactor and
edit has bounded scaled size, the discrepancy vanishes on the
core. Uses: relative-to-ray and axis-to-front-ray.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Cal
variable {κ : Type} {E : κ → Type} {I : Type}
variable {U : UFrame I} {G : I → Grove E}
variable {Z : Crown U G} {a b c : Rack E}
variable {C : ℝ} {α : I → ℝ}

def echo (Z : Crown U G) {a : Rack E} (w : ∀ i, (G i).X a → (G i).X a → ℝ)
    (x y : Z.g.X a) :=
  limUnder U.f (fun i => w i (Z.rep a x i) (Z.rep a y i))

lemma Whispers.dist_le {X : Type} [MetricSpace X] {w : X → X → ℝ} {K}
    (h : Whispers w K) (x y u v) :
    dist (w x y) (w u v) ≤ K * dist u x + K * dist v y := by
  rw [Real.dist_eq,abs_le]
  constructor
  · rw [dist_comm v y]
    linarith [h.tri u x v,h.tri x y v,h.le u x,h.le y v]
  · rw [dist_comm u x]
    linarith [h.tri x u y,h.tri u v y,h.le x u,h.le v y]

lemma Whispers.continuous {X : Type} [MetricSpace X] {w : X → X → ℝ} {K}
    (h : Whispers w K) : Continuous (Function.uncurry w) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have c : Continuous (fun q : X × X => K * dist p.1 q.1 + K * dist p.2 q.2) :=
    (continuous_const.mul (continuous_const.dist continuous_fst)).add
      (continuous_const.mul (continuous_const.dist continuous_snd))
  have t := c.tendsto p
  rw [dist_self,dist_self,mul_zero,add_zero] at t
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => h.dist_le ..) t

lemma limit_of_bounds {lo w hi : I → ℝ} {A B : ℝ}
    (l : Tendsto lo U.f (𝓝 A)) (u : Tendsto hi U.f (𝓝 B))
    (e : ∀ᶠ i in U.f, lo i ≤ w i ∧ w i ≤ hi i) :
    Tendsto w U.f (𝓝 (limUnder U.f w)) := by
  have h : ∀ᶠ i in U.f, w i ∈ Set.Icc (A-1) (B+1) := by
    filter_upwards [l.eventually_const_le (sub_lt_self A one_pos),
      u.eventually_le_const (lt_add_one B),e] with i hl hu b
    exact ⟨hl.trans b.1,b.2.trans hu⟩
  obtain ⟨x,_,t⟩ := isCompact_iff_ultrafilter_le_nhds.mp (show IsCompact (Set.Icc (A-1) (B+1)) from isCompact_Icc)
      (U.ultra.map w) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨x,t⟩

def Audible {I : Type} (U : UFrame I) {X : I → Type} [∀ i, MetricSpace (X i)]
    (w : ∀ i, X i → X i → ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ i in U.f, Whispers (w i) K

variable {w : ∀ i, (G i).X a → (G i).X a → ℝ}

namespace Audible

lemma rep (h : Audible U w) (Z : Crown U G) (x y) :
    Tendsto (fun i => w i (Z.rep a x i) (Z.rep a y i)) U.f (𝓝 (echo Z w x y)) := by
  obtain ⟨K,e⟩ := h
  exact limit_of_bounds (tendsto_const_nhds (x := 0)) ((Z.tends a x y).const_mul K)
    (e.mono fun _ hi => ⟨hi.nonneg ..,hi.le ..⟩)

lemma tends (h : Audible U w) {x y : Z.g.X a} {u v} (hu : Z.Sees u x) (hv : Z.Sees v y) :
    Tendsto (fun i => w i (u i) (v i)) U.f (𝓝 (echo Z w x y)) := by
  apply (h.rep Z x y).congr_dist
  obtain ⟨K,e⟩ := h
  have t := ((hu.dist_tends (Z.sees_rep x)).const_mul K).add
    ((hv.dist_tends (Z.sees_rep y)).const_mul K)
  rw [dist_self,dist_self,mul_zero,add_zero] at t
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ t
  exact e.mono fun _ hi => hi.dist_le ..

lemma whispers (h : Audible U w) (Z : Crown U G) : ∃ K, Whispers (echo Z w) K := by
  obtain ⟨K,e⟩ := show Audible U w from h
  refine ⟨K,?_,?_,?_⟩
  · exact fun x y => ge_of_tendsto (h.rep Z x y) (e.mono fun _ hi => hi.nonneg ..)
  · exact fun x y z => le_of_tendsto_of_tendsto (h.rep Z x z)
      ((h.rep Z x y).add (h.rep Z y z)) (e.mono fun _ hi => hi.tri ..)
  · exact fun x y => le_of_tendsto_of_tendsto (h.rep Z x y) ((Z.tends _ x y).const_mul K)
      (e.mono fun _ hi => hi.le ..)

end Audible

section Rough

def roughBill (C H V χ α β h v r : ℝ) :=
  (α*C+H+(β*C+V))^2 -
      (α*h + β*v) + (H+V)*r + r^2/2 - α*β*χ

def comboBill (C H V χ α β h v r : ℝ) :=
  roughBill C 0 0 0 α β h v r + roughBill C H V χ α β h v r

def Paid {X : Type} [MetricSpace X] (w : X → X → ℝ)
    (D : DegreePair X) (o : X) (C H V χ α β p : ℝ) : Prop :=
  ∀ y ∈ D.dom, ∀ z ∈ D.dom,
    w y z ≤ p * (comboBill C H V χ α β (D.h y) (D.v y) (dist o y) +
      comboBill C H V χ α β (D.h z) (D.v z) (dist o z))

lemma Listens.paid {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {w : X → X → ℝ} {D P : DegreePair X} {o : X} {H V χ α β p : ℝ}
    (l : Listens w D P χ α β p) (hp : 0 ≤ p) {J K}
    (h : Tap D.h P.h o α J H) (v : Tap D.v P.v o β K V)
    (ch : Roof D.h o C) (cv : Roof D.v o C) :
    Paid w D o C H V χ α β p := by
  intro y hy z hz
  apply (l y hy z hz o o).trans
  apply mul_le_mul_of_nonneg_left _ hp
  rw [add_right_comm (fee D _ _ _ _ _),add_assoc]
  unfold comboBill
  apply add_le_add <;>
    exact add_le_add
      (fee_rough 0 (.self _ _ h.pos) (.self _ _ v.pos) ch cv ‹_›)
      (fee_rough χ h v ch cv ‹_›)

variable [U.CI]

lemma Audible.silent (au : Audible U w) (z : Z.Seed)
    (C H V χ : ℝ) {α β p : I → ℝ} {A B : ℝ}
    (ta : Tendsto α U.f (𝓝 A)) (tb : Tendsto β U.f (𝓝 B))
    (tp : Tendsto p U.f (𝓝 0))
    (pay : ∀ᶠ i in U.f, Paid (w i) ((G i).d a) ((G i).o a)
      C H V χ (α i) (β i) (p i)) :
    ∀ x y, echo Z w x y = 0 := by
  obtain ⟨_,r⟩ := au.whispers Z
  intro x y
  refine le_antisymm ?_ (r.nonneg _ _)
  apply (isClosed_le r.continuous continuous_const).closure_subset
    (a := (x,y))
  refine closure_mono ?_ ((z.dense a).prod (z.dense a) (x,y))
  rintro ⟨m,n⟩ ⟨hm,hn⟩
  obtain ⟨u,s,su,tu⟩ := z.liftDom hm
  obtain ⟨v,t,sv,tv⟩ := z.liftDom hn
  have cb {f g d : I → ℝ} {F G D : ℝ} (hf : Tendsto f U.f (𝓝 F))
      (hg : Tendsto g U.f (𝓝 G)) (hd : Tendsto d U.f (𝓝 D)) :
      Tendsto (fun i => comboBill C H V χ (α i) (β i) (f i) (g i) (d i)) U.f
        (𝓝 (comboBill C H V χ A B F G D)) := by
    have r (H V χ : ℝ) :
        Tendsto (fun i => roughBill C H V χ (α i) (β i) (f i) (g i) (d i)) U.f
          (𝓝 (roughBill C H V χ A B F G D)) :=
      (((((((ta.mul_const C).add_const H).add ((tb.mul_const C).add_const V)).pow 2).sub
          ((ta.mul hf).add (tb.mul hg))).add (hd.const_mul (H+V))).add ((hd.pow 2).div_const 2))
        |>.sub ((ta.mul tb).mul_const χ)
    exact (r _ _ _).add (r _ _ _)
  have lim := tp.mul ((cb (tu false) (tu true) ((z.origin a).dist_tends s)).add
    (cb (tv false) (tv true) ((z.origin a).dist_tends t)))
  rw [zero_mul] at lim
  apply le_of_tendsto_of_tendsto (au.tends s t) lim
  filter_upwards [su,sv,pay] with i hu hv hi
  exact hi _ hu _ hv

end Rough

end OAI.NumberTheory.Langlands.BlochKato.SR
