module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Burner

/-!
# A stage for mobile scored devices

A fixed finite set of legs with a path for each; a constant
controlling the format, leg sizes (bounded for non-base legs),
score oscillations, coefficient growth minor terms.

Devices have three scores (on a mix line).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open OAI.NumberTheory.Transcendence.Tensor

variable {U α β : Type} [Field U] {D : Deck} {θ : ℝ}

inductive Corner
| lo | hi | mid
deriving Fintype

open Corner

def triple {A : Type*} (a b c : A) : Corner → A
| .lo => a | .hi => b | .mid => c

def affine (θ : ℝ) (f : Corner → ℝ) : Prop :=
  f mid = (1-θ)*f lo + θ*f hi

def path (θ : ℝ) (f : Corner → D.S.Site) : Prop :=
  Scene.Mix θ (f lo) (f hi) (f mid)

structure Dial where
  k : Corner
  s : ℝ
  nn : 0 ≤ s

def hereAt (k : Corner) : Dial := ⟨k,1,zero_le_one⟩

def slow (t : ℕ+) := 1 + Real.log (t : ℝ)

lemma slow_one (t) : 1 ≤ slow t := le_add_of_nonneg_right (Real.log_natCast_nonneg _)

lemma slow_nn (t) : 0 ≤ slow t := zero_le_one.trans (slow_one _)

structure Stage (D : Deck) (θ : ℝ) where
  J : Type
  [fintype : Fintype J]
  sites : J → Corner → D.S.Site
  mix : ∀ j, path θ (sites j)

attribute [instance] Stage.fintype

namespace Stage

variable (W V : Stage D θ)

def base (j : W.J) : Prop := ∀ k, W.sites j k ∈ Set.range D.a.site

def place (k) (j : W.J) := W.sites j k

def lane (d : Dial) (j : W.J) := d.s • W.place d.k j

abbrev pair : Stage D θ where
  J := W.J ⊕ V.J
  sites := Sum.elim W.sites V.sites
  mix := Sum.rec W.mix V.mix

end Stage

variable (U α) in
structure Tape (W : Stage D θ) where
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
  N : Layout W.J X
  a : X → α → U
  w : Corner → X → ℝ
  score : ∀ k, N.IsScore (w k)
  linear : ∀ x, affine θ (fun k => w k x)

attribute [instance] Tape.finite Tape.nonempty

variable {W V : Stage D θ}

namespace Tape

variable (A : Tape U α W)

def render (b : Burner U D.S.Site) (d : Dial) :=
  b.burn _ (((A.score d.k).const_mul d.s).map (W.lane d)) A.a

lemma render_here (b : Burner U D.S.Site) (k) :
    A.render b (hereAt k) = b.burn _ ((A.score k).map (W.place k)) A.a :=
  b.congr (congrArg _ (funext fun _ => by simp [Stage.lane, hereAt])) (by simp [hereAt]) rfl

/-- Intrinsic bounds. Coefficient conditions imposed only if honest. -/
structure Good (honest : Prop) (C : ℝ) (t : ℕ+) (fee : ℝ) : Prop where
  volume : mass A.X ≤ C * slow t
  stable (j) : mass (A.N.Leg j) ≤ C ∨ W.base j
  osc (k x y) : A.w k x - A.w k y ≤ C
  integral : honest → ∀ x i, IsIntegral ℤ (A.a x i)
  growth : honest → ∀ (σ : Arch U) x i, ‖σ (A.a x i)‖ ≤ Real.exp (t * fee + C)

def tensor (B : Tape U α V) : Tape U α (W.pair V) where
  X := A.X × B.X
  N := (A.N.map Sum.inl).prod (B.N.map Sum.inr)
  a x i := A.a x.1 i * B.a x.2 i
  w k x := A.w k x.1 + B.w k x.2
  score k := ((A.score k).map _).prod ((B.score k).map _)
  linear := by
    intro x
    simp only [affine]
    rw [show A.w mid x.1 = _ from A.linear x.1, show B.w mid x.2 = _ from B.linear x.2]
    ring

lemma render_tensor (B : Tape U α V) (b : Burner U D.S.Site) (d : Dial) :
    (A.tensor B).render b d = A.render b d + B.render b d := by
  unfold render
  rw [← Burner.tensor]
  refine b.congr ?_ (funext fun x => mul_add ..) rfl
  simp only [tensor, Layout.map_prod, ← Layout.map_comp]
  rfl


lemma leg_bound {J X Y : Type} [Finite X] [Nonempty X] [Finite Y]
    (N : Layout J X) (j) (f : X → Y)
    (h : ∀ x y, f x = f y → N.rel j x y) :
    mass (N.Leg j) ≤ mass Y := by
  choose g hg using N.coord_surjective j
  refine mass_inj ⟨f ∘ g, fun x y hxy => ?_⟩
  rw [← hg x, ← hg y, Layout.coord_eq_iff]
  exact h _ _ hxy

lemma leg_le {J X : Type} [Finite X] [Nonempty X] (N : Layout J X) (j) :
    mass (N.Leg j) ≤ mass X :=
  leg_bound N j id fun _ _ e => (N.coord_eq_iff ..).mp (congrArg _ e)

variable {A} {H : Prop} {C D' f g : ℝ} {t : ℕ+}

lemma Good.nonneg (a : A.Good H C t f) : 0 ≤ C := by
  obtain ⟨x⟩ := A.nonempty
  simpa using a.osc lo x x

lemma Good.tensor {B : Tape U α V}
    (a : A.Good H C t f) (b : B.Good H D' t g) :
    (A.tensor B).Good H (C+D') t (f+g) := by
  constructor
  · simpa [Tape.tensor, add_mul] using add_le_add a.volume b.volume
  · rintro (j|j)
    · refine (a.stable j).imp (fun h => ?_) id
      refine le_trans ?_ (h.trans (le_add_of_nonneg_right b.nonneg))
      exact leg_bound _ _ (fun x => A.N.coord j x.1) (by simp [Tape.tensor, Layout.coord_eq_iff])
    · refine (b.stable j).imp (fun h => ?_) id
      refine le_trans ?_ (h.trans (le_add_of_nonneg_left a.nonneg))
      exact leg_bound _ _ (fun x => B.N.coord j x.2) (by simp [Tape.tensor, Layout.coord_eq_iff])
  · intro k x y
    simp only [Tape.tensor, add_sub_add_comm]
    exact add_le_add (a.osc ..) (b.osc ..)
  · exact fun h _ _ => (a.integral h ..).mul (b.integral h ..)
  · intro h σ x i
    simp only [Tape.tensor, map_mul, norm_mul]
    rw [mul_add, add_add_add_comm, Real.exp_add]
    exact mul_le_mul (a.growth h ..) (b.growth h ..) (norm_nonneg _) (Real.exp_pos _).le

lemma Good.mono (a : A.Good H C t f) (hc : C ≤ D') (hf : f ≤ g) : A.Good H D' t g :=
  ⟨a.volume.trans (mul_le_mul_of_nonneg_right hc (slow_nn t)),
   fun j => (a.stable j).imp_left (·.trans hc),
   fun _ _ _ => (a.osc ..).trans hc,
   a.integral, fun h _ _ _ => (a.growth h ..).trans (by gcongr)⟩

lemma growth_sum {I : Type} [Fintype I] (c : I → ℂ) {r : ℝ}
    (h : ∀ i, ‖c i‖ ≤ Real.exp r) :
    ‖∑ i, c i‖ ≤ Real.exp (r + mass I) := by
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.exp_add, mul_comm]
  gcongr
  rw [mass, Nat.card_eq_fintype_card]
  exact Real.le_exp_log _

lemma empty (W : Stage D θ) :
    ∃ A : Tape U α W, A.Good H 0 t 0 ∧ ∀ b d, A.render b d = 0 := by
  refine ⟨⟨Unit, Layout.subsingle .., fun _ _ => 1, fun _ _ => 0,
      fun _ => .const _ _, by simp [affine]⟩,
    ⟨by simp [mass], fun j => .inl ((leg_le ..).trans (by simp [mass])),
     by simp, fun _ _ _ => isIntegral_one, by simp⟩, fun b d => ?_⟩
  simp only [render]
  rw [← post_zero]
  exact mint_eq (.refl _) (fun _ _ _ _ => trivial) (by simp [b.zero]; rfl) (by simp)

end Tape

abbrev Listing (D : Deck) (U α : Type) [Field U] :=
  ∀ (_ : ℕ+) (b : Burner U D.S.Site) (_ : Dial), Set (Ledger b.P α)
abbrev Solo (D : Deck) (U α : Type) [Field U] :=
  ∀ (_ : ℕ+) (b : Burner U D.S.Site) (_ : Dial), Ledger b.P α

/-- Uniform-trace principle for menus: any single option at any
temperature, burner and dial is realized by a controlled tape,
still realizing options for all burners and dials. -/
def Trace (θ : ℝ) (honest : Prop) (fee : ℝ) (m : Listing D U α) : Prop :=
  ∃ W : Stage D θ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t b d, ∀ u ∈ m t b d, ∃ A : Tape U α W,
      A.Good honest C t fee ∧ A.render b d = u ∧
      ∀ b' d', A.render b' d' ∈ m t b' d'

def Exact (θ : ℝ) (honest : Prop) (fee : ℝ) (m : Solo D U α) : Prop :=
  ∃ W : Stage D θ, ∃ C : ℝ, ∀ t, ∃ A : Tape U α W,
    A.Good honest C t fee ∧ ∀ b d, A.render b d = m t b d

namespace Exact

variable {m n : Solo D U α} {H : Prop} {f g : ℝ}

lemma trace (h : Exact θ H f m) : Trace θ H f (fun t b d => {m t b d}) := by
  obtain ⟨W,C,e⟩ := h
  refine ⟨W,C,(e 1).choose_spec.1.nonneg, fun t b d u hu => ?_⟩
  obtain ⟨A,h,a⟩ := e t
  exact ⟨A,h,(a b d).trans (Set.mem_singleton_iff.mp hu).symm,a⟩

lemma optional (h : Exact θ H f m) (hf : 0 ≤ f) :
    Trace θ H f (fun t b d => {0, m t b d}) := by
  obtain ⟨W,C,c,e⟩ := h.trace
  refine ⟨W,C,c, fun t b d u hu => ?_⟩
  rcases hu with rfl | hu
  · obtain ⟨A,h,a⟩ := Tape.empty (U:=U) (α:=α) (t:=t) (H:=H) W
    exact ⟨A,h.mono c hf,a b d, fun b d => .inl (a b d)⟩
  obtain ⟨A,h,p,q⟩ := e t b d u hu
  exact ⟨A,h,p, fun b d => .inr (q b d)⟩

lemma zero : Exact θ H 0 (D:=D) (U:=U) (α:=α) (fun _ _ _ => 0) :=
  ⟨⟨Empty, Empty.elim, fun j => j.elim⟩, 0, fun _ => Tape.empty _⟩

lemma add (h : Exact θ H f m) (h' : Exact θ H g n) :
    Exact θ H (f+g) (fun t b d => m t b d + n t b d) := by
  obtain ⟨W,C,a⟩ := h
  obtain ⟨V,C',b⟩ := h'
  refine ⟨W.pair V,C+C',fun t => ?_⟩
  obtain ⟨A,h,a⟩ := a t
  obtain ⟨B,h',b⟩ := b t
  exact ⟨_,h.tensor h', by simp [Tape.render_tensor,a,b]⟩

lemma sum {I : Type} {s : Finset I} {f : I → ℝ} {m : I → Solo D U α}
    (h : ∀ i, Exact θ H (f i) (m i)) :
    Exact θ H (∑ i ∈ s, f i) (fun t b d => ∑ i ∈ s, m i t b d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (θ:=θ) (H:=H) (U:=U) (D:=D) (α:=α))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma pull (h : Exact θ H f m) (p : β → α) :
    Exact θ H f (fun t b d => pre p (m t b d)) := by
  obtain ⟨W,C,a⟩ := h
  refine ⟨W,C, fun t => ?_⟩
  obtain ⟨A,h,a⟩ := a t
  refine ⟨{ A with a := fun x i => A.a x (p i) },
    ⟨h.volume, h.stable, h.osc,
      fun k _ _ => h.integral k .., fun k _ _ _ => h.growth k ..⟩, fun b d => ?_⟩
  simp only [← a, Tape.render, Burner.pre_burn]

lemma replicate (h : Exact θ H f m) (n : ℕ) :
    Exact θ H (n*f) (fun t b d => repeatBy (Fin n) (m t b d)) := by
  rw [show (n:ℝ)*f = ∑ _ : Fin n, f by simp]
  exact sum fun i => h.pull (fun x : Fin n → α => x i)

lemma hidden [Finite β] {m : Solo D U (α × β)}
    (h : Exact θ H f m) : Exact θ H f (fun t b d => hide (m t b d)) := by
  let := Fintype.ofFinite β
  obtain ⟨W,C,a⟩ := h
  refine ⟨W,C+mass β, fun t => ?_⟩
  obtain ⟨A,h,a⟩ := a t
  have h' := h.mono (le_add_of_nonneg_right (mass_nn β)) le_rfl
  refine ⟨{ A with a := fun x i => ∑ j, A.a x (i,j) },
    ⟨h'.volume, h'.stable, h'.osc,
      fun k _ _ => IsIntegral.sum _ fun _ _ => h.integral k .., ?_⟩, fun b d => ?_⟩
  · intro k σ x i
    simp only [map_sum]
    rw [← add_assoc]
    exact Tape.growth_sum _ fun _ => h.growth k ..
  · simp only [← a, Tape.render, Burner.hide_burn]

end Exact

open scoped Pointwise

variable {H : Prop} {f g : ℝ} {m n : Listing D U α}

lemma Trace.zero : Trace θ H 0 (D:=D) (U:=U) (α:=α) (fun _ _ _ => 0) :=
  Exact.zero.trace

lemma Trace.add (h : Trace θ H f m) (h' : Trace θ H g n) :
    Trace θ H (f+g) (fun t b d => m t b d + n t b d) := by
  obtain ⟨W,C,c,a⟩ := h
  obtain ⟨V,C',c',p⟩ := h'
  refine ⟨W.pair V,C+C',add_nonneg c c',fun t b d u hu => ?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := hu
  obtain ⟨A,h,rfl,a⟩ := a t b d u hu
  obtain ⟨B,h',rfl,p⟩ := p t b d v hv
  refine ⟨_,h.tensor h',A.render_tensor ..,fun b d => ?_⟩
  rw [Tape.render_tensor]
  exact Set.add_mem_add (a b d) (p b d)

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
