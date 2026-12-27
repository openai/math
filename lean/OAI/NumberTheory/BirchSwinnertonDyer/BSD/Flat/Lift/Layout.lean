module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Probe

/-!
# The spatial layout problem

An abstract combinatorial grid lemma remains after all the geometric
inputs: we isolate it as "Meshes" here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open Topology

variable {U : Type} [Fintype U] [DecidableEq U]
variable {P V I R N : Type}

abbrev Coord (U : Type) := U → ℝ

def pulses (lab : Coord U → P) (s : Coord U) (u : U) :=
  lab (s + Pi.single u 1)

/-- Data describing a grid at zoom J. Coarse labels come from
lab; marks are fixed once, not depending on J.

W is the simplex size; C charges for one repaired tile.
L: actual tile layouts on hidden indices; A: repairs; S: pulse shifts.
I,R,N index them respectively. -/
structure Layout [Fintype I] [Fintype R] [Fintype N]
    (W C : ℝ) (marks : Finset (Coord U)) (lab : Coord U → P)
    (J : ℕ) (pos : V → Coord U)
    (L : I → U → V) (A : R → U → P ⊕ V) (S : N → marks) : Prop where
  ne : 0 < Fintype.card N
  card : Fintype.card I = Fintype.card N * J
  rare : Fintype.card R * C ≤ (Fintype.card N : ℝ)
  aligned : Aligned
    (drops (fun i ↦ Sum.inr ∘ L i) + drops A)
    (drops (fun j ↦ Sum.inl ∘ pulses lab (S j)))
  tile i : ∃ x, Fits (W - (J:ℝ)⁻¹) x ∧
    ∀ u, pos (L i u) = x + Pi.single u (J:ℝ)⁻¹
  repair i : ∃ x ∈ marks, ∃ v, Fits W x ∧ Fits W (pos v) ∧
    (∀ u, x u ≤ pos v u ∧ pos v u ≤ x u + 1) ∧
    ∀ u, A i u = .inl (lab x) ∨ A i u = .inr v

def HasLayout (W C : ℝ) (marks : Finset (Coord U)) (lab : Coord U → P) (J : ℕ) :=
  ∃ (V I R N : Type) (_ : Finite V) (_ : Fintype I) (_ : Fintype R) (_ : Fintype N)
    (pos : V → Coord U) (L : I → U → V) (A : R → U → P ⊕ V) (S : N → marks),
    Layout W C marks lab J pos L A S

variable (U) in
def Meshes :=
  ∀ C : ℝ, 1 ≤ C → ∃ (W : ℝ) (_ : 0 < W) (marks : Finset (Coord U)),
    ∀ (P : Type) (lab : Coord U → P), ∀ J : ℕ, 0 < J →
      HasLayout W C marks lab J

/-! ### Boundary quality -/

variable {K : Type} [Field K]

structure Ready (H : TF U K) (tests upper : Finset (Ten U K)) (ε : ℝ)
    (radius : U → ℝ) (W : ℝ) (marks : Finset (Coord U))
    (lab : Coord U → P) (c : Option U → P) (G : TF P K) : Prop where
  tracks : Tracks G (fun j : marks ↦ pulses lab j) H tests ε
  price : Controls H upper W (G.pull (c ∘ some))
  length u : G.dist (c none) (c (some u)) ≤ W * radius u
  coarse x : x ∈ marks → Aligns G W (weights W x) c (lab x)

variable {H : TF U K} {tests upper : Finset (Ten U K)} {ε W : ℝ}
  {radius : U → ℝ} {marks : Finset (Coord U)}

lemma Ready.push {Q : Type} {G : TF Q K} (f : P → Q) {lab c}
    (h : Ready H tests upper ε radius W marks lab c (G.pull f)) :
    Ready H tests upper ε radius W marks (f ∘ lab) (f ∘ c) G := by
  refine ⟨h.tracks.push f id, ?_,fun u ↦ ?_,
    fun x hx ↦ (h.coarse x hx).push f⟩
  · simpa using! h.price
  · simpa using h.length u

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] {F : TF E K}

lemma boundary (h : MinFlat F) (he : 0 < ε) (hw : 0 < W)
    (o : U → E) (tests upper : Finset (Ten U K)) (marks : Finset (Coord U)) :
    ∃ (P : Type) (_ : Finite P) (_ : Nonempty P)
      (lab : Coord U → P) (c : Option U → P)
      (w : ℝ) (_ : 0 < w) (G : TestPoint P K w),
      ∀ᶠ H in 𝓝 G.F, Ready (F.pull o) tests upper ε (fun u ↦ ‖o u‖+1)
        W marks lab c H := by
  let lab (x : Coord U) := ∑ u, x u • o u
  let c (v : Option U) := v.elim 0 (fun u ↦ W • o u)
  have tr := tracks_near h he o (fun x : marks ↦ pulses lab x) tests (fun x ↦ by
    refine ⟨lab x, fun u ↦ ?_⟩
    simp [pulses,lab,Pi.single_apply,add_smul,
      Finset.sum_add_distrib,ite_smul, add_comm])
  have cp : ∀ᶠ G in 𝓝 F, Controls (F.pull o) upper W (G.pull (c ∘ some)) := by
    refine (eventually_all_finset _).mpr (fun z _ ↦
      near_le ((TF.continuous_real z).comp (TF.continuous_pull _)) continuous_const ?_)
    have d := h.dilate hw (z.push o)
    rw [Ten.push_push] at d
    change F.real (z.push (c ∘ some)) = _ at d
    rw [TF.pull_real,TF.pull_real,d]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hw
  have cl u : ∀ᶠ G in 𝓝 F, G.dist (c none) (c (some u)) ≤ W*(‖o u‖+1) := by
    refine near_le (by fun_prop) continuous_const ?_
    simp [h.dist _ _,c,norm_smul,hw, abs_of_pos hw]
  have ca x : ∀ᶠ G in 𝓝 F, Aligns G W (weights W x) c (lab x) := by
    refine aligns_near h.dist hw (weights_sum ..) ?_
    simp [Fintype.sum_option,c,lab,weights,Finset.smul_sum,smul_comm W]
  have r : ∀ᶠ G in 𝓝 F, Ready (F.pull o) tests upper ε (fun u ↦ ‖o u‖+1) W marks lab c G := by
    filter_upwards [tr,cp,eventually_all.mpr cl,
      (eventually_all_finset marks).mpr (fun x _ ↦ ca x)]
      with G t p l a using ⟨t,p,l,a⟩
  obtain ⟨_,_,_,f,_,k,_,g⟩ := clip h r
  exact ⟨_,_,‹_›,_,_,_,k,_,g.mono (fun _ b ↦ b.push f)⟩

end

variable [Finite P] [Nonempty P]
variable [Fintype I] [Fintype R] [Fintype N]
variable {C w : ℝ} {lab : Coord U → P} {c : Option U → P}
  {J : ℕ} {pos : V → Coord U} {L : I → U → V} {A : R → U → P ⊕ V} {S : N → marks}

namespace Layout

omit [Finite P] [Nonempty P] in
lemma few (p : Layout W C marks lab J pos L A S) (h : 1 ≤ C) :
    Fintype.card R ≤ Fintype.card N := by
  exact Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) h).trans p.rare)

variable [NumberField K]

lemma high [Nonempty U] [Finite V]
    (p : Layout W C marks lab J pos L A S) (e : 0 < ε) {t : Ten U K}
    (test : ∀ R : TF U K, R.Modular →
      (∀ z ∈ tests, R.real z ≤ H.real z + fee U * ε) →
      (∀ u v, |R.dist u v - H.dist u v| ≤ fee U * ε) → H.real t - 1 ≤ R.real t)
    {G : TF (P ⊕ V) K} (gm : G.Modular)
    (h : Ready H tests upper ε radius W marks lab c (G.pull Sum.inl)) :
    Fintype.card N * (H.real t - 1) ≤
      bill t G (fun i ↦ Sum.inr ∘ L i) + bill t G A := by
  have q := lower e test gm (h.tracks.push Sum.inl S) p.ne
    ((drops_mass _).add (drops_mass _)) p.aligned
  simpa only [LinearMap.add_apply,drops_apply] using! q

lemma near
    (p : Layout W C marks lab J pos L A S) (hw : 0 < W)
    {t : Ten U K} (charge : (1 + ∑ u, radius u) * toll t ≤ C)
    (F : TestPoint P K w)
    (h : Ready H tests upper ε radius W marks lab c F.F)
    (positive : ∀ u, 0 ≤ radius u) :
    ∃ G : TF (P ⊕ V) K, G.Triv ∧ G.pull Sum.inl = F.F ∧
      (∀ i, Controls H upper (J:ℝ)⁻¹ (G.pull (Sum.inr ∘ L i))) ∧
      bill t G A ≤ (Fintype.card N : ℝ) := by
  obtain ⟨B,b⟩ := augment F.mod
  let f := Sum.elim particle (fun v ↦ cone c W (pos v))
  refine ⟨_,(b.mod.pull f).triv,
    (TF.pull_pull ..).trans b.extends',fun i z hz ↦ ?_,?_⟩
  · obtain ⟨x,fit,g⟩ := p.tile i
    have l : f ∘ (Sum.inr ∘ L i) = (fun u ↦ cone c W (x+Pi.single u (J:ℝ)⁻¹)) :=
      funext fun u ↦ by simp [f,g]
    refine le_of_mul_le_mul_left ?_ hw
    change W * job (B.pull f) z _ ≤ _
    rw [job_pull,l,mul_left_comm W (J:ℝ)⁻¹]
    exact (cone_job z b c hw fit (by positivity)).trans
      (mul_le_mul_of_nonneg_left (h.price z hz) (by positivity))
  · have cost i : job (B.pull f) t (A i) ≤ C := by
      obtain ⟨x,xm,v,fx,fy,xy,alt⟩ := p.repair i
      rw [job_pull]
      refine (job_ball b.mod.triv t (particle (lab x)) (fun u ↦ ?_)).trans charge
      rcases alt u with e|e <;> rw [Function.comp_apply, e]
      · simpa [f] using (add_nonneg zero_le_one
          (Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ positive i)))
      · refine (B.dist_triangle _ (cone c W x) _).trans (add_le_add ?_
          (cone_close b c h.length hw fx.1 fy.2 xy))
        rw [B.dist_comm]
        exact (h.coarse x xm).dist hw fx.weights (weights_sum ..) b
    refine (Finset.sum_le_sum (fun i _ ↦ cost i)).trans ?_
    simpa using p.rare

omit [NumberField K] in
lemma far (p : Layout W C marks lab J pos L A S) (hc : 1 ≤ C) (hw : 0 < w)
    (F : TestPoint P K w) (t : Ten U K) :
    ∃ G : TF (P ⊕ V) K, G.Triv ∧ G.pull Sum.inl = F.F ∧
      (∀ i, Controls H upper 0 (G.pull (Sum.inr ∘ L i))) ∧
      bill t G A ≤ (Fintype.card N : ℝ) * (w * toll t) := by
  let x : P := Classical.ofNonempty
  let f := Sum.elim id (fun _ : V ↦ x)
  refine ⟨_,(F.mod.pull f).triv,
    (TF.pull_pull ..).trans (TF.pull_id _), fun i z _ ↦ ?_,?_⟩
  · rw [TF.pull_pull, TF.pull_real, zero_mul]
    exact (price_const F.mod.triv z x).le
  · have cost i : job (F.F.pull f) t (A i) ≤ w*toll t := by
      rw [job_pull]
      exact job_ball F.mod.triv t x (fun _ ↦ (TF.dist_le_full ..).trans_eq F.width)
    refine (Finset.sum_le_sum (fun i _ ↦ cost i)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.few hc))
      (mul_nonneg hw.le (toll_nonneg _))

end Layout

variable [NumberField K] {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] {F : TF E K}

lemma boost_of_meshes [Nonempty U] (g : Meshes U) (h : MinFlat F) (o : U → E)
    (t : Ten U K) (d : Detects (F.pull o) t) (Z) :
    Boosts (F.pull o) t Z := by
  obtain ⟨tests,δ,d,test⟩ := d
  let ε := δ / fee U
  have p : 0 < fee U := lt_of_lt_of_le zero_lt_one fee_one
  have e : 0 < ε := div_pos d p
  rw [← show fee U * ε = δ from mul_div_cancel₀ _ p.ne'] at test
  let r u := ‖o u‖ + 1
  let C := max 1 ((1 + ∑ u, r u) * toll t)
  have hc : 1 ≤ C := le_max_left ..
  obtain ⟨W,w0,marks,k⟩ := g C hc
  obtain ⟨P,_,_,lab,c,w,wp,G,g⟩ := boundary h e w0 o tests Z marks
  let S := {H | Ready (F.pull o) tests Z ε r W marks lab c H}
  refine ⟨_,_,‹_›,_,wp,G,S,g,w*toll t,fun J j ↦ ?_⟩
  obtain ⟨V,I,R,N,_,_,_,_,pos,L,A,s,m⟩ := k P lab J j
  refine ⟨P ⊕ V,I,R,inferInstance,_,_,_,Sum.inl,
    (fun i ↦ Sum.inr ∘ L i), A, m.ne,m.card,m.few hc,
    fun H h r ↦ m.high e test h r,fun H ↦ ?_⟩
  by_cases hv : H.F ∈ S
  · simp only [cap,_root_.ite_eq_left hv,mul_one]
    exact m.near w0 (le_max_right ..) H hv (fun u ↦ by unfold r; positivity)
  · simp only [cap,_root_.ite_eq_right hv]
    exact m.far hc wp H t

theorem height_of_meshes [Places K]
    (g : ∀ (U : Type) [Fintype U] [Nonempty U] [DecidableEq U], Meshes U)
    (h : MinFlat F) :
    F.GlobalCondition := by
  classical
  refine height_of_boosts h.mod.triv (fun _ _ _ ↦ boost_finite h ?_)
  intro U _ _ o
  exact boost_of_meshes (g U) h o

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
