module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Stars

/-!
# Sky over embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

set_option autoImplicit false

namespace Blackboard
open CategoryTheory Common P2
variable {F : Type} [Field F] [NumberField F] (G : GS F) [G.IsAV]
  {ι : Type} [Fintype ι] (u : G.space ⟶ PS F ι) [Mono u]

omit [NumberField F] in
private lemma complex_sky (ρ : F →+* ℂ) :
    ∃ L : ℝ, ∃ p : Sky (G.pt ρ) ι (2*G.dim) L,
      p.proj = u.app ρ ∧ Function.Injective p.pos := by
  let v : (G.bc ρ).space ⟶ PS ℂ ι := u.bc ρ
  have : Mono v := (Sch.mono_iff_app v).mpr
    (fun f => (Sch.mono_iff_app u).mp inferInstance _)
  obtain ⟨pos,c,hi,-,h⟩ := torus_coords v (n := 2 * G.dim) (by rw [GS.dim_bc])
  exact ⟨c, { proj := u.app ρ, pos, gap_le := fun _ _ => (h _ _).1,
              dist_le := fun _ _ => (h _ _).2 }, rfl, hi⟩

lemma algebraic_sky (a : F →+* Qbar) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ σ : Qbar →+* ℂ, ∃ p : Sky (G.pt a) ι (2*G.dim) L,
      (∀ x, p.proj x = PS.Point.map (u.app a x) σ) ∧ Function.Injective p.pos := by
  choose c p hp hi using complex_sky G u
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 C, le_max_left .., fun σ => ?_⟩
  let ρ := σ.comp a
  have hc : c ρ ≤ max 1 C := (hC (Set.mem_range_self ρ)).trans (le_max_right ..)
  let j := G.map σ (f := a) (g := ρ) rfl
  refine ⟨{ proj := (p ρ).proj ∘ j
            pos := (p ρ).pos.comp j
            gap_le := fun x y => ((p ρ).gap_le _ _).trans
              (mul_le_mul_of_nonneg_right hc dist_nonneg)
            dist_le := fun x y => ((p ρ).dist_le _ _).trans
              (mul_le_mul_of_nonneg_right hc (gap_nonneg ..)) },
    fun x => ?_, (hi ρ).comp (G.map_injective σ rfl)⟩
  dsimp only [Function.comp_apply]
  rw [hp]
  exact u.naturality ..

variable {P : Type} [AddCommGroup P] {K : Level}

def Visible (proj : P → PS.Point ι Qbar) (n : ℕ) (L : ℝ) : Prop :=
  ∀ (K : Level) (v : IPlace K), ∃ p : Sky P ι n L,
    Function.Injective p.pos ∧ ∀ x y, PS.Point.map y (algebraMap K Qbar) = proj x →
      PS.Point.map y v.complexEmbedding = p.proj x

private lemma prolong (v : IPlace K) :
    ∃ σ : Qbar →+* ℂ, σ.comp (algebraMap K Qbar) = v.complexEmbedding := by
  let := v.complexEmbedding.toAlgebra
  have : Algebra.IsAlgebraic K Qbar := .tower_top (K := ℚ) _
  let f : Qbar →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom,RingHom.ext fun x => f.commutes x⟩

lemma visible (a : F →+* Qbar) :
    ∃ L : ℝ, 1 ≤ L ∧ Visible (P := G.pt a) (u.app a) (2*G.dim) L := by
  obtain ⟨L,hL,h⟩ := algebraic_sky G u a
  refine ⟨L,hL,fun K v => ?_⟩
  obtain ⟨σ,hσ⟩ := prolong v
  obtain ⟨p,hp,hi⟩ := h σ
  refine ⟨p,hi,fun x y hy => ?_⟩
  rw [hp, ← hy, PS.Point.map_map, hσ]

/-! ## Combined lights for both grains -/

open Geo
variable {k : Knob} {s : Stage k} {Γ I : Type} [AddCommGroup Γ]
  {n : ℕ} {L : ℝ}

/-- Supply cell labels for a grain; any site set with the prescribed stride
times sites taking values among `W`. -/
def Lights (proj : P → PS.Point ι Qbar) (incl : Γ →+ P)
    {Y : Type} [AddCommGroup Y] (trans : Γ →+ Y) (b : BinGame s K Y)
    (g : Grain) (δ : ℝ) (d : ℕ) (W : I → P) : Prop :=
  ∀ (S : Type) [Finite S] (site : S → P), (∀ i, d • site i ∈ Set.range W) →
    ∃ label : S → Y, ∀ (z z' : P) (t : Γ), z'-z = incl t →
      ∀ (x y : S → PS.Point ι K),
      (∀ i, (x i).map (algebraMap K Qbar) = proj (site i + z)) →
      (∀ i, (y i).map (algebraMap K Qbar) = proj (site i + z')) →
      ∀ v, ∃ c : Cells b g label v (trans t), ∀ r a, ¬c.near r a →
        Separators v δ x y (fun i => c.source i = r) (fun i => c.target i = a)


private lemma aliases (incl : Γ →+ P) (hrange : ∀ x, x ∈ Set.range incl ↔ s.D • x = 0)
    (d : Grain → ℕ) (hd : ∀ g, d g ∣ s.D) (W : Grain → I → P) :
    ∃ w : Grain × I → P, ∀ g x, d g • x ∈ Set.range (W g) →
      ∃ t a, x = incl t + w a := by
  have h (a : Grain × I) : ∃ y : P, (∃ x : P, d a.1 • x = W a.1 a.2) →
      d a.1 • y = W a.1 a.2 := by
    by_cases h : ∃ x : P, d a.1 • x = W a.1 a.2
    · exact ⟨_,fun _ => h.choose_spec⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose w hw using h
  refine ⟨w,fun g x ⟨i,hi⟩ => ?_⟩
  have hx : s.D • (x - w (g,i)) = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
    apply dvd_trans _ (hd g)
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub]
    have : d g • w (g,i) = W g i := hw (g,i) ⟨x,hi.symm⟩
    rw [this,hi,sub_self]
  obtain ⟨t,ht⟩ := (hrange _).mpr hx
  exact ⟨t,(g,i),by rw [ht,sub_add_cancel]⟩

private lemma finite_grain : Finite Grain :=
  Finite.of_surjective (fun b : Bool => if b then Grain.fine else Grain.coarse) (by
    intro g
    cases g
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩)

theorem lights [Finite I] {proj : P → PS.Point ι Qbar} (hv : Visible proj n L)
    (m : ∀ g, Mesh s g n L) (hl : n + Nat.card (Grain × I) ≤ k.u ^ 4)
    (incl : Γ →+ P) (hi : Function.Injective incl)
    (hrange : ∀ x, x ∈ Set.range incl ↔ s.D • x = 0)
    (hc : Nat.card {x : P // s.D • x = 0} = s.D ^ n)
    (τ : Γ) (hτ : addOrderOf τ = s.r)
    (d : Grain → ℕ) (hd : ∀ g, d g ∣ s.D) (W : Grain → I → P)
    (test : Set (FPlace K)) (hne : test.Nonempty) :
    ∃ (D : Dial s) (trans : Γ →+ D.Y) (bins : IPlace K → D.Bin) (b : BinGame s K D.Y),
      trans τ = D.tick 1 ∧ (∀ v, b.bin v = (bins v).read) ∧ b.test = test ∧
      ∀ g, Lights proj incl trans b g (1/(m g).m) (d g) (W g) := by
  have := finite_grain
  have hc' : Nat.card Γ = s.D ^ n := by
    rw [Nat.card_congr (Equiv.ofInjective _ hi),
      Nat.card_congr (Equiv.subtypeEquivRight hrange),hc]
  obtain ⟨w,hw⟩ := aliases incl hrange d hd W
  obtain ⟨D,hD⟩ := star_dial hτ n hc' hl incl w
  choose p hp he using hv K
  choose i hi' using fun v => (p v).primitive (s := s) (incl τ) (by
    rw [addOrderOf_injective _ (hp v),addOrderOf_injective _ hi,hτ])
  let V (v) := Classical.choice (hD _ (hi' v))
  let b : BinGame s K D.dial.Y := ⟨fun v => (V v).bin.read,test,hne⟩
  refine ⟨D.dial,D.trans,fun v => (V v).bin,b,D.tick_eq,fun _ => rfl,rfl,?_⟩
  intro g S _ site hs
  choose t a ha using fun j => hw g _ (hs j)
  refine ⟨fun j => D.tag (t j) (a j),
    fun z z' x hx r t' hr ht v => star_cells (m g) b v (p v)
      (V v).angle (V v).read_eq (i v) _ site ?_ _ z z'
      (by rw [hx]; exact (V v).trans_eq x) r t'
      (fun j => he v _ _ (hr j)) (fun j => he v _ _ (ht j))⟩
  intro j
  rw [ha]
  exact (V v).tag_le (t j) (a j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
