module

public import OAI.NumberTheory.Langlands.FiniteRS.Couple
public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
public import OAI.NumberTheory.Langlands.FiniteRS.Boxes.RegularBoxes
public import OAI.NumberTheory.Langlands.FiniteRS.RowPlus
import OAI.NumberTheory.Langlands.ParabolicLemmas

/-! # Coordinated tests for the chart comparison -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ} {ψ : AddCharacter K}


/-- Allowed right shift. -/
structure Spot (B : Boxes K m) (W : MGL (m+d) K → ℂ) (t : MGL m K) : Prop where
  dg0 : dg t = 0
  stable : B.Stable t
  fixed (g : MGL (m+d) K) : W (g * ul d t) = W g

lemma Spot.mul {B : Boxes K m} {W : MGL (m+d) K → ℂ} {t u : MGL m K}
    (ht : Spot B W t) (hu : Spot B W u) : Spot B W (t*u) where
  dg0 := by rw [dg_mul,ht.dg0,hu.dg0,add_zero]
  stable := fun i x => by rw [Units.val_mul, ← Matrix.mulVec_mulVec, ht.stable,hu.stable]
  fixed := fun g => by rw [map_mul, ← mul_assoc,hu.fixed,ht.fixed]

lemma spot_near {B : Boxes K m} {W : MGL (m+d) K → ℂ} (hB : B.Regular) (hW : Wave ψ W) :
    ∀ᶠ t in 𝓝 1, Spot B W t := by
  have t := (continuous_ul (d:=d)).tendsto (1 : MGL m K)
  rw [map_one] at t
  filter_upwards [hB,t.eventually hW.sm,lc_dg.eventually_eq 1] with u hu hf hd
  exact ⟨hd.trans dg_one,hu,hf⟩


variable [MeasurableSpace K] [BorelSpace K] {k : ℕ} {B : Boxes K (k+1)}
  {W : MGL (k+1+d) K → ℂ} {V Z : MGL (k+1) K → ℂ}
  {Φ : (Fin (k+1) → K) → ℂ}

structure Aim (ψ : AddCharacter K) (B : Boxes K (k+1)) (W : MGL (k+1+d) K → ℂ)
    (V Z : MGL (k+1) K → ℂ) (Φ : (Fin (k+1) → K) → ℂ) : Prop where
  wave : Wave ψ W
  one : W 1 = 1
  couple : Couple ψ V Z
  tiny : Tiny (chop Z) (fun h => Spot B W (ul 1 h) ∧ V (ul 1 h) = 1 ∧ dg h = 0)
  bump : Bump (vec ψ) Φ
  row : ∃ t, Measurable t ∧ ∀ y, Φ y ≠ 0 →
    RowOK t y ∧ Spot B W (t y) ∧ ∀ g, Z (g * t y) = Z g

lemma Aim.link_ne (a : Aim ψ B W V Z Φ) : link ψ V Z 1 ≠ 0 :=
  a.couple.link_nonzero a.tiny (fun _ h => h.2.1)

variable {π : SmRep (MGL (k+1+d) K)} {σ τ : SmRep (MGL (k+1) K)}


lemma aim [Analysis] (hp : Generic ψ π) (hs : Generic ψ σ) (ht : Generic ψ⁻¹ τ)
    (he : σ.IsIso τ.dual) :
    ∃ W ∈ Whittaker ψ π, ∃ V ∈ Whittaker ψ σ, ∀ B : Boxes K (k+1), B.Regular →
      ∃ Z Φ, Aim ψ B W V Z Φ ∧ Tests ψ π τ W Z Φ := by
  obtain ⟨_,hL⟩ := hp.exists_wh
  obtain ⟨W,hW,h1⟩ := wh_one hL
  obtain ⟨V,hV,hv,hex⟩ := choose_couple hs ht he
  refine ⟨W,hW,V,hV,fun B hB => ?_⟩
  have sp := spot_near hB (wave_of_mem hW)
  have u := (continuous_ul (d:=1)).tendsto (1 : MGL k K)
  rw [map_one] at u
  have near : ∀ᶠ h in 𝓝 1, Spot B W (ul 1 h) ∧ V (ul 1 h) = 1 ∧ dg h = 0 := by
    filter_upwards [u.eventually sp, u.eventually ((Whittaker_locallyConstant hV).eventually_eq 1),
      lc_dg.eventually_eq 1] with h s v d using ⟨s,v.trans hv,d.trans dg_one⟩
  obtain ⟨Z,hZ,c,tiny⟩ := hex _ near
  obtain ⟨t,r⟩ := exists_localRow (K:=K) (n:=k+1)
  obtain ⟨Φ,b,e⟩ := bump (vec ψ) (r.ok.and (r.tends.eventually (sp.and c.right.sm)))
  exact ⟨Z,Φ,⟨wave_of_mem hW,h1,c,tiny,b,t,r.meas,e⟩,hW,hZ,.inl ⟨b.lc,b.compact⟩⟩


omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
lemma row_ul (h : MGL k K) (t : MGL (k+1) K) :
    lastRow (ul 1 h * t) = lastRow t :=
  lastRow_mul_of_mem_mirab (embedUL_mem_mirab _ _ (by omega)) _

private lemma at_row (a : Aim ψ B W V Z Φ) (b : Tests ψ π τ W Z Φ) (s : ℂ)
    {t : MGL (k+1) K} (ht : Spot B W t) (hz : ∀ g, Z (g*t) = Z g) (h) :
    primal W Z Φ s (ul 1 h * t) = Φ (lastRow t) * (V (ul 1 h) * Z (ul 1 h)) := by
  by_cases he : Z (ul 1 h) = 0
  · simp [primal,hz,he]
  obtain ⟨u,h,⟨sp,hv,_⟩,_,rfl⟩ := a.tiny h he
  have hu : ul 1 u.val ∈ unip (k+1) K := (embedUL_mem_unip ..).mpr u.prop
  have via := a.couple.via_unip u h 1
  simp only [mul_one] at via
  have hw : W (embedUL (Nat.le_add_right _ d) (ul 1 h * t)) = 1 := by
    simpa using ((sp.mul ht).fixed 1).trans a.one
  rw [via,map_mul,mul_assoc,b.primal_inv s hu,primal,row_ul,hw,hz,hv,nu_dg,(sp.mul ht).dg0]
  simp [mul_comm]


lemma Aim.primalZ_eq [Jacobian K] (a : Aim ψ B W V Z Φ) (b : Tests ψ π τ W Z Φ) :
    primalZ (dQ ψ) W Z Φ = Mer.const (link ψ V Z 1) := by
  obtain ⟨t,m,r⟩ := a.row
  have full (s : ℂ) : ∫ g, primal W Z Φ s g ∂plus (dQ ψ) = link ψ V Z 1 := by
    have hs : MeasurableSet (Function.support Φ) :=
      a.bump.lc.continuous.measurable (measurableSet_singleton _).compl
    rw [row_factor ψ m hs (fun y hy => (r y hy).1)
      (b.primal_lc s).continuous.measurable (b.primal_inv s) Φ (fun h => V (ul 1 h)*Z (ul 1 h)),
      a.bump.integral,one_mul,integral_plus,Couple.link_one]
    · refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      by_cases he : Z (ul 1 h) = 0
      · simp [he]
      · obtain ⟨u,h,⟨_,_,hd⟩,_,rfl⟩ := a.tiny h he
        dsimp only
        rw [nu_dg,dg_mul,dg_unip u.prop,hd,add_zero,zpow_zero,one_mul]
    · intro g hg
      simp [primal, Function.notMem_support.mp hg]
    · exact fun _ => Function.notMem_support.mp
    · intro y hy h
      obtain ⟨⟨hr,_⟩,ht,hz⟩ := r y hy
      exact (at_row a b s ht hz h).trans (by rw [hr])

  refine cont_eq right_neBot (Eventually.of_forall fun s => ?_)
  let n : ℂ := ((k+1 : ℕ) : ℂ)
  have eq : ∫ g, primal W Z Φ s g ∂dQ ψ = link ψ V Z 1 := by
    rw [← full (s-n),integral_plus]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only [primal]
    rw [show s-d/2 = n + (s-n-d/2) by ring, nu_add]
    unfold n
    ac_rfl
  refine ⟨?_, Mer.const_mem_Reg _ _, eq.symm⟩
  by_contra hi
  exact a.link_ne (eq.symm.trans (integral_undef hi))

end OAI.NumberTheory.Langlands.FiniteRS
