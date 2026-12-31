module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BearingSplit
import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Thermal
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Prism.Setup.Prism

/-!
# Rank closure
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function Filter CMP
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime] {E : Point} {W : Nominal E.R}

lemma rank_seqTower (s : W.Scale) (e : W.Exact) (r : ℕ) :
    Rank.Has E p ((e.seqTower p (Fin r)).L p) r := by
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have len : E.length ((e.seqTower p (Fin r)).X 1) = ENNReal.ofReal (r * Real.log p) :=
    (s.length _).trans <| by rw [logCard, digits.card]; simp [Real.log_pow]
  have hf := e.seqTower_flat p (Fin r)
  have ht : (e.seqTower p (Fin r)).Thin p :=
    ⟨hf.1, fun _ => s.stone _, len ▸ ENNReal.ofReal_ne_top⟩
  have slope : (e.seqTower p (Fin r)).slope p = r := by
    rw [Tower.slope, Rank.rank, ht.q, LinearMap.range_eq_top.mpr (hf.π_surjective 1),
      E.length_top, len, ENNReal.toReal_ofReal (by positivity), mul_div_cancel_right₀ _ hp.ne']
  rw [← slope]
  exact ht.rank

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ink p ι κ}
variable {B : Album W} {b : ℕ → ℝ} {S : Finset VPlace} {h : ℝ} {J : Finset ℕ}
variable (c : B.Checked b) (hs : Scene S h) (v : ↥S) (hi : I.Good S v) (hJ : 4 ≤ J.card)

include hJ in
lemma thin_exam : (c.toOperates.examTower hs v hi J).Thin p :=
  ⟨c.examTower_budget .., fun _ => c.exam_stone ..,
    c.exam_finite hs (hi.a _) (hi.l _) hJ⟩

include hJ in
lemma rank_exam :
    Rank.Has E p ((c.toOperates.examTower hs v hi J).L p) (B.rate S h v I J) ∧
      Tendsto (B.avg S h v I J) atTop (𝓝 (B.rate S h v I J)) := by
  let T := c.toOperates.examTower hs v hi J
  have t : T.Thin p := thin_exam c hs v hi hJ
  have g : Tendsto (B.avg S h v I J) atTop (𝓝 (T.slope p)) := t.tendsto_slope
  rw [Album.rate, g.limUnder_eq]
  exact ⟨t.rank, g⟩

end


public theorem bearingTheory : BearingTheory where
  converge c hs v hi hJ :=
    ⟨(rank_exam c hs v hi hJ).2, (rank_exam c hs v hi hJ).1.nonneg⟩
  sync c hs v hi hJ _ _ _ _ _ P hk hscl D hd f inj range := by
    obtain ⟨r, hr, lent⟩ := hd.sync P hk hscl
    rw [← range] at hr
    rw [lent, (rank_exam c hs v hi hJ).1.eq hr (LinearEquiv.ofInjective f inj)]
  bound := by
    intro E W B b p _ ι κ _ _ I S h J c hs v hi hJ _ _ _ _ _ P hk hscl D hd f w r
      lit hS seed range kill
    obtain ⟨A, inv, split⟩ := seed
    let s : Prism.Setup B S h v w I r :=
      ⟨c.toOperates, lit, hs, hS, hi, A, inv, split⟩
    obtain ⟨R, hR, lent⟩ := hd.sync P hk hscl
    obtain ⟨a, b, ha, hb, eq⟩ := (rank_exam c hs v hi hJ).1.rank_nullity hd.T.rank f
    have le : R ≤ b := hR.mono hb _ (Submodule.inclusion_injective range)
    have zero : f ∘ₗ (s.lift J).L p = 0 :=
      Ob.Lext fun _ => kill _ (s.reflected J _)
    have ker : Rank.Has E p (s.source.L p) r := rank_seqTower c.scale _ _
    have le' : (r : ℝ) ≤ a :=
      ker.mono ha (((s.lift J).L p).codRestrict _ fun x => DFunLike.congr_fun zero x)
        fun _ _ e => s.L_inj J (Finset.card_pos.mp (by omega)) (congrArg Subtype.val e)

    rw [lent, eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add hR.nonneg (Nat.cast_nonneg _), add_comm a]
    exact ENNReal.ofReal_le_ofReal (add_le_add le le')

end OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Filter CMP Tower
open scoped ENNReal Topology
noncomputable section

namespace Blades
variable {E : Point} (D : Blades E.R)
variable {T : Tower E.R} (g : D.T ⟶t T)

abbrev slice : Blades E.R where
  A := D.A
  B := D.B.prod T
  F := D.F
  T := D.T
  d := D.d.prod (g.comp D.o)
  f := D.f.prod 0
  o := D.o

lemma slice_valid {p : ℕ} (h : D.Valid p) (ht : T.Thin p) :
    (D.slice g).Valid p :=
  ⟨h.A,h.F,h.A_epi,h.F_epi,h.B_budget.prod ht.budget,h.B_stone.prod ht.stone,h.T⟩

lemma slice_stage (n : ℕ) :
    ((D.slice g).stage n).K = (D.stage n).K ⊓ LinearMap.ker (g.f n) := by
  ext z; constructor
  · rintro ⟨a,⟨x,h⟩,rfl⟩
    exact ⟨⟨a,⟨x, congrArg Prod.fst h⟩, rfl⟩, congrArg Prod.snd h.symm⟩
  · rintro ⟨⟨a,⟨x,h⟩,rfl⟩,e⟩
    exact ⟨a,⟨x, Prod.ext h (LinearMap.mem_ker.mp e).symm⟩, rfl⟩

lemma pair_L {R : Type} [Ring R] {U V L : Tower R} (p : ℕ)
    (f : U ⟶t V) (h : U ⟶t L) (x) :
    prodL V L p ((f.prod h).L p x) = (f.L p x, h.L p x) := by
  rw [prodL_apply, ← LinearMap.comp_apply, ← Hom.comp_L, ← LinearMap.comp_apply (f := (V.snd L).L p),
    ← Hom.comp_L]
  rfl

lemma into_slice_L (p : ℕ) {z} (hz : z ∈ (D.L p).K) (e : g.L p z = 0) :
    z ∈ ((D.slice g).L p).K := by
  obtain ⟨a,⟨x,h⟩,rfl⟩ := hz
  refine ⟨a,⟨x,?_⟩,rfl⟩
  change (D.f.prod 0).L p x = (D.d.prod (g.comp D.o)).L p a
  apply (prodL ..).injective
  rw [pair_L,pair_L,Hom.zero_L,Hom.comp_L]
  exact Prod.ext h e.symm

lemma slice_K
    {ι' : Type} {u : Ultrafilter ι'} {s : ι' → ℝ≥0∞} {μ : ι' → Cardinal.{0}}
    (P : Point.Transfer (fun _ => E) u s μ) (k : ι' → ℕ) :
    (P.grindstone (D.slice g) k).K =
      (P.grindstone D k).K ⊓ LinearMap.ker (P.lin fun i => g.f (k i)) := by
  unfold Point.Transfer.grindstone
  rw [P.hilt_K, P.hilt_K, ← P.submodule_ker, ← P.submodule_inf]
  exact congrArg P.submodule (funext fun i => D.slice_stage _ _)

end Blades

lemma mono_localizing {E : Point} {p : ℕ} [Fact p.Prime] {X Y Z : Type}
    [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    [AddCommGroup Z] [Module E.R Z] {r s : ℝ} (hy : Rank.Has E p Y r)
    (hz : Rank.Has E p Z s) {i : X →ₗ[E.R] Y} (hi : Localizes p i)
    (g : X →ₗ[E.R] Z) (h : ∀ x, g x = 0 → i x = 0) :
    r ≤ s := by
  have inv : Inverts p Z := by
    obtain ⟨_,_,_,l,_⟩ := hz
    exact l.inverts
  obtain ⟨f,hf⟩ := hi.exists_lift inv g
  refine hy.mono hz f ((injective_iff_map_eq_zero _).mpr fun y hy => ?_)
  obtain ⟨n,x,e⟩ := hi.surj y
  refine hi.inverts.cancel_zero n (e.trans (h x ?_))
  rw [← hf, ← e, map_nsmul, hy, smul_zero]

public theorem bearingSplit : BearingSplit where
  split := by
    intro E W B b p _ ι κ _ _ I S h J c hs v hi hJ _ _ _ _ _ P hk hscl D hd T g ht f w r
      lit hS seed range hit
    constructor
    · obtain ⟨R,hR,lent⟩ := hd.sync P hk hscl
      obtain ⟨a,b,ha,hb,eq⟩ := (rank_exam c hs v hi hJ).1.rank_nullity hd.T.rank f
      have le : R ≤ b := hR.mono hb _ (Submodule.inclusion_injective range)
      rw [lent, eq]
      exact ENNReal.ofReal_le_ofReal (le.trans (le_add_of_nonneg_left ha.nonneg))
    · obtain ⟨A,inv,split⟩ := seed
      let s : Prism.Setup B S h v w I r :=
        ⟨c.toOperates, lit, hs, hS, hi, A, inv, split⟩
      obtain ⟨R,hR,lent⟩ := (D.slice_valid g hd ht).sync P hk hscl
      erw [← D.slice_K, lent, ← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      have src : Rank.Has E p (s.source.L p) r := rank_seqTower c.scale _ _
      have hit' x := hit _ (s.reflected J x)
      refine mono_localizing src hR (s.source.lim.localizes p)
        ((f ∘ₗ (s.lift J).L p ∘ₗ s.source.lim.inc p).codRestrict _ fun x =>
          D.into_slice_L g p (hit' x).2.1 (hit' x).1) (fun x hx => ?_)
      apply s.L_inj J (Finset.card_pos.mp (by omega))
      rw [map_zero]
      exact (hit' x).2.2 (congrArg Subtype.val hx)
  fee c hs v hi hJ _ _ _ _ _ P hk hscl := by
    have t := thin_exam c hs v hi hJ
    rw [Thermal.cost P hk hscl t, t.rank.unique (rank_exam c hs v hi hJ).1]
  steam c hs v hi hJ _ _ _ _ _ P hk hscl :=
    Thermal.steam P hk hscl (thin_exam c hs v hi hJ)

end
end OAI.NumberTheory.Langlands.BlochKato.TP
