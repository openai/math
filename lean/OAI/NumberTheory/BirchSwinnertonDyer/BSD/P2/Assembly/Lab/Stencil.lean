module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Station

/-! # Representing further conditions from above -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Assembly.Lab
open Primary SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    {r : Option Level → ℝ}
    (l : Lab p r)

variable {A P : Pole}

lemma cell_stencil (ha : 0 ≤ A) (hp : 0 < P) :
    ∃ (s : Finset Cell) (hs : s.Nonempty),
      (∀ c ∈ s, 0 < P c.center) ∧
      ∀ t : ℝ, A + t⁺ • P =
        A ⊔ s.sup' hs (fun c => (A c.center + t * P c.center)⁺ • c.pole) := by
  obtain ⟨_,S,-,hA,hP⟩ := A.exists_adapted₂ P
  let s := S.filter (fun c => 0 < P c.center)
  have hs : s.Nonempty := by
    by_contra! h
    apply hp.not_ge
    exact (hP.le_iff (.zero _)).mpr fun c hc => le_of_not_gt fun bad =>
      Finset.notMem_empty c (h ▸ (show c ∈ s from Finset.mem_filter.mpr ⟨hc,bad⟩))
  refine ⟨_, hs, fun _ h => (Finset.mem_filter.mp h).2,
    fun t => le_antisymm ?_ ?_⟩
  · rcases le_or_gt t 0 with h|h
    · simp [posPart_eq_zero.mpr h]
    intro x
    rcases (hp.le x).eq_or_lt with e|hx
    · simp [← e]
    obtain ⟨c,hc,hxc⟩ := hP.cover hx.ne'
    have hs' : c ∈ s :=
      Finset.mem_filter.mpr ⟨hc,(hP.constant _ hc _ hxc) ▸ hx⟩
    refine le_trans ?_ ((le_sup_of_le_right (Finset.le_sup'
      (fun c => (A c.center + t * P c.center)⁺ • c.pole) hs')) x)
    rw [Pole.add_apply,Pole.smul_apply,posPart_of_nonneg h.le,
      hA.constant _ hc _ hxc,hP.constant _ hc _ hxc,
      Pole.smul_apply,c.pole_apply_mem hxc,mul_one]
    exact le_posPart _
  · have he : A ≤ A + t⁺ • P :=
      le_add_of_nonneg_right (smul_nonneg (posPart_nonneg _) hp.le)
    refine sup_le he (Finset.sup'_le _ _ fun c hc x => ?_)
    have hc' := (Finset.mem_filter.mp hc).1
    have hx := (ha.trans he) x
    rw [Pole.smul_apply]
    by_cases h : x ∈ c.set
    · rw [c.pole_apply_mem h,mul_one,← hA.constant _ hc' _ h,← hP.constant _ hc' _ h]
      exact sup_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_posPart _) (hp.le x))) hx
    rwa [c.pole_apply_notMem h,mul_zero]

/-- From cells we can see the further score along P under prior A. -/
public lemma stencil (ha : 0 ≤ A) (hp : 0 < P)
    (G : (∀ n, Score (l.reg n).L) → Prop)
    (meet : ∀ z, G z → ∀ z', G z' → G (z ⊓ z'))
    (cell : ∀ (c : Cell), 0 < P c.center → ∀ u v,
      G (fun n => (((l.reg n).depth c.pole).shift u).scale v)) :
    ∃ z, G z ∧ ∀ᶠ n in l.u, ∀ t : ℝ,
      (z n).level t ⊓ (l.reg n).cut A = (l.reg n).cut (A + t⁺ • P) := by
  obtain ⟨s,hs,hp',h⟩ := cell_stencil ha hp
  refine ⟨_, Finset.inf'_induction hs
    (fun c n => (((l.reg n).depth c.pole).shift (-A c.center)).scale (P c.center)⁻¹)
    meet (fun c hc => cell c (hp' c hc) _ _), ?_⟩
  filter_upwards [l.growsPole A, eventually_all.mpr
    (fun c : s => l.growsPole c.1.pole)] with n hl hcl t
  let R := l.reg n
  let lev : InfHom (Score R.L) R.L := ⟨fun f => f.level t,fun _ _ => rfl⟩
  obtain ⟨⟨nn,ll⟩,inf⟩ := inf_sup' (fun p => 0 ≤ p ∧ p.AtLevel R.F) R.cut
    (fun hx hy => ⟨⟨hx.1.trans le_sup_left,hx.2.sup hy.2⟩,R.cut_sup hx.1 hx.2 hy.1 hy.2⟩)
    hs (fun c => (A c.center + t * P c.center)⁺ • c.pole)
    (fun c hc => ⟨smul_nonneg (posPart_nonneg _) c.pole_nonneg,(hcl ⟨c,hc⟩).smul _⟩)
  rw [h,R.cut_sup ha hl nn ll, inf, inf_comm, Finset.inf'_apply]
  congr 1
  change lev _ = _
  rw [map_finset_inf']
  refine Finset.inf'_congr _ rfl fun c hc => ?_
  simp [lev,R, Score.level_scale _ (inv_pos.mpr (hp' c hc)),
    add_comm,(l.reg n).depth_level c.pole_pos (hcl ⟨c,hc⟩)]

end BSD.P2.Assembly.Lab

end OAI.NumberTheory.BirchSwinnertonDyer
