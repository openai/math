module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Two
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic

/-!
# Joint degree: base system and flags
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Energy.Two

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {β : Beta} {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  {L : Type*} [RankLat L]
  {d : Deg L (β.Form R)} {g : Deg L ((1 : Beta).Form S)}

local notation "J" => Form (dims β R S)
local notation "L₁" => β.Form R
local notation "L₂" => Beta.Form 1 S

section Flag

lemma finReg {x} : (degree d g).FinReg x ↔ d.FinReg x ∧ g.FinReg x :=
  ⟨fun h => ⟨⟨h.simple, fun t => (h.reg t).1⟩,
    ⟨h.simple, fun t => (h.reg t).2⟩⟩,
   fun ⟨h,k⟩ => ⟨h.simple, fun t => ⟨h.reg t, k.reg t⟩⟩⟩

lemma slab (x) (t) :
    (degree d g).slab x t = both (d.slab x t) (g.slab x t) := by
  by_cases h : t ≤ 0 <;> apply ext <;> simp [Deg.slab, deg_degree, h]

open MeasureTheory Filter

lemma adm {x} : (degree d g).Adm x ↔ d.Adm x ∧ g.Adm x := by
  constructor
  · intro h
    refine ⟨⟨h.ae.mono fun _ hx => hx.1, ?_⟩, ⟨h.ae.mono fun _ hx => hx.2, ?_⟩⟩
    · simpa only [slab, fst_both] using fst.integrable_comp h.integrable
    · simpa only [slab, snd_both] using snd.integrable_comp h.integrable
  · rintro ⟨h,k⟩
    refine ⟨h.ae.and k.ae, ?_⟩
    rw [funext (slab x)]
    simp_rw [← inl_add_inr]
    exact ((inl S).integrable_comp h.integrable).add ((inr β R).integrable_comp k.integrable)

lemma fd {x} (h : (degree d g).Adm x) :
    (degree d g).fd x = both (d.fd x) (g.fd x) := by
  unfold Deg.fd
  apply ext
  · rw [fst_both]
    simpa only [slab, fst_both] using (fst.integral_comp_comm h.integrable).symm
  · rw [snd_both]
    simpa only [slab, snd_both] using (snd.integral_comp_comm h.integrable).symm

lemma chainReg {c} :
    (degree d g).ChainReg c ↔ d.ChainReg c ∧ g.ChainReg c :=
  ⟨fun h => ⟨⟨fun i => (h.lo i).1, fun i => (h.hi i).1⟩,
      ⟨fun i => (h.lo i).2, fun i => (h.hi i).2⟩⟩,
   fun ⟨h,k⟩ => ⟨fun i => ⟨h.lo i, k.lo i⟩, fun i => ⟨h.hi i, k.hi i⟩⟩⟩

end Flag

lemma eBase (hd : d.EBase) (hg : g.EBase) :
    (degree d g).EBase where
  top := ⟨hd.top, hg.top⟩
  bot := ⟨hd.bot, hg.bot⟩
  deg_bot := by apply ext <;> simp [deg_degree, hd.deg_bot, hg.deg_bot]
  inf hx hy := ⟨hd.inf hx.1 hy.1, hg.inf hx.2 hy.2⟩
  sup hx hy := ⟨hd.sup hx.1 hy.1, hg.sup hx.2 hy.2⟩
  supermod hx hy := by
    rw [le_iff]
    simp only [map_add, deg_degree, fst_both, snd_both]
    exact ⟨hd.supermod hx.1 hy.1, hg.supermod hx.2 hy.2⟩

lemma eGrowth (hd : d.EGrowth) (hg : g.EGrowth) :
    (degree d g).EGrowth where
  toEBase := eBase hd.toEBase hg.toEBase
  growth := by
    obtain ⟨a,ha⟩ := hd.growth
    obtain ⟨b,hb⟩ := hg.growth
    refine ⟨max a b, fun x hx => ?_⟩
    rw [fd ((eBase hd.toEBase hg.toEBase).adm hx), le_iff]
    simp only [fst_both, snd_both, map_smul, fst_one, snd_one]
    obtain ⟨hx₁,hx₂⟩ := finReg.mp hx
    refine ⟨(ha x hx₁).trans ?_, (hb x hx₂).trans ?_⟩ <;>
      exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simp)
        (size_nonneg x)) zero_le_one

lemma eClosed (hd : d.EClosed) (hg : g.EClosed) :
    (degree d g).EClosed := by
  unfold Deg.EClosed at *
  let f : L × J → L × L₁ := fun p => (p.1, fst p.2)
  let k : L × J → L × L₂ := fun p => (p.1, snd p.2)
  convert ((hd.preimage (show Continuous f by unfold f; fun_prop)).inter
    (hg.preimage (show Continuous k by unfold k; fun_prop))) using 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred, reg_degree, deg_degree,
    le_iff, fst_both, snd_both, f, k]
  exact and_and_and_comm

lemma eSystem (hd : d.ESystem) (hg : g.ESystem) :
    (degree d g).ESystem :=
  ⟨eGrowth hd.toEGrowth hg.toEGrowth, eClosed hd.closed hg.closed⟩

omit [RankLat L] in
lemma sub_test_inl (d : Deg L L₁) (g : Deg L L₂) (x : L₁) :
    ((degree d g).test (inl S x)).Subdegree (d.test x) where
  reg hx := hx.1
  eq _ := test_inl_val d g x _

omit [RankLat L] in
lemma sub_test_inr (d : Deg L L₁) (g : Deg L L₂) (x : L₂) :
    ((degree d g).test (inr β R x)).Subdegree (g.test x) where
  reg hx := hx.2
  eq _ := test_inr_val d g x _

end OAI.NumberTheory.BSD.RADCOM.Energy.Two
