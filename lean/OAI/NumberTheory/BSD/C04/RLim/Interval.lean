module

public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval
public import OAI.NumberTheory.BSD.Cat.Qlen

/-!
# Duals and intervals of rank lattice ultralimits
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter OrderDual
open scoped Topology OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*}

section

variable [∀ i, ValLat (L i)] [ValLat K] [Strict K]
variable [∀ i, OrderTop (L i)] [OrderTop K]
variable (r : RLim U k L K)

lemma tendsto_qlen (x) :
    Tendsto (fun i => k i * qlen (x i)) U (𝓝 (qlen (r.lim x))) := by
  simp only [qlen, ← r.lim_top, mul_sub]
  exact (r.tendsto_len _).sub (r.tendsto_len _)

def dual : RLim U k (fun i => (L i)ᵒᵈ) Kᵒᵈ where
  lim x := toDual (r.lim (fun i => ofDual (x i)))
  surj z := ⟨fun i => toDual (r.rep (ofDual z) i), congrArg toDual (r.lim_rep _)⟩
  lim_inf _ _ := congrArg toDual (r.lim_sup ..)
  lim_sup _ _ := congrArg toDual (r.lim_inf ..)
  tendsto_len x := r.tendsto_qlen (fun i => ofDual (x i))
  nonneg := r.nonneg

lemma dual_lim (x) : r.dual.lim x = toDual (r.lim (fun i => ofDual (x i))) := rfl

end

variable [∀ i, RankLat (L i)] [RankLat K] (r : RLim U k L K)
variable {a b : ∀ i, L i} {s t : K}

def Iic (ha : r.lim a = s) : RLim U k (fun i => Set.Iic (a i)) (Set.Iic s) where
  lim x := ⟨r.lim (fun i => x i), (r.monotone fun i => (x i).prop).trans_eq ha⟩
  surj z := by
    obtain ⟨x, e, hx⟩ := r.surj_below ((show (z : K) ≤ s from z.prop).trans_eq ha.symm)
    exact ⟨fun i => ⟨_, hx i⟩, Subtype.ext e⟩
  lim_inf x y := Subtype.ext (r.lim_inf (fun i => x i) (fun i => y i))
  lim_sup x y := Subtype.ext (r.lim_sup (fun i => x i) (fun i => y i))
  tendsto_len x := r.tendsto_len (fun i => x i)
  nonneg := r.nonneg

def Ici (ha : r.lim a = s) : RLim U k (fun i => Set.Ici (a i)) (Set.Ici s) where
  lim x := ⟨r.lim (fun i => x i), ha.ge.trans (r.monotone fun i => (x i).prop)⟩
  surj z := by
    obtain ⟨x, e, hx⟩ := r.surj_above (ha.le.trans (show s ≤ (z : K) from z.prop))
    exact ⟨fun i => ⟨_, hx i⟩, Subtype.ext e⟩
  lim_inf x y := Subtype.ext (r.lim_inf (fun i => x i) (fun i => y i))
  lim_sup x y := Subtype.ext (r.lim_sup (fun i => x i) (fun i => y i))
  tendsto_len x := by
    simp only [len_Ici, mul_sub]
    exact (r.tendsto_len _).sub (ha ▸ r.tendsto_len a)
  nonneg := r.nonneg

def Icc [Fact (s ≤ t)] (hab : a ≤ b) (ha : r.lim a = s) (hb : r.lim b = t) :
    RLim U k (fun i => Set.Icc (a i) (b i)) (Set.Icc s t) where
  lim x := ⟨r.lim (fun i => x i), ha.ge.trans (r.monotone fun i => (x i).prop.1),
    (r.monotone fun i => (x i).prop.2).trans_eq hb⟩
  surj z := by
    obtain ⟨x, e, hx⟩ := r.surj_between hab (ha.le.trans z.prop.1) (z.prop.2.trans_eq hb.symm)
    exact ⟨fun i => ⟨_, hx i⟩, Subtype.ext e⟩
  lim_inf x y := Subtype.ext (r.lim_inf (fun i => x i) (fun i => y i))
  lim_sup x y := Subtype.ext (r.lim_sup (fun i => x i) (fun i => y i))
  tendsto_len x := by
    simp only [len_Icc, mul_sub]
    exact (r.tendsto_len _).sub (ha ▸ r.tendsto_len a)
  nonneg := r.nonneg

lemma coe_Iic_lim (ha : r.lim a = s) (x) : ((r.Iic ha).lim x : K) = r.lim (fun i => x i) := rfl

lemma coe_Ici_lim (ha : r.lim a = s) (x) : ((r.Ici ha).lim x : K) = r.lim (fun i => x i) := rfl

lemma coe_Icc_lim [Fact (s ≤ t)] (hab : a ≤ b) (ha : r.lim a = s) (hb : r.lim b = t) (x) :
    ((r.Icc hab ha hb).lim x : K) = r.lim (fun i => x i) := rfl

end OAI.NumberTheory.BSD.RLim
