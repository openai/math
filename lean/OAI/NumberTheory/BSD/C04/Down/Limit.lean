module

public import OAI.NumberTheory.BSD.C04.Down.Core
public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import Mathlib.Order.SupIndep

/-!
# Ultralimits of representations of a fixed age box
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

open C04

variable {I : Type*} {U : Ultrafilter I} {k : I → ℝ}
variable {L : I → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
variable {ι : Type} [Fintype ι] {h : ℝ} {a : ι → ℝ}

variable (r : RLim U k L K) (D : ∀ i, DownRep h a (L i))

/-- Representation in the limit. -/
def down : DownRep h a K where
  cut s := r.lim fun i => (D i).cut s
  cut_sup s t := by simp_rw [DownRep.cut_sup, lim_sup]
  cut_inf s t := by simp_rw [DownRep.cut_inf, lim_inf]
  len_cut s := by
    refine tendsto_nhds_unique (r.tendsto_len _) ?_
    refine (Tendsto.mul_const _ (r.tendsto_len _)).congr ?_
    intro i
    rw [(D i).len_cut s, mul_assoc]

lemma down_cut (s) : (r.down D).cut s = r.lim (fun i => (D i).cut s) := rfl

lemma down_congr {D D' : ∀ i, DownRep h a (L i)} (h : ∀ᶠ i in (U : Filter I), D i = D' i) :
    r.down D = r.down D' :=
  DownRep.ext <| funext fun s => r.lim_congr (h.mono fun i hi => by rw [hi])

/-! ## Finite joins and independence in the limit -/

variable {α : Type*}

lemma lim_iSup [Finite α] (x : α → ∀ i, L i) :
    r.lim (fun i => ⨆ j, x j i) = ⨆ j, r.lim (x j) := by
  cases nonempty_fintype α
  simpa [Finset.sup_eq_iSup] using r.lim_finset_sup Finset.univ x

lemma lim_iInf [Finite α] (x : α → ∀ i, L i) :
    r.lim (fun i => ⨅ j, x j i) = ⨅ j, r.lim (x j) := by
  cases nonempty_fintype α
  simpa [Finset.inf_eq_iInf] using r.lim_finset_inf Finset.univ x

lemma lim_biSup (P : α → Prop) [Finite (Subtype P)] (x : α → ∀ i, L i) :
    r.lim (fun i => ⨆ j, ⨆ _ : P j, x j i) = ⨆ j, ⨆ _ : P j, r.lim (x j) := by
  simpa [iSup_subtype] using r.lim_iSup (fun j : Subtype P => x j)

lemma lim_biInf (P : α → Prop) [Finite (Subtype P)] (x : α → ∀ i, L i) :
    r.lim (fun i => ⨅ j, ⨅ _ : P j, x j i) = ⨅ j, ⨅ _ : P j, r.lim (x j) := by
  simpa [iInf_subtype] using r.lim_iInf (fun j : Subtype P => x j)

lemma disjoint_lim {x y : ∀ i, L i}
    (h : ∀ᶠ i in (U : Filter I), Disjoint (x i) (y i)) :
    Disjoint (r.lim x) (r.lim y) := by
  rw [disjoint_iff, ← lim_inf, ← r.lim_bot]
  exact r.lim_congr (h.mono fun _ hi => hi.eq_bot)

lemma indep {x : α → ∀ i, L i}
    (h : ∀ᶠ i in (U : Filter I), iSupIndep (fun j => x j i)) :
    iSupIndep (fun j => r.lim (x j)) := by
  intro j
  refine (r.disjoint_lim (h.mono fun _ hi => hi j)).mono_right ?_
  exact iSup₂_le fun k hk => r.monotone fun _ => le_iSup₂_of_le k hk le_rfl

end OAI.NumberTheory.BSD.RLim
