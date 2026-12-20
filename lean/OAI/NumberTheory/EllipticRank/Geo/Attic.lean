module

public import OAI.NumberTheory.EllipticRank.Geo.Basket
public import OAI.NumberTheory.EllipticRank.Geo.Cars
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

abbrev Masks (p : ★(Stage)) : Type := ★(Mask p)
abbrev Baskets (p : ★(Stage)) : Type := ★(Basket p)

private theorem large_int (x : G.R) : ∃ n : ℕˢ, G.Mod n ∧ x ≤ G.res n := by
  obtain ⟨n,ha,hb⟩ : ∃ n : ℕˢ, x.val ≤ n ∧ (n : ℝˢ) ≤ |x.val| + 1 := by
    standardize
    exact ⟨_,(le_abs_self _).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (abs_nonneg _)).le⟩
  have hn : G.Mod n := by trop
  exact ⟨n,hn,by rw [← Scale.res_val x,Scale.res_le_iff x.mod hn]; trop⟩

/-- Bounded legal arithmetic progression has zero common difference. -/
private theorem bounded_arith (f : ℕˢ → G.R) (hf : Legal f) (bd : ∀ i, |f i| ≤ 1)
    (c : G.R) (step : ∀ i, f (i+1) - f i = c) : c = 0 := by
  by_contra ne
  obtain ⟨n,hn,ge⟩ := large_int (3/|c|)
  have := Scale.small_hFin hn
  have e := hf.sum_step n
  simp_rw [step] at e
  rw [Scale.sum_const, hcard_hFin] at e
  have : 3 ≤ |f n - f 0| := by
    rw [←e,abs_mul]
    exact (div_le_iff₀ (abs_pos.mpr ne)).mp (ge.trans (le_abs_self _))
  linarith [abs_sub (f n) (f 0), bd 0, bd n]

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

/-- Seat subobject for a node mask. -/
def seats (M : Masks p) := a.view ★(Seat M)

@[legal] theorem legal_seats : Legal a.seats := by unfold seats; legal

private def hubDim (s : Baskets p) := (a.view ★(Basket.roof s)).dim

private theorem walk_le {P Q : Window p}
    (h : ★(∀ z x : Slot p, x.node = z.node → x.house ≠ z.house → P x → Q z)) :
    (a.view P).dim ≤ (a.view Q).dim := by
  have ready : (a.play ★(p.walk)).ker = ⊥ := a.ready _ (by standardize; exact p.walk_ready)
  rw [← Hom.dim_inf_ker_add_image (a.play ★(p.walk)),ready,inf_bot_eq,Sub.dim_bot,zero_add]
  apply Sub.dim_mono
  apply a.play_sends
  standardize with h
  exact ⟨p.walk_ready.gate, fun _ _ _ e => h _ _ (Stage.walk_edge e).1 (Stage.walk_edge e).2⟩

/-- Walk lets us compare seat and corresponding hub mask in both directions. -/
private theorem loaded (M : Masks p) :
    (a.seats M).dim = a.hubDim ★(Basket.load M) := by
  unfold seats hubDim
  apply le_antisymm <;> apply a.walk_le <;> standardize <;>
    intro z x eq ne <;> rw [Seat,Basket.roof_load,eq] <;> grind

private theorem hub_all :
    a.hubDim ★(Finset.univ) = 1/2 := by
  let P : Window p := ★(fun x => x.house = false)
  let Q : Window p := ★(Basket.roof Finset.univ)
  have eq : (a.view P).dim = (a.view Q).dim := by
    apply le_antisymm <;> apply a.walk_le <;> unfold P Q <;> standardize <;>
      simp only [Basket.roof_all] <;> grind
  have g : 1 = (a.view P).dim + (a.view Q).dim := by
    rw [←a.length, ←Sub.dim_top, ←a.view_top (P:=★(fun _ => True)) (by standardize; simp)]
    apply a.dim_add <;> unfold P Q <;> standardize <;> simp only [Basket.roof_all] <;> grind
  have same : a.hubDim ★(Finset.univ) = (a.view Q).dim := by
    unfold hubDim Q
    congr 2
    standardize; rfl
  rw [same]
  linarith

@[internal] private def dens (s : Baskets p) : ℝˢ := ★(s.density)

private theorem den_bd (s : Baskets p) : 0 ≤ dens s ∧ dens s ≤ 1 := by
  standardize; exact Basket.density_bound s

private theorem den_mod (G : Scale) (s : Baskets p) : G.Mod (dens s) := by trop [den_bd s]

private def deficit (s : Baskets p) := a.hubDim s - G.res' (dens s) (den_mod G s)

private theorem bounded (s : Baskets p) : |a.deficit s| ≤ 1 := by
  have l : 0 ≤ G.res (dens s) := by
    rw [← G.res_zero,Scale.res_le_iff G.mod_zero (den_mod G s)]
    trop [den_bd s]
  have h : G.res (dens s) ≤ 1 := by
    rw [← G.res_one,Scale.res_le_iff (den_mod G s) G.mod_one]
    trop [den_bd s]
  have l' : 0 ≤ a.hubDim s := Sub.dim_nonneg _
  have h' : a.hubDim s ≤ 1 := (Sub.dim_le _).trans_eq a.length
  rw [deficit,Scale.res',abs_le]
  constructor <;> linarith

private theorem total_zero : a.deficit ★(Finset.univ) = 0 := by
  rw [deficit,hub_all,Scale.res']
  have e : dens (p:=p) ★(Finset.univ) = 1/2 := by standardize; exact Basket.density_all _
  rw [e, Scale.res_div G.mod_one (by trop) (by trop)]
  simp

private theorem adds {s t u : Baskets p} (e : ★(s.Adds t u)) :
    a.deficit u = a.deficit s + a.deficit t := by
  have den : dens u = dens s + dens t := by standardize with e; exact e.sum
  have dim : a.hubDim u = a.hubDim s + a.hubDim t := by
    apply a.dim_add
    · standardize with e; exact e.cover
    · standardize with e; exact e.disj
  unfold deficit Scale.res'
  rw [den,Scale.res_add (den_mod G s) (den_mod G t),dim]
  abel

private theorem twin {s t : Baskets p} (e : ★(s.card = t.card)) :
    a.deficit s = a.deficit t := by
  have den : dens s = dens t := by
    standardize with e
    rw [Basket.density,Basket.density,e]
  have dim : a.hubDim s = a.hubDim t := a.trade (by standardize with e; exact Basket.exchange e)
  unfold deficit Scale.res'
  rw [den,dim]

private theorem advance {s t u : Baskets p} (e : ★(s.Advance t u)) :
    a.deficit u - a.deficit t = a.deficit s := by
  have step :
      (∃ v : Baskets p, ★(s.card = v.card) ∧ ★(t.Adds v u)) ∨
      (∃ w v : Baskets p, ★(w.card = v.card) ∧ ★(u.Adds v s) ∧
        ★(t.Adds w Finset.univ)) := by
    standardize with e
    rcases e with h | ⟨v,h,g⟩
    · exact .inl h
    · exact .inr ⟨_,v,h,g,Basket.adds_compl t⟩
  rcases step with ⟨v,h,g⟩ | ⟨w,v,h,g,j⟩
  · rw [a.adds g,a.twin h]; abel
  · have k : a.deficit ★(Finset.univ) = a.deficit t + a.deficit w :=
      a.adds (by standardize with j; exact j)
    rw [a.total_zero,a.twin h] at k
    rw [a.adds g]
    linarith

/-- Repeat basket advancement for an arithmetic progression of discrepancy. -/
private theorem deficit_zero (s : Baskets p) : a.deficit s = 0 := by
  obtain ⟨f,h⟩ : ∃ f : fixed ℕ ⟶ᵢ ★(Basket p),
      ★(∀ i, s.Advance (f i) (f (i+1))) := by
    standardize
    choose g hg using Basket.exists_advance s
    exact ⟨fun i => g^[i] s, fun i => by dsimp only; rw [Function.iterate_succ_apply']; exact hg _⟩
  refine bounded_arith (fun i => a.deficit (f i)) ?_ (fun _ => a.bounded _) _ ?_
  · unfold deficit hubDim; legal
  · intro i; apply a.advance
    standardize with h; exact h i

/-- Calibration: seat length equals stake (half share fraction) in residue field. -/
theorem size (M : Masks p) : (a.seats M).dim = G.res ★(stake M) := by
  have e : dens (p:=p) ★(Basket.load M) = ★(stake M) := by
    standardize; exact Basket.density_load _
  rw [←e,a.loaded]
  exact sub_eq_zero.mp (a.deficit_zero _)

theorem sized (M : Masks p) {d : ℝˢ} (e : ★(stake M = d)) :
    (a.seats M).dim = G.res d := by
  rw [a.size]
  congr 1; standardize with e; exact e

end Console
end OAI.NumberTheory.EllipticRank.Geo
