module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Edge
public import OAI.NumberTheory.RankCircuits.DeskTheory.Liquidity

/-! Hiding the port of a spectator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Credit
variable {R : Type*} [AddCommMonoid R] {B m : R → ℝ}

/-- Revenue lower bound through a catalyst. Cf. Credit.mono. -/
lemma floor (h : Credit B m) {x} {r} (hB : ∀ z, r + B z ≤ B (x+z)) : r ≤ m x := by
  have g (n : ℕ) (z : R) : n*r + m z ≤ B (n • x + z) := by
    induction n with
    | zero => simpa using h.le z
    | succ n ih =>
      rw [succ_nsmul', add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _) r,
        add_assoc]
      exact (add_le_add le_rfl ih).trans (hB _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,z,pos,t⟩ := h.tight x ε hε
  exact le_of_mul_le_mul_left (le_of_add_le_add_right ((g n z).trans t.le))
    (Nat.cast_pos.mpr pos)

end Credit

namespace Reel
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}

lemma Roll.right_price (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : Config S K β} (g : T.Good) :
    (x.prod y).price v (pull Prod.snd T) = x.price v 0 + y.price v T := by
  simpa [Config.prod] using hx.price_prod hy v good_zero g

lemma Roll.budget_void [Unique α] (hx : x.Roll) (hy : y.Roll) :
    x.pot 0 + y.budget ≤ (x.prod y).budget := by
  apply le_budget
  intro T g
  let u (b : β) := ((default : α),b)
  have eu : pull Prod.snd (pull u T) = T := by
    rw [pull_pull, show u ∘ Prod.snd = id by ext b; exact Subsingleton.elim ..; rfl, pull_id]
  have k := (good_pull u).mpr g
  apply le_pot
  intro s
  have eq : (x.prod y).profile T = x.profile 0 + y.profile (pull u T) := by
    funext v
    simpa only [eu] using! hx.right_price hy v k
  rw [eq,flux_add]
  exact add_le_add (hx.pot_le good_zero _) ((hy.budget_le k).trans (hy.pot_le k _))

lemma Ready.ht_void [Unique α] (hx : x.Ready) : hx.ht = 0 := by
  apply le_antisymm _ hx.ht_nonneg
  apply sub_nonpos.mpr
  apply Classes.credit.floor
  intro z
  obtain ⟨_,rfl⟩ := Classes.exists_rep z
  rename_i b
  exact hx.roll.budget_void b.st.ready.roll

/-- Replacing port without changing base shots. -/
def screen (x : Reel C Ω α) (f : α → β) : Reel C Ω β :=
  ⟨x.shot, f ∘ x.port⟩

def blank (x : Reel C Ω α) := x.screen (fun _ => ())

lemma Stock.blank (hx : x.Stock) : x.blank.Ready := by
  let f : α → Unit := fun _ => ()
  let d (a : ℝ) : Clock → ℝ := fun _ => -a
  have ex : x.rebase f (d 0) = x.blank := by
    ext1
    · funext s; simp [d, Reel.blank, screen]
    · rfl
  have onto : Function.Surjective f :=
    fun _ => ⟨x.port Classical.ofNonempty,rfl⟩
  have h : Rail x.blank (fun a => x.rebase f (d a)) 0 := by
    rw [← ex]
    exact hx.rail.rebase onto d (fun _ => .const _)
      (fun _ _ _ _ _ _ => Subsingleton.elim ..)
      (fun _ _ _ _ => neg_add ..)
      (fun _ _ _ => (mul_neg ..).symm)
  have m : Mobile x.blank (fun a => x.rebase f (d a)) 0 := by
    refine ⟨h,fun _ => .of_forall fun _ => ?_⟩
    exact (RD.holds (fun _ _ _ => Subsingleton.elim ..)).cert
  exact m.ready fun _ _ ne => (ne rfl).elim

/-- Same increment prices. -/
structure Echo (x : Reel C Ω α) (y : Reel C Ω' α) : Prop where
  left : x.Ready
  right : y.Ready
  height : left.ht ≤ right.ht
  up (v : Flavor K) {T : Config S K α} (g : T.Good) :
    x.up v T = y.up v T
  joint {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω''] {z : Reel C Ω'' γ}
    (hz : z.Roll) {T : Config S K (α × γ)} (g : T.Good) :
    (x.prod z).price .cold T = (y.prod z).price .cold T

lemma Iso.echo {Γ δ : Type} [Finite Γ] [Nonempty Γ]
    {z : Reel C Γ δ} {e E}
    (i : z.Iso (x.prod y) e E) (hx : x.Stock) (hy : y.Ready) :
    (z.screen (Prod.snd ∘ e)).Echo y := by
  let u := z.screen (Prod.snd ∘ e)
  let j : u.Iso (x.blank.prod y) (Equiv.punitProd β).symm E :=
    ⟨i.shot, by
      funext a
      have h := congrArg Prod.snd (i.comm a)
      exact Prod.ext rfl h⟩
  have h := hx.blank.prod hy
  have r := j.ready h
  refine ⟨r,hy,?_,?_,?_⟩
  · rw [r.ht_iso h j]
    exact (hx.blank.ht_prod hy).trans (by rw [hx.blank.ht_void,zero_add])

  · intro v T g
    have p := j.symm.up r.roll v g
    refine p.symm.trans ?_
    unfold Reel.up
    change (x.blank.prod y).price v (pull Prod.snd T) - _ = _
    rw [hx.blank.roll.right_price hy.roll v g,hx.blank.roll.base_prod hy.roll]
    ring
  · intro Ω'' γ _ _ z hz T g
    have k := (j.prod (Iso.refl z)).trans (prod_assoc_iso ..)
    refine (k.symm.price (r.roll.prod hz) .cold g).symm.trans ?_
    change (x.blank.prod _).price _ (pull Prod.snd T) = _
    rw [hx.blank.roll.right_price (hy.roll.prod hz) _ g,hx.blank.roll.cold_zero,zero_add]

lemma price_screen {f : α → β} (hx : x.Roll) (hy : (x.screen f).Roll)
    (v : Flavor K) {T : Config S K β} (g : T.Good) :
    (x.screen f).price v T = x.price v (pull f T) := by
  refine tendsto_nhds_unique (hy.tendsto v g)
    ((hx.tendsto v ((good_pull f).mpr g)).congr fun s => ?_)
  simp [Shot.bill,pull_pull,screen]

end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
