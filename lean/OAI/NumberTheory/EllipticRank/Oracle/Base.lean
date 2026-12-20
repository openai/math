module
public import OAI.NumberTheory.EllipticRank.Oracle.Select
public import OAI.NumberTheory.EllipticRank.Oracle.Eval
public import OAI.NumberTheory.EllipticRank.Oracle.Global

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-! ## Basic facts on Reward -/

open Oracle Filter

variable {S : Site} {G : Scale} {I J : Obj} {f g : I → G.R}

namespace Reward

theorem congr (hf : Reward f) (h : ∀ i, f i = g i) : Reward g :=
  funext h ▸ hf

theorem of_menus (S : Site) (m : I → Menu)
    (o : ∀ i, Offers S (m i) (f i))
    (hm : IsInternal m := by is_internal) : Reward f :=
  let ⟨m,e⟩ := hm
  ⟨S,m,e ▸ o⟩

theorem pull (hf : Reward f) (u : J → I) (hu : IsInternal u := by is_internal) :
    Reward (fun j => f (u j)) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨S,m,o⟩ := hf
  exact of_menus S (fun j => m (u j)) (fun _ => o _)

theorem ite {p : I → Prop} [DecidablePred p] (hf : Reward f) (hg : Reward g)
    (hp : IsPredicate p := by is_internal) :
    Reward (fun i => if p i then f i else g i) := by
  classical
  obtain ⟨S,m,om⟩ := hf
  obtain ⟨T,n,on⟩ := hg
  obtain ⟨q,hq⟩ := hp
  refine of_menus (S.inter T) (fun i => if i ∈ q then m i else n i) (fun i => ?_)
  simp only [← hq]
  split
  · exact (om i).left T
  · exact (on i).right S

theorem global [Testable I] (hf : Reward f) : Global f := by
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨p,hp⟩ := attain o
  exact Global.of_approx (fun i => master.eval (p i)) (fun i => (hp i).2)
    (Legal.internal (by legal))

theorem legal (hf : Reward f) : Legal f := by
  apply legal_fun
  intro J x hx
  exact plot_iff_legal.mpr ((hf.pull x hx.internal).global.legal)

/-- If all offered leaves evaluate as on blank, a menu realization
proves the stronger property Global. -/
theorem global_of_blank {m : I ⟶ᵢ Menu} (o : ∀ i, Offers S (m i) (f i))
    (e : ∀ i, ∀ g ∈ m i, master.eval g = g blank) : Global f := by
  obtain ⟨p,hp⟩ := select_blank
  refine Global.of_approx (fun i => p (m i) blank) (fun i => ?_)
  have w := hp G _ (o i).viable (e i)
  rw [← e i _ w.mem]
  exact w.attains (o i)

theorem global_of_high (hf : Reward f) (h : ¬Low G) : Global f :=
  let ⟨_,_,o⟩ := hf
  global_of_blank o (fun i g hg => ((o i).safe g hg).const h _)

end Reward

/-! ### Making a reward from affine reads -/

namespace Oracle

@[internal] def single (r : Read) : Menu := ★(fun x => x = r)

@[simp] theorem mem_single {r g : Read} : g ∈ single r ↔ g = r := by standardize; rfl

theorem offers_single {r : Read} {x : G.R}
    (e : master.eval r =ₐ[G.v] x.val)
    (h : Safe S G r) :
    Offers S (single r) x where
  safe g hg := by
    obtain rfl := mem_single.mp hg
    exact h
  le g hg := by obtain rfl := mem_single.mp hg; trop
  attain := ⟨r,mem_single.mpr rfl,e⟩

end Oracle

/-- Use a jointly internal family of readers giving the desired residues. -/
theorem Reward.of_eval (low : Low G) (r : I → Read)
    (e : ∀ i, master.eval (r i) =ₐ[G.v] (f i).val)
    (safe : ∀ᶠ ω in master.around, ∀ i, Guarded (ω.eval (r i)))
    (hr : IsInternal r := by is_internal) :
    Reward f := by
  obtain ⟨r,rfl⟩ := hr
  exact of_menus ⟨_,safe⟩ (fun i => single (r i))
    (fun i => offers_single (e i) ⟨(fun _ _ g => g i), fun n => (n low).elim⟩)

theorem Reward.res_eval (low : Low G) {r : I → Read}
    (m : ∀ i, G.Mod (master.eval (r i)))
    (safe : ∀ᶠ ω in master.around, ∀ i, Guarded (ω.eval (r i)))
    (hr : IsInternal r := by is_internal) :
    Reward (fun i => G.res (master.eval (r i))) :=
  .of_eval low r (fun i => Scale.res_approx (m i)) safe hr

theorem Global.reward (hf : Global f) : Reward f := by
  obtain ⟨r,h⟩ := hf
  refine Reward.of_menus Site.all (fun i => single (iconst _ (r i)))
    (fun i => offers_single (by simpa using h i) ⟨?_,by simp⟩)
  intro l ω _
  rw [Observer.eval_const]
  exact l.guarded (by trop only [h i])

theorem Reward.const (x : G.R) : Reward (fun _ : I => x) :=
  (Global.const x).reward

theorem Legal.reward [Testable I] (hf : Legal f) : Reward f :=
  hf.global.reward

end OAI.NumberTheory.RankCircuits.NSA
