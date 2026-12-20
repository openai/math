module
public import OAI.NumberTheory.EllipticRank.Engine.Market
public import OAI.NumberTheory.EllipticRank.Engine.Channels
public import OAI.NumberTheory.EllipticRank.Engine.Sweep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}

/-- Substitute by socket (no time shift). -/
@[internal] def plug (f : Socket s) := post f 0

theorem Budget.Good.inPlug {x : Expr a} (hx : B.Good x) (f) : B.Good (plug f ⋆ₑ x) :=
  hx.post f (by trop)

theorem Budget.Ok.inPlug (hg : B.Ok g) (f) : B.Ok (plug f ▷ g) :=
  hg.post f (by trop)

@[simp] theorem post_after_plug (f i : Socket s) (d : ℝˢ) :
    post f d * plug i = post (f.comp i) d := by
  rw [plug,Op.post_mul_post,add_zero]

@[simp] theorem plug_after_post (f i : Socket s) (d : ℝˢ) :
    plug f * post i d = post (f.comp i) d := by
  rw [plug,Op.post_mul_post,zero_add]

@[simp] theorem plug_plug (f i : Socket s) : plug f * plug i = plug (f.comp i) :=
  post_after_plug _ _ _

@[simp] theorem peek_plug (f : Socket s) (x : Expr a) :
    peek f ⋆ₑ plug f ⋆ₑ x = x := by
  rw [plug,← Op.mul_act,Op.peek_post,Op.one_act]

theorem Expr.onPlug (x : Expr a) (f) : (plug f ⋆ₑ x).On f.range :=
  x.on_post _ _

theorem Guard.onPlug (g : Guard s) (f) : (plug f ▷ g).On f.range :=
  g.on_post _ _

namespace Market
variable (M)

/-- Cost, restricted to admissible guards (thus legal). -/
def pay (g : Guard s) (_ : B.Ok g) := M.cost g

@[legal] theorem legal_pay : Legal M.pay := M.legalCost

theorem inPlug (hg : B.Ok g) (f) : M.cost (plug f ▷ g) = M.cost g := by
  simpa [plug,Guard.move] using M.move hg f (d := 0) (by trop)

/-- Free to append any claims that are individually free on any extension. -/
theorem receipt (hg : B.Ok g) (hh : B.Ok h)
    (free : ∀ c ∈ h, ∀ k, B.Ok k → g ≤ k → M.cost (k ⊔ {c}) ≤ M.cost k) :
    M.cost (g ⊔ h) = M.cost g := by
  have e := sweepAny (⊤ : Obs G) h hh.1
    (fun r l => M.pay (g ⊔ r) (hg.sup (hh.down l))) (by
      intro r l c m _
      unfold pay
      rw [← sup_assoc,vanish_top,sub_eq_zero]
      have k := hg.sup (hh.down l)
      exact le_antisymm (free c m _ k le_sup_left)
        (M.mono (k.sup (hh.down (only_iff.mpr m))) le_sup_left))
  simpa [pay,sub_eq_zero] using e

/-- Shear a disjoint pair of tests to a correlated pair. -/
theorem mix (hg : B.Ok g) (hh : B.Ok h) {f i : Socket s} (a : f.Apart i) :
    M.cost (plug f ▷ g ⊔ (plug i + plug f) ▷ h) ≤ M.cost g + M.cost h := by
  let u : Op s := 1 + plug f * peek i
  have ef : u * plug f = plug f := by
    refine Op.ext _ _ fun _ x => ?_
    simp [u,((x.onPlug f).mono a).peek_zero]
  have ei : u * plug i = plug i + plug f := Op.ext _ _ fun _ x => by simp [u]
  have ok := (hg.inPlug f).sup (hh.inPlug i)
  have e : M.cost (u ▷ _) ≤ _ := (M.shear ok a.symm (d := 0) (by trop) le_rfl).1
  rw [Op.load_sup, ← Op.mul_load, ← Op.mul_load, ef,ei,
    M.separate (hg.inPlug _) (hh.inPlug _) (g.onPlug f) ((h.onPlug i).mono a.symm),
    M.inPlug hg, M.inPlug hh] at e
  exact e

/-- Guard price is submodular. Shear so the common guard `k` on the second socket
is available free (by differences); use triangle. -/
theorem ssa (hg : B.Ok g) (hh : B.Ok h) (l : k ≤ g) (r : k ≤ h) :
    M.cost k + M.cost (g ⊔ h) ≤ M.cost g + M.cost h := by
  obtain ⟨f,i,a⟩ : ∃ f i : Socket s, f.Apart i := ⟨_,_,LR⟩
  have hk := hg.down l
  let u := plug i + plug f
  let q := plug f ▷ g ⊔ u ▷ h
  have ok : B.Ok q := (hg.inPlug _).sup (hh.load u (fun _ _ hx => by
    unfold u; rw [ Op.add_act]
    exact (hx.inPlug _).add (hx.inPlug _)))
  have free : M.cost (q ⊔ plug i ▷ k) = M.cost q := by
    apply M.receipt ok (hk.inPlug _)
    intro b m t ht lt
    obtain ⟨c,v,rfl⟩ := (plug i).mem_load.mp m
    have mix : u.run c ∈ t := lt (mem_sup.mpr (.inr (u.run_mem (r v))))
    have pure : (plug f).run c ∈ t := lt (mem_sup.mpr (.inl ((plug f).run_mem (l v))))
    obtain ⟨_,_,_,x,rfl⟩ := Claim.form c
    rw [Op.run_see] at mix pure ⊢
    simpa [u] using M.diff ht mix pure
  have cut_eq : cut f.range * u = plug f := by
    refine Op.ext _ _ fun _ x => ?_
    simp [u,((x.onPlug i).mono a.symm).cut_zero,(x.onPlug f).cut_eq]
  have slice : cut f.range ▷ q = plug f ▷ (g ⊔ h) := by
    unfold q
    rw [Op.load_sup,Op.load_sup,(g.onPlug f).cut_eq,← Op.mul_load,cut_eq]
  have e := M.triangle (hk.inPlug i) ok ((k.onPlug i).mono a.symm)
  rw [sup_comm,free,slice,M.inPlug hk,M.inPlug (hg.sup hh)] at e
  exact e.trans (M.mix hg hh a)

/-- Conditional price for `h` given `g`. -/
def delta (g h : Guard s) := M.cost (g ⊔ h) - M.cost g

theorem shrink (hg : B.Ok g) (hh : B.Ok h) (l : k ≤ g) :
    M.delta g h ≤ M.delta k h := by
  have e := M.ssa hg ((hg.down l).sup hh) l le_sup_left
  rw [← sup_assoc,sup_eq_left.mpr l] at e
  unfold delta; linarith

theorem nonneg (hg : B.Ok g) (hh : B.Ok h) : 0 ≤ M.delta g h :=
  sub_nonneg.mpr (M.mono (hg.sup hh) le_sup_left)

theorem chain (g h k : Guard s) :
    M.delta g (h ⊔ k) = M.delta g h + M.delta (g ⊔ h) k := by
  unfold delta; rw [sup_assoc]; ring

theorem delta_mono (hg : B.Ok g) (hh : B.Ok h) (l : k ≤ h) :
    M.delta g k ≤ M.delta g h :=
  sub_le_sub (M.mono (hg.sup hh) (sup_le_sup le_rfl l)) le_rfl
