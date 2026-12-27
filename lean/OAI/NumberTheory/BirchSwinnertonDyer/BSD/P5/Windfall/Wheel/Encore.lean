module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Fly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Till
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Chime

/-! # Converting a return into a retraction -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut

variable {α I : Type} {b : Budget α} {V : Primary}
  {B : α → AxBlock ℝ I} {cash : Bool}

private def Sound (z : Log.Toll b.loose) : Prop :=
  Subquad b.u (fun i => ell (z.val i))

private lemma score (f : Loop b.loose I) (l : V.Low)
    (odd : ∀ i, (f.p.p i).val ≠ 2) (good : ∀ i, V.obj.GoodAt (f.p.p i))
    (ev : ∀ i, Even (f.pt i).n) (den : cash = true → Poly b.loose.u (fun i => (f.p.p i : ℝ))) :
    ∃ z a,
      (∀ t ∈ z::a, Sound (b := b) t) ∧ (∀ i, z.val i ≠ 0) ∧
      (cash = true → Cached b.u z.val) ∧
      ∀ i, Matches V.obj (f.p.p i) (f.pt i).n ((z::a).map fun t => t.val i) := by
  choose a ha using fun i => common_score l (odd i) (good i) (ev i)

  have bnd (j) : ExpLin b.u (fun i => (a i j : ℝ)) := by
    rw [← b.loose_u]
    exact ((ExpLin.add (.const _ 1) (expLin_pow_dilate f.lc f.ld f.p.bound)).pow _).of_le'
      (fun i => (ha i).2.2.1 j)
  let z j := toll b (fun i => a i j) (Lin.subquad (bnd j))
  have k (c : cash = true) : Cached b.u (z 0).val := by
    rw [← b.loose_u]
    refine Cached.pair (by rw [b.loose_u]; exact (bnd 0).moderate)
      (den c) (lin_dilate f.lc f.ld f.p.p).poly ?_
    intro i j p n
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    have ne i : f.p.p i ≠ q := fun e => odd i (congrArg Subtype.val e)
    change a i 0 = a j 0
    apply Int.cast_injective (α := ℤ_[q])
    rw [← (ha i).1 q (ne i), ← (ha j).1 q (ne j), show (f.pt i).n = (f.pt j).n from n,
      show f.p.p i = _ from Subtype.ext p]

  refine ⟨z 0, (List.range (Fintype.card V.obj.ι)).map (z ∘ Nat.succ), ?_,
    fun i => (ha i).2.1, k, fun i => ?_⟩
  · have s j : Sound (b := b) (z j) := Lin.subquad (bnd j)
    intro t ht
    rcases List.mem_cons.mp ht with rfl|m
    · exact s 0
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact s _
  · simpa [List.range_succ_eq_map] using! (ha i).2.2.2

variable [Finite I]

section
variable {R : Realization} [R.World]
variable {X Y Z : Room R B (.ord b.loose I)} {d : OTb b.loose I}
variable {x : Sat X X 0}

private abbrev hear (d : OTb b.loose I) (z : Sat X Y 0) :=
  z.Γ.app d d (add_zero _).le

private lemma hear_seq (z : Sat X Y 0) (w : Sat Y Z 0) :
    hear d (seq z w) = hear d z ≫ hear d w := by
  rw [hear,seq,Sat.Γ_relax,Sat.Γ_comp,Sat.relax_app,Sat.comp_app]


private lemma hear_nil : hear d (song x []) = 0 := by simp [hear,song]

private lemma hear_split (z : Toll b.loose) (a) :
    hear d (song x (z::a)) =
      z.center.onObj.app _ + hear d x ≫ hear d (song x a) := by
  rw [← hear_seq,song,hear,Toll.sh_def,Sat.Γ_add,Sat.Γ_ofNat,
    CatCenter.Γmap_onSh,Sat.add_app]
  simp [hear]

variable {u : Ward (booth R b B cash) ((Γ X).obj d)}
variable {v : Ward (booth R b B cash) ((Γ Y).obj d)}

private lemma paid_song (px : u.Paid u (hear d x)) {a}
    (h : ∀ t ∈ a, Sound (b := b) t) :
    u.Paid u (hear d (song x a)) := by
  induction a with
  | nil => rw [hear_nil]; exact u.paid_zero u
  | cons z a ih =>
    rw [hear_split]
    exact (u.paid_toll z.val (h z List.mem_cons_self)).add
      (px.comp (ih (fun t m => h t (List.mem_cons_of_mem _ m))))

private lemma applause {F : Sat X Y 0} {U : Sat Y X 0}
    (pf : u.Paid v (hear d F)) (pu : v.Paid u (hear d U))
    {z a} (h : ∀ t ∈ z::a, Sound (b := b) t) (nz : ∀ i, z.val i ≠ 0)
    (key : cash = true → Cached b.u z.val)
    (eqn : song (seq F U) (z::a) = 0) :
    u.PSM v (hear d F) := by
  have px : u.Paid u (hear d (seq F U)) := by rw [hear_seq]; exact pf.comp pu
  have g := pu.comp (paid_song px (a := a) (fun t m => h t (List.mem_cons_of_mem _ m)))
  refine Ward.PSM.of_comp ?_ pf ((v.paid_zero u).sub g)
  have e := congrArg (hear d) eqn
  rw [hear_split,hear_seq, Category.assoc, show hear d (0 : Sat X X 0) = 0 by simp [hear]] at e
  rw [Preadditive.comp_sub,comp_zero,zero_sub,← eq_neg_of_add_eq_zero_left e]
  exact u.psm_toll z.val (h z List.mem_cons_self) nz key

private lemma hear_nat (f : X ⟶ Y) :
    hear d (Sat.ofNat f) = (Γmap f).app d := by simp [hear]

end

variable [LinearOrder I]

/-- On the joint slot: if jump at this twist is sharp, it's split mono at sharp price. -/
theorem encore {C : Context} (f : Loop b.loose I)
    (u : Bill C V b B f.x f.c) (v : Bill C V b B f.x f.d)
    (k : CloseBy f.H f.K) (odd : ∀ i, (f.p.p i).val ≠ 2)
    (good : ∀ i, V.obj.GoodAt (f.p.p i)) (ev : ∀ i, Even (f.pt i).n)
    (den : cash = true → Poly b.loose.u (fun i => (f.p.p i : ℝ))) (d) :
    let s := ((u.dress.slot f.joint).ward d).opt cash
    let t := ((v.dress.slot f.joint).ward d).opt cash
    let F := (Γmap (QSlot.map f.joint (u.jump v))).app d
    s.Paid t F → s.PSM t F := by
  obtain ⟨z,a,h,nz,key,m⟩ := score f u.low odd good ev den
  obtain ⟨U,p,e⟩ := return_song f u v k good m
  rw [← hear_nat]
  exact fun q => applause q ((p.app _ _ _).opt cash) h nz key e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
