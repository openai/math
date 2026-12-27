module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CatCenter.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RawScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Denom.Amount
import OAI.NumberTheory.BirchSwinnertonDyer.TollHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegBezout

/-!
# Checking separation integrally

For a VP arrow: if it becomes invertible rationally, and admits a
scaled inverse after reduction at each point mod each prime power,
it already admits a scaled inverse integrally.
Applied to leg increases (including short-span tickets,
possibly changing budget).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD
open _root_.CategoryTheory CategoryTheory P2 Log P3.Vol


namespace P4.WX

open SharedCat QSlot LegTwist _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep

variable {C : Context} {W : WX C}

abbrev rationalize (W : WX C) : W.vp ⥤ W.vpG (.rat _) :=
  (Glass.rat C.R).pushVP W

def Clean {x y : W.vp} (n : ℕ) (f : x ⟶ y) : Prop :=
  ∀ j (p : Nat.Primes) (k : ℕ),
    CatCenter.Invertible n ((Raw.baseChange (C.R.reduce (p.val ^ k))).map (f.raw j))

variable {n : ℕ} {x y : W.vp}

lemma clean_reflect_scale (f : x ⟶ y)
    (hc : Clean n f) (h : IsIso (W.rationalize.map f)) : CatCenter.Invertible n f := by
  obtain ⟨⟨u,l,r⟩⟩ := h
  let F := Raw.baseChange C.R.W.aAQ
  have hi j : ∃ v, F.map v = (n • u).raw j := by
    change ∃ v, F.map v = (VP.eval j).map (n • u)
    rw [Functor.map_nsmul]
    exact C.R.raw_scale n (u.raw j) (f.raw j) (hc j)
      (𝟙 _) (by rw [CategoryTheory.Functor.map_id]; exact congrArg (·.raw j) r)
  choose v hv using hi
  have over j := (n • u).over j
  have good : VP.Good y x v := fun _ _ hp hq =>
    C.R.W.plotAQ_good_aAQ_iff.mp <| good_after _ _ (n • u) hv hp hq
  let t : y ⟶ x := ⟨v, fun j => by
    specialize over j
    erw [← hv] at over
    exact over, good⟩
  have e : W.rationalize.map t = n • u := VP.Hom.ext hv
  have := Raw.faithful_baseChange _ C.R.W.aAQ_injective
  have : W.rationalize.Faithful :=
    ⟨fun h => VP.Hom.ext fun j => F.map_injective (congrArg (·.raw j) h)⟩
  refine ⟨t, W.rationalize.map_injective ?_, W.rationalize.map_injective ?_⟩
  all_goals
    rw [W.rationalize.map_comp, e, CatCenter.app_natCast, W.rationalize.map_nsmul,
      W.rationalize.map_id]
  · rw [Preadditive.comp_nsmul, l]
  · rw [Preadditive.nsmul_comp, r]

lemma clean_reflect (f : x ⟶ y)
    (hc : Clean 1 f) (h : IsIso (W.rationalize.map f)) : IsIso f :=
  (clean_reflect_scale _ hc h).isIso (by rw [Nat.cast_one]; exact isUnit_one)

variable {f : x ⟶ y} {d : W.T}

private lemma txnTest {X : Sh W.I W.T (Obj W.vp)} {p : Cut W.T} (k : Ticket X p d f)
    {D T : Type*} [Category.{0} D] [Preadditive D] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {Y : Sh W.I T (Obj D)}
    {F : W.vp ⥤ D} [F.Additive] {τ : TMap W.T T}
    (t : Txn (Obj.change F) τ X Y)
    (h : CatCenter.Invertible n (increase Y (τ.cut p))) :
    CatCenter.Invertible n (F.map f) := by
  rw [← (RepBy.send_eq ..).mpr (k.rel.change F), RepBy.invertible_iff, map_natCast]
  unfold inc
  have high (a) (e : a = τ d - (τ.cut p).val) (ha : a ≤ τ d) :
      CatCenter.Invertible n ((Γ Y).map (homOfLE ha)) := by
    subst a
    exact h.map (CatCenter.pairs_natCast
      (((evaluation T _).obj (τ d)) ⋙ sections W.I _) _)
  rw [← Category.comp_id ((Obj.change F).map _), ← (t.app d).hom_inv_id,
    ← Category.assoc, t.naturality]
  exact ((high _ (τ.sub ..) _).iso_comp _).comp_iso _

/-- Bézout test at every spot and reduction. -/
def Separates (n : ℕ) (A B : Cut W.L) : Prop :=
  ∀ j p k, ∃ s t, s * (B.val j).xiA p k + t * (A.val j).xiA p k = n

variable {w : W.α → Wrd W.I} {i : W.I}

lemma clean_leg (hw : W.Valid w) (hl : W.Loose (.clear _)) {A B : Cut W.L}
    (h : Separates n A B)
    (k : Ticket (W.legSlot (.clear _) w i A) (legCut i B) d f) :
    Clean n f := by
  have solid : (W.legTray w i A).Solid :=
    hl.solid hw ⟨[i],0,.cons (.mark (.leg _ rfl)) (by simp) .nil⟩
  suffices hv : ∀ s : W.Probe, CatCenter.Invertible n (s.change.map f) from fun j p r =>
    (hv ⟨j,p,r⟩).map (CatCenter.pairs_natCast (RawOver.forget _) _)
  intro s
  apply txnTest k (solid.test s)
  rw [tw_legCut]
  simp only [CatCenter.Invertible, CatCenter.app_natCast]
  let a : Cut Leg := ⟨_, A.property s.i⟩
  apply Sense.leg_reverse_increase _ _ _ _ a
  · apply QSlot.killed
    exact List.mem_singleton.mpr (W.tw_legCut s i A).symm
  · exact h _ _ _

variable {A B : Band W.b}

lemma clean_short (hw : W.Valid w) (hl : W.Loose (.clear _))
    (h : Apart A.cut B.cut) (hs : Span (Real.log 2) A.cut B.cut)
    (k : W.BandTicket (.clear _) w i A B d f) : Clean 1 f := by
  refine clean_leg hw hl ?_ k
  intro j p n
  obtain ⟨l,sh⟩ := hs j
  rw [Nat.cast_one]
  exact Leg.xiA_coprime (fun t ht => (sh t ht).2) (fun t ht => (sh t ht).1)
    (fun t => (h _ t).symm)
    (Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)) _

/-! ## The locally bounded test for rational invertibility -/

abbrev archIgnore (W : WX C) : W.vpG (.rat _) ⥤ VP (archPlot C.R.W.arch) W.b (fun _ => ⊤) :=
  C.R.W.archAQHom.vp (fun _ _ _ => trivial)

lemma locally_reflect {x y : W.vpG (.rat _)} (f : x ⟶ y)
    (ha : IsIso (W.archIgnore.map f))
    (hl : ∀ {α : Type} (r : α → W.α), (W.b.comp r).Bounded →
      IsIso ((VP.reindex r).map f)) : IsIso f := by
  let S j := (Glass.rat C.R).live (W.support j)
  have hpt j : ∃ v, (v : y.raw j ⟶ x.raw j).over (S j) ∧ f.raw j ≫ v = 𝟙 _ ∧ v ≫ f.raw j = 𝟙 _ := by
    obtain ⟨⟨u,l,r⟩⟩ := hl (fun _ : Unit => j) ⟨W.b.u j, fun _ => le_rfl⟩
    exact ⟨u.raw (), u.over (), congrArg (·.raw ()) l, congrArg (·.raw ()) r⟩
  choose v vo vl vr using hpt
  refine ⟨⟨v, vo, ?_⟩, VP.Hom.ext vl, VP.Hom.ext vr⟩
  intro p q hp hq
  refine C.R.W.plotAQ_good_iff.mpr ⟨good_map_reverse f _ _ ha vl hp hq, fun t => ?_⟩
  let J := {j // W.b.u j ≤ t}
  obtain ⟨⟨u,_,ru⟩⟩ := hl (fun j : J => j.1) ⟨t,fun j => j.2⟩
  obtain ⟨d,hd,h⟩ := (C.R.W.plotAQ_good_iff.mp
    (u.good (y.license_pull hp _ .rfl) (x.license_pull hq _ .rfl))).2 t
  refine ⟨_,hd, fun j hj => ?_⟩
  have hur : u.raw ⟨j,hj⟩ ≫ f.raw j = 𝟙 _ := congrArg (·.raw ⟨j,hj⟩) ru
  have hv : v j = u.raw ⟨j,hj⟩ := by
    erw [← Category.id_comp (v j), ← hur, Category.assoc, vl, Category.comp_id]
  unfold present
  rw [hv]
  exact h ⟨j,hj⟩ hj

end P4.WX
end BSD


/-! ## Application with denominator -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat LegTwist QSlot

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I} {A B : Cut W.L}

theorem clean_denominator (hw : W.Valid w) (hl : W.Loose (.clear _)) (i : W.I) (n : ℕ)
    (h : Separates n A B)
    (hq : IsIso (increase (W.legSlot (.rat _) w i A) (legCut i B))) :
    CatCenter.Invertible n (increase (W.legSlot (.clear _) w i A) (legCut i B)) := by
  rcases eq_or_ne n 0 with rfl|nz
  · rw [Nat.cast_zero]; exact ⟨0, Limits.comp_zero, Limits.zero_comp⟩
  let X := W.legSlot (.clear _) w i A
  let p : Cut W.T := legCut i B
  have hx : IsPMat W.rays X := (leg_blank hw hl i A).pm
  have hy : IsPMat W.rays (Sat.translateBack p.val ⋙ X) := by
    rw [show Sat.translateBack p.val = (TMap.translate (-p.val)).functor from
      CategoryTheory.Functor.ext (fun _ => sub_eq_add_neg _ _) (fun _ _ _ => Subsingleton.elim ..)]
    exact hx.translate _
  suffices (n : Toll W.b).sh.Invertible (increase X p) by
    rwa [map_natCast] at this
  apply Toll.invertible_high (D := W.dial) _
    (fun j => by change (n : ℤ) ≠ 0; exact_mod_cast nz) hy hx
  filter_upwards [hy.repr_high, hx.repr_high] with d hyr hxr
  change (reps _).essImage ((Γ X).obj (d-p.val)) at hyr
  obtain ⟨_, ⟨r⟩⟩ := RepBy.exists_repBy hyr
  obtain ⟨_, ⟨t⟩⟩ := RepBy.exists_repBy hxr
  have k : Ticket X p d (r.send t (inc (Γ X) p d)) := ⟨r, t, r.rel_send ..⟩
  have kg := k.trans ((W.legTray w i A).pushSlot (.rat _)) rfl rfl
  rw [map_natCast]
  exact (r.invertible_iff t n (inc (Γ X) p d)).mp
    (clean_reflect_scale _ (clean_leg hw hl h k) (kg.iso hq))

open Leg

private lemma disj {a b c d : ℝ} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (m n : ℕ) (t : ℝ) :
    (m • band a b) t = 0 ∨ (n • band c d) t = 0 := by
  by_cases e : t < b
  · right
    rw [Leg.nsmul_apply, band_apply_of_le cd, ite_eq_right (fun h => e.not_ge (bc.trans h.1)),
      smul_zero]
  · left
    rw [Leg.nsmul_apply, band_apply_of_le ab, ite_eq_right (fun h => e h.2), smul_zero]

lemma interval_suite (z : ℕ)
    (h : ∀ j, ∃ a b c d : ℝ, ∃ m n : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
      Denom.Enough z a b c d m n ∧
      ((A.val j = m • Leg.band a b ∧ B.val j = n • Leg.band c d) ∨
       (B.val j = m • Leg.band a b ∧ A.val j = n • Leg.band c d))) :
    Separates z A B ∧ (∀ j t, A.val j t = 0 ∨ B.val j t = 0) := by
  constructor
  · intro j p k
    obtain ⟨a,b,c,d,m,n,ab,bc,cd,H,⟨e,f⟩|⟨e,f⟩⟩ := h j <;> rw [e, f]
    · obtain ⟨s,t,eq⟩ := band_bezoutA p k ab bc cd H
      exact ⟨t,s,(add_comm ..).trans eq⟩
    exact band_bezoutA p k ab bc cd H
  · intro j t
    obtain ⟨a,b,c,d,m,n,ab,bc,cd,_,⟨e,f⟩|⟨e,f⟩⟩ := h j <;> rw [e, f]
    · exact disj ab bc cd m n t
    exact (disj ab bc cd m n t).symm

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
