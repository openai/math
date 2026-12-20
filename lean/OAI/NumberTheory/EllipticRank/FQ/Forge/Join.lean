module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Charge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

namespace Assign
variable {F : Frame} {X Y : Material F} (U : Set (letters F).Store)
    (p : Assign X) (q : Assign Y)

def join : Assign (X.prod Y) := fun j =>
  if j.store ∈ U then (p j).comp (.fst _ _) else (q j).comp (.snd _ _)

theorem cut_join :
    (join U p q).cut U = (p.pre (.fst _ _)).cut U := by
  funext j; by_cases h : j.store ∈ U <;> simp [join,cut,h,pre]

theorem cut_join' :
    (join U p q).cut Uᶜ = (q.pre (.snd _ _)).cut Uᶜ := by
  funext j; by_cases h : j.store ∈ U <;> simp [join,cut,h,pre]

theorem pre_join :
    (join U p q).pre ((AddMonoidHom.id X.A).prod 0) = p.cut U := by
  funext j
  simp only [join,pre,cut]; split
  · rfl
  · exact AddMonoidHom.ext fun _ => (q j).map_zero

end Assign

namespace Firing
variable {z : Input} {x y : Bed z} {ω : Oracle.Eye} {v : Mode z}
variable {g h : Guard (abc z)}

section
variable (U : Region (abc z))

@[internal] def join (p : Firing x) (q : Firing y) : Firing (x.prod y) :=
  ★(Assign.join U p q)

variable {p : Firing x} {q : Firing y}

theorem Ok.join (hp : p.Ok ω v) (hq : q.Ok ω v) :
    (join U p q).Ok ω v := by
  refine ⟨hp.1.prod hq.1, fun j k => ?_⟩
  by_cases m : j.store ∈ U
  · convert (hp.2 j k).fst_pre hq.1 using 1
    standardize with m; simp [Assign.join,m]
  · convert (hq.2 j k).snd_pre hp.1 using 1
    standardize with m; simp [Assign.join,m]

/-- Combine free assignments (product source, variables partitioned). -/
theorem Free.join {s t r}
    (hp : p.Free ω v s) (hq : q.Free ω v t)
    (l : ∀ j : Key (abc z), j ∈ r → (j.store ∈ U → j ∈ s) ∧ (j.store ∉ U → j ∈ t)) :
    (join U p q).Free ω v r := by
  refine ⟨hp.mirror.prod hq.mirror,hp.ok.join U hq.ok,?_⟩
  intro w a ha
  obtain ⟨f,hf,e⟩ := hp.lifts a ha
  obtain ⟨d,hd,i⟩ := hq.lifts a ha
  refine ⟨_,hf.pair hd,?_⟩
  standardize with l e i
  intro j m
  specialize l j m
  unfold Assign.pre Assign.join
  split
  · exact e j (l.1 ‹_›)
  · exact i j (l.2 ‹_›)

end

section
variable {U : Region (abc z)}
variable (p : Firing x) (q : Firing y) (v)

theorem join_panel (i : g.On U) :
    Equal ((join U p q).panel v g) ((p.panel v g).pull (.fst x y)) := by
  std_named [e := i.cut_eq]
  have a := (Assign.join U p q).panel_cut v g U
  have b := (p.pre (Y := x.prod y) (.fst _ _)).panel_cut v g U
  rw [e,Assign.cut_join] at a
  rw [e,Assign.panel_pre] at b
  exact a.trans b.symm

theorem join_panel' (i : g.On Uᶜ) :
    Equal ((join U p q).panel v g) ((q.panel v g).pull (.snd x y)) := by
  std_named [e := i.cut_eq]
  have a := (Assign.join U p q).panel_cut v g Uᶜ
  have b := (q.pre (Y := x.prod y) (.snd _ _)).panel_cut v g Uᶜ
  rw [e,Assign.cut_join'] at a
  rw [e,Assign.panel_pre] at b
  exact a.trans b.symm

end

variable (ω v)

/-- Engine triangle law, from flow triangle with combined assignment. -/
theorem triangle (hg : (stock z).Ok g) (hh : (stock z).Ok h)
    {U} (i : g.On Uᶜ) :
    charge ω v g + charge ω v (cut U ▷ h) ≤ charge ω v (g ⊔ h) := by
  let p := back v (cut U ▷ h)
  let q := back v g
  have hp : p.Ok ω v := (free_back ω v (hh.cut U)).ok
  have hq : q.Ok ω v := (free_back ω v hg).ok
  have r := hp.join U hq
  have t := good_panel (join U p q) v r.1 hh
  have s := good_panel q v hq.1 hg
  rw [add_comm,sup_comm]
  refine le_trans ?_ (r.le (hh.sup hg))
  refine le_trans ?_ ((Song.triangle ω hp.1 t s).trans ?_)
  · refine add_le_add (le_of_eq ?_) le_rfl
    refine price_eq ω (good_panel p v hp.1 (hh.cut U)) (t.pull _ hp.1) ?_
    standardize
    rw [← Assign.panel_pre,Assign.pre_join]
    exact Assign.panel_cut _ _ _ _
  · apply le_of_eq
    refine price_eq ω (t.add (s.pull _ r.1)) (good_panel _ v r.1 (hh.sup hg)) ?_
    std_named [e := join_panel' v p q i]
    exact ((Assign.panel_union _ _ _ _).trans (Ties.add (.refl _) e)).symm

theorem root_mono (l : g ≤ h) : root g ≤ root h := by
  standardize with l; exact Finset.biUnion_subset_biUnion_of_subset_left _ l

theorem separate (hg : (stock z).Ok g) (hh : (stock z).Ok h)
    {U} (i : g.On U) (j : h.On Uᶜ) :
    charge ω v (g ⊔ h) = charge ω v g + charge ω v h := by
  let p := back v (g ⊔ h)
  have a : p.Free ω v _ := free_back ω v (hg.sup hh)
  have b := a.join U a (r := root (g ⊔ h)) (fun _ m => ⟨fun _ => m,fun _ => m⟩)
  have t := good_panel p v a.ok.1 hg
  have s := good_panel p v a.ok.1 hh
  rw [b.charge_eq (hg.sup hh) le_rfl, a.charge_eq hg (root_mono le_sup_left),
    a.charge_eq hh (root_mono le_sup_right), ← Song.price_prod ω t s]
  refine price_eq ω (good_panel _ v b.ok.1 (hg.sup hh)) (t.prod s) ?_
  std_named [e := join_panel v p p i, d := join_panel' v p p j]
  exact (Assign.panel_union _ _ _ _).trans (e.add d)
