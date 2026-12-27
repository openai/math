module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpsPatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Chain


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Rail

variable {α : Type} {n : α → ℕ}

namespace Log.VP

variable {R : Type*} [Ring R] {L : Plot R} {b : Budget α} {S : α → Subring R}

lemma affine_path {X Y : Vertex L b S n} (hn : Poly b.v (fun i => n i))
    (f : first b S X ⟶ first b S Y)
    (c : (reindex post).obj X ⟶ (reindex post).obj Y)
    (a : (reindex post).obj X ⟶ (reindex prev).obj X)
    (d : (reindex prev).obj Y ⟶ (reindex post).obj Y) :
    ∃ g : X ⟶ Y, (reindex (head n)).map g = f ∧
      (reindex post).map g = c + (a ≫ (reindex prev).map g ≫ d) := by
  let s (i) (j : Fin (n i + 1)) : X.raw ⟨i,j⟩ ⟶ Y.raw ⟨i,j⟩ :=
    Fin.induction (f.raw i)
      (fun k g => c.raw ⟨i,k⟩ + (a.raw ⟨i,k⟩ ≫ g ≫ d.raw ⟨i,k⟩)) j
  let g : X ⟶ Y :=
    (SingleStep.chain hn).arrow (fun _ => le_rfl)
      f c a d (fun t => s t.1 t.2) (fun _ => rfl) (fun _ => rfl)
  exact ⟨g,Hom.ext (fun _ => rfl),Hom.ext (fun _ => rfl)⟩


set_option backward.isDefEq.respectTransparency false in
lemma affine_path_reps {X Y : Obj (Vertex L b S n)} (hn : Poly b.v (fun i => n i))
    (hx : (reps _).essImage X) (hy : (reps _).essImage Y) :
    let H := Obj.change (reindex (head n))
    let P := Obj.change (reindex prev)
    let Q := Obj.change (reindex post)
    ∀ (f : H.obj X ⟶ H.obj Y) (c : Q.obj X ⟶ Q.obj Y)
      (a : Q.obj X ⟶ P.obj X) (d : P.obj Y ⟶ Q.obj Y),
      ∃ g : X ⟶ Y, H.map g = f ∧ Q.map g = c + (a ≫ P.map g ≫ d) := by
  obtain ⟨x,⟨e⟩⟩ := hx
  obtain ⟨y,⟨j⟩⟩ := hy
  intro H P Q f c a d
  have ef : ∃ f' : first b S x ⟶ first b S y,
      (reps _).map f' = H.map e.hom ≫ f ≫ H.map j.inv := (reps _).map_surjective _
  have ec : ∃ c' : (reindex post).obj x ⟶ (reindex post).obj y,
      (reps _).map c' = Q.map e.hom ≫ c ≫ Q.map j.inv := (reps _).map_surjective _
  have ea : ∃ a' : (reindex post).obj x ⟶ (reindex prev).obj x,
      (reps _).map a' = Q.map e.hom ≫ a ≫ P.map e.inv := (reps _).map_surjective _
  have ed : ∃ d' : (reindex prev).obj y ⟶ (reindex post).obj y,
      (reps _).map d' = P.map j.hom ≫ d ≫ Q.map j.inv := (reps _).map_surjective _
  obtain ⟨f',ef⟩ := ef
  obtain ⟨c',ec⟩ := ec
  obtain ⟨a',ea⟩ := ea
  obtain ⟨d',ed⟩ := ed
  obtain ⟨g,hg,eq⟩ := affine_path hn f' c' a' d'
  refine ⟨e.inv ≫ (reps _).map g ≫ j.hom, ?_, ?_⟩
  · have h : H.map ((reps _).map g) = _ :=
      (congrArg (reps _).map hg).trans ef
    rw [Functor.map_comp, Functor.map_comp, h]
    simp
  · have h : Q.map ((reps _).map g) = Q.map e.hom ≫
        (c + (a ≫ P.map e.inv ≫ P.map ((reps _).map g) ≫ P.map j.hom ≫ d)) ≫ Q.map j.inv := by
      refine (congrArg (reps _).map eq).trans ?_
      erw [Functor.map_add, ec, Functor.map_comp, Functor.map_comp, ea, ed]
      change Q.map e.hom ≫ c ≫ Q.map j.inv +
        ((Q.map e.hom ≫ a ≫ P.map e.inv) ≫
          P.map ((reps _).map g) ≫ P.map j.hom ≫ d ≫ Q.map j.inv) = _
      simp [Preadditive.add_comp, Preadditive.comp_add]
    simp [h]

end Log.VP

namespace P4

variable {I : Type} {R : Realization} [R.World] {b : Budget α}
  {B : α → AxBlock ℝ I}

namespace Route

abbrev nb (b : Budget α) (n : α → ℕ) : Budget (Node n) := b.comp Sigma.fst
abbrev eb (b : Budget α) (n : α → ℕ) : Budget (Edge n) := b.comp Sigma.fst

variable (R b B n) in
abbrev Nodes (n : α → ℕ) := Seen R (nb b n) (fun t => B t.1)

variable (R b B n) in
abbrev Edges (n : α → ℕ) := Seen R (eb b n) (fun t => B t.1)

abbrev begin : Nodes R b B n ⥤ Seen R b B := Seen.pull b (head n)
abbrev finish : Nodes R b B n ⥤ Seen R b B := Seen.pull b (tail n)
abbrev earlier : Nodes R b B n ⥤ Edges R b B n := Seen.pull _ prev
abbrev step : Nodes R b B n ⥤ Edges R b B n := Seen.pull _ post
abbrev constN (n : α → ℕ) : Seen R b B ⥤ Nodes R b B n := Seen.pull _ Sigma.fst
abbrev constE (n : α → ℕ) : Seen R b B ⥤ Edges R b B n := Seen.pull _ Sigma.fst

variable {X Y : Nodes R b B n}

omit [R.World] in
lemma path_induction (p : (s : Sonde R (nb b n) (fun t => B t.1)) → Prop)
    (base : ∀ s : Sonde R b B, p (s.over _ _ (head n)))
    (ind : ∀ s : Sonde R (eb b n) (fun t => B t.1),
      p (s.over _ _ prev) → p (s.over _ _ post)) :
    ∀ s, p s := by
  rintro ⟨⟨i,j⟩,q,l⟩
  induction j using Fin.induction with
  | zero => exact base ⟨i,q,l⟩
  | succ j ih => exact ind ⟨⟨i,j⟩,q,l⟩ ih

lemma path_ext {f g : X ⟶ Y}
    (base : begin.map f = begin.map g)
    (ind : ∀ s, earlier.map f s = earlier.map g s → step.map f s = step.map g s) :
    f = g :=
  funext (path_induction _ (congrFun base) ind)

lemma affine_unique
    (c : step.obj X ⟶ step.obj Y) (a : step.obj X ⟶ earlier.obj X)
    (d : earlier.obj Y ⟶ step.obj Y) {f g : X ⟶ Y}
    (base : begin.map f = begin.map g)
    (hf : step.map f = c + (a ≫ earlier.map f ≫ d))
    (hg : step.map g = c + (a ≫ earlier.map g ≫ d)) :
    f = g := by
  refine path_ext base (fun s h => ?_)
  rw [hf, hg]
  change c s + a s ≫ earlier.map f s ≫ d s = c s + a s ≫ earlier.map g s ≫ d s
  rw [h]

end Route
open Route

namespace Rig
variable {X Y : Nodes R b B n}

abbrev InRoute (X : Nodes R b B n) := Rig (saw ..) X
abbrev OnEdge (X : Edges R b B n) := Rig (saw ..) X

abbrev startN (u : InRoute X) : Rig (saw R b B) (begin.obj X) := u.pull (head n) .rfl
abbrev endN (u : InRoute X) : Rig (saw R b B) (finish.obj X) := u.pull (tail n) .rfl
abbrev preN (u : InRoute X) : OnEdge (earlier.obj X) := u.pull prev .rfl
abbrev stepN (u : InRoute X) : OnEdge (step.obj X) := u.pull Rail.post .rfl
abbrev pathConst {Z : Seen R b B} (z : Rig (saw ..) Z) (n : α → ℕ) :
    InRoute ((constN n).obj Z) := z.pull Sigma.fst .rfl
abbrev edgeConst {Z : Seen R b B} (z : Rig (saw ..) Z) (n : α → ℕ) :
    OnEdge ((constE n).obj Z) := z.pull Sigma.fst .rfl

variable {u : InRoute X} {v : InRoute Y} (hn : Poly b.v (fun i => n i))
    (hu : u.Represented) (hv : v.Represented)
    {f : begin.obj X ⟶ begin.obj Y}
    {c : step.obj X ⟶ step.obj Y} {a : step.obj X ⟶ earlier.obj X} {d : earlier.obj Y ⟶ step.obj Y}
include hn hu hv

lemma affine_exists
    (hf : u.startN.Lift v.startN f)
    (hc : u.stepN.Lift v.stepN c) (ha : u.stepN.Lift u.preN a) (hd : v.preN.Lift v.stepN d) :
    ∃ g, u.Lift v g ∧ begin.map g = f ∧ step.map g = c + (a ≫ earlier.map g ≫ d) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨g,hg,he⟩ := VP.affine_path_reps (S := fun i => R.live (B i).s) hn hu hv f c a d
  refine ⟨_,⟨g,rfl⟩,?_,?_⟩
  · exact (ap_pull (u := u) (v := v) (c := b) (head n) .rfl g).symm.trans
      (congrArg (u.startN.ap v.startN) hg)
  · refine (ap_pull (u := u) (v := v) (c := eb b n) Rail.post .rfl g).symm.trans
      ((congrArg (u.stepN.ap v.stepN) he).trans ?_)
    rw [ap_add, ap_comp (v := u.preN), ap_comp (v := v.preN)]
    exact congrArg (fun t => u.stepN.ap v.stepN c +
      (u.stepN.ap u.preN a ≫ t ≫ v.preN.ap v.stepN d))
      (ap_pull (u := u) (v := v) (c := eb b n) prev .rfl g)

lemma lift_affine {g : X ⟶ Y}
    (hf : u.startN.Lift v.startN (begin.map g))
    (hc : u.stepN.Lift v.stepN c) (ha : u.stepN.Lift u.preN a) (hd : v.preN.Lift v.stepN d)
    (he : step.map g = c + (a ≫ earlier.map g ≫ d)) : u.Lift v g := by
  obtain ⟨f,hf,e,ee⟩ := affine_exists hn hu hv hf hc ha hd
  exact hf.congr (affine_unique c a d e ee he)

omit hn hu hv
section
variable {Z : Seen R b B} (z : Rig (saw ..) Z) (n : α → ℕ)

lemma startN_pathConst : (z.pathConst n).startN = z :=
  (pull_comp z Sigma.fst (Budget.Le.refl (nb b n)) (head n) .rfl (Budget.Le.refl b)).symm.trans
    (pull_id z)

lemma endN_pathConst : (z.pathConst n).endN = z :=
  (pull_comp z Sigma.fst (Budget.Le.refl (nb b n)) (tail n) .rfl (Budget.Le.refl b)).symm.trans
    (pull_id z)

lemma preN_pathConst : (z.pathConst n).preN = z.edgeConst n :=
  (pull_comp z Sigma.fst (Budget.Le.refl (nb b n)) prev .rfl (Budget.Le.refl (eb b n))).symm

lemma stepN_pathConst : (z.pathConst n).stepN = z.edgeConst n :=
  (pull_comp z Sigma.fst (Budget.Le.refl (nb b n)) Rail.post .rfl (Budget.Le.refl (eb b n))).symm

end

variable {Z : Seen R b B} {z : Rig (saw ..) Z}

lemma Lift.endN_of_pathConst_left {g : (constN n).obj Z ⟶ Y}
    (hg : (z.pathConst n).Lift v g) :
    z.Lift v.endN (finish.map g) := by
  rw [← endN_pathConst z n]
  exact hg.pull (tail n) .rfl

lemma Lift.endN_of_pathConst_right {g : X ⟶ (constN n).obj Z}
    (hg : u.Lift (z.pathConst n) g) :
    u.endN.Lift z (finish.map g) := by
  rw [← endN_pathConst z n]
  exact hg.pull (tail n) .rfl

include hn hv in
lemma lift_path (hz : z.Represented) {g : (constN n).obj Z ⟶ Y}
    (hg : z.Lift v.startN (begin.map g))
    (hd : v.preN.Lift v.stepN d)
    (eq : step.map g = earlier.map g ≫ d) :
    (z.pathConst n).Lift v g := by
  refine lift_affine (u := z.pathConst n) hn (hz.pull _ _) hv ?_ (lift_zero ..)
    (a := 𝟙 ((constE n).obj Z)) ?_ hd ?_
  · rw [startN_pathConst]
    exact hg
  · rw [stepN_pathConst, preN_pathConst]
    exact lift_id _
  · erw [eq, zero_add, Category.id_comp]

end Rig
end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
