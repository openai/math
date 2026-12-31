module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street.Compare

/-!
# Rectangular subquotients in a street
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


namespace Street

open Set

variable {I : Type} [Fintype I] {u v w : Shape I}

structure Include (B : Street I) (u w : Shape I) where
  f : LatticeHom (B.b u).L (B.b w).L
  gap_f (x y) : gap (f x) (f y) = gap x y
  img (T : B.Action) (x) : f ((T.act u).img x) = f ⊥ ⊔ (T.act w).img (f x)

variable {B : Street I}

lemma Include.pre (p : B.Include u w) (T : B.Action) (x) :
    p.f ((T.act u).pre x) = p.f ⊤ ⊓ (T.act w).pre (p.f x) :=
  (show End.Lifts _ (endOf _) (endOf _) from p.img T).pre 1 (by simp [p.gap_f]) x

def Include.refl (B : Street I) (u) : B.Include u u :=
  ⟨.id _,fun _ _ => rfl,fun _ _ => (bot_sup_eq ..).symm⟩

def slice (B : Street I) (s : u.Slice w) : B.Include u w :=
  ⟨B.lift s,(B.fits s).gap_lift,fun t => t.img s⟩

def Include.trans (p : B.Include u v) (q : B.Include v w) : B.Include u w :=
  ⟨q.f.comp p.f,fun x y => (q.gap_f _ _).trans (p.gap_f x y),fun T x => by
    change q.f (p.f _) = q.f (p.f ⊥) ⊔ _
    rw [p.img,map_sup,q.img,← sup_assoc, sup_eq_left.mpr (OrderHomClass.monotone q.f bot_le)]
    rfl⟩

private lemma shrink {P : Shape I → Shape I → Prop}
    (refl : ∀ u, P u u) (one : ∀ u w, u.size ≤ w.size → ∀ i, (∀ j, j ≠ i → u j = w j) → P u w)
    (trans : ∀ u v w, u.size ≤ v.size → v.size ≤ w.size → P u v → P v w → P u w)
    (h : u.size ≤ w.size) : P u w := by
  classical
  suffices ∀ s : Finset I, (∀ j, j ∉ s → u j = w j) → P u w from this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing w with
  | empty =>
    intro e
    have : u = w := Shape.ext (funext fun j => e j (by simp))
    subst w; apply refl
  | @insert i s _ ih =>
    intro e
    let v := w.set i (u i) (u.pos i)
    have a : u.size ≤ v.size := by
      intro j; by_cases hj : j = i
      · subst j; exact (w.set_self ..).ge
      · exact le_trans (h j) (w.set_other _ _ hj).ge
    have b : v.size ≤ w.size := by
      intro j; by_cases hj : j = i
      · subst j; exact le_trans (w.set_self ..).le (h _)
      · exact (w.set_other _ _ hj).le
    refine trans u v w a b (ih a ?_) (one _ _ b i (fun _ hj => w.set_other _ _ hj))
    intro j hj; by_cases k : j = i
    · subst j; exact (w.set_self ..).symm
    · exact (e j (by simp [k,hj])).trans (w.set_other _ _ k).symm

def roof (b : I → ℝ) := ⋂ i, ray i (b i)

lemma roof_upper (b : I → ℝ) : UpperEvent (roof b) := .iInter fun _ => ray_upper ..

lemma cut_roof (B : Street I) (a : I → ℝ) :
    (B.b w).cube.cut (roof a) = ⨅ i, (B.b w).axis i (a i) := by
  rw [roof,Grid.cut_iInter _ (fun i => ray_upper i (a i))]
  simp_rw [Brick.cut]

lemma cut_fan (B : Street I) (a : I → ℝ) :
    (B.b w).cube.cut (fan a) = ⨆ i, (B.b w).axis i (a i) := by
  rw [fan,Grid.cut_iUnion _ (fun i => ray_upper i (a i))]
  simp_rw [Brick.cut]

private lemma bottom (B : Street I) (h : u.size ≤ w.size) :
    ∃ p : B.Include u w, ∀ s, UpperEvent s →
      p.f ((B.b u).cube.cut s) = (B.b w).cube.cut (roof u.size ∩ s) := by
  refine shrink (P := fun u w => ∃ p : B.Include u w, ∀ s, UpperEvent s →
      p.f ((B.b u).cube.cut s) = (B.b w).cube.cut (roof u.size ∩ s)) ?_ ?_ ?_ h
  · intro u
    refine ⟨.refl ..,fun s hs => ?_⟩
    rw [Grid.cut_inter _ (roof_upper _) hs, cut_roof]
    simp only [Frame.axis_width,iInf_top,top_inf_eq]; rfl
  · intro u w le i e
    let d : u.Slice w := ⟨i,0,u i,le_rfl,le i,sub_zero _,e⟩
    refine ⟨B.slice d,fun s hs => ?_⟩
    have a := Brick.fits_cube (B.fits d) hs
    have z : d.shift = 0 := by classical simp [Shape.Slice.shift,d]
    rw [(B.fits d).bot,(B.fits d).top,z] at a
    have t : (⨅ j, (B.b w).axis j (u j)) = (B.b w).axis i (u i) := by
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · subst j; exact le_rfl
      · rw [e _ hj,Frame.axis_width]; exact le_top
    rw [Grid.cut_inter _ (roof_upper _) hs,cut_roof,t,inf_comm]
    simpa [slice,d] using a
  · rintro u v w le _ ⟨p,pf⟩ ⟨q,qf⟩
    refine ⟨p.trans q,fun s hs => ?_⟩
    change q.f (p.f _) = _
    have g : roof u.size ⊆ roof v.size :=
      iInter_mono fun i _ => le_trans (neg_le_neg (le i))
    rw [pf _ hs,qf _ ((roof_upper _).inter hs),← inter_assoc,inter_eq_self_of_subset_right g]

def inset (a : I → ℝ) (s : Set (I → ℝ)) := {x | x+a ∈ s}

lemma inset_upper {s : Set (I → ℝ)} (h : UpperEvent s) (a) : UpperEvent (inset a s) :=
  ⟨h.meas.preimage (continuous_id.add continuous_const).measurable,
   fun _ _ le => h.upper (add_le_add_left le _)⟩

private lemma top (B : Street I) (h : u.size ≤ w.size) :
    ∃ p : B.Include u w, ∀ s, UpperEvent s →
      p.f ((B.b u).cube.cut s) =
        (B.b w).cube.cut (fan (w.size-u.size) ∪ inset (w.size-u.size) s) := by
  refine shrink (P := fun u w => ∃ p : B.Include u w, ∀ s, UpperEvent s →
      p.f ((B.b u).cube.cut s) =
        (B.b w).cube.cut (fan (w.size-u.size) ∪ inset (w.size-u.size) s)) ?_ ?_ ?_ h
  · intro u
    refine ⟨.refl ..,fun s hs => ?_⟩
    rw [Grid.cut_union _ (fan_upper _) (inset_upper hs _), cut_fan]
    simp [inset]; rfl
  · intro u w le i e
    let a := w.size-u.size
    have ha (j : I) (hj : j ≠ i) : a j = 0 := sub_eq_zero.mpr (e j hj).symm
    let d : u.Slice w :=
      ⟨i,a i,w i,sub_nonneg.mpr (le i),le_rfl,sub_sub_cancel ..,e⟩
    refine ⟨B.slice d,fun s hs => ?_⟩
    have g := Brick.fits_cube (B.fits d) (inset_upper hs a)
    have z : d.shift = a := by
      funext j; by_cases hj : j = i
      · subst j; exact d.shift_self
      · rw [ha _ hj, d.shift_other hj]
    rw [(B.fits d).bot,(B.fits d).top,z] at g
    have t : (⨆ j, (B.b w).axis j (a j)) = (B.b w).axis i (a i) := by
      refine le_antisymm (iSup_le fun j => ?_) (le_iSup (fun j => (B.b w).axis j (a j)) i)
      by_cases hj : j = i
      · subst j; exact le_rfl
      · rw [ha _ hj,Frame.axis_zero]; exact bot_le
    rw [Grid.cut_union _ (fan_upper _) (inset_upper hs _),cut_fan,t]
    simpa [slice,d,inset] using g
  · rintro u v w le _ ⟨p,pf⟩ ⟨q,qf⟩
    refine ⟨p.trans q,fun s hs => ?_⟩
    change q.f (p.f _) = _
    have g : fan (w.size-v.size) ⊆ fan (w.size-u.size) :=
      iUnion_mono fun i _ => le_trans (neg_le_neg (sub_le_sub_left (le i) _))
    have z : inset (w.size-v.size) (fan (v.size-u.size)) = fan (w.size-u.size) := by
      ext x
      simp only [inset,fan,ray,mem_ofPred_eq,mem_iUnion,Pi.sub_apply,Pi.add_apply]
      exact exists_congr fun _ => by constructor <;> intro <;> linarith
    have t : inset (w.size-v.size) (inset (v.size-u.size) s) = inset (w.size-u.size) s := by
      simp [inset,add_assoc]
    have add b (s t : Set (I → ℝ)) : inset b (s ∪ t) = inset b s ∪ inset b t := rfl
    rw [pf _ hs,qf _ ((fan_upper _).union (inset_upper hs _)),add,z,t,← union_assoc,
      union_eq_self_of_subset_left g]

/-- The rectangular subquotient from a to b uses endpoints
`roof b ∩ fan a` and `roof b` (take prefixes, divide by strips).
Embed the fresh system onto a lattice here, intertwining downsets
and *all actions*, including kernels as preimage of bottom. -/
theorem rectangle (B : Street I) (a b : I → ℝ) (ha : 0 ≤ a) (hb : b ≤ w.size)
    (hu : b - a = u.size) :
    ∃ p : B.Include u w, ∀ s, UpperEvent s →
      p.f ((B.b u).cube.cut s) =
        (B.b w).cube.cut (roof b ∩ (fan a ∪ inset a s)) := by
  have g : u.size ≤ b := hu ▸ sub_le_self _ ha
  let v : Shape I := ⟨b,fun i => (u.pos i).trans_le (g i)⟩
  obtain ⟨p,e⟩ := top B (show u.size ≤ v.size from g)
  obtain ⟨q,f⟩ := bottom B (show v.size ≤ w.size from hb)
  rw [show v.size - u.size = a by rw [← hu]; exact sub_sub_cancel ..] at e
  refine ⟨p.trans q,fun s hs => ?_⟩
  change q.f (p.f _) = _
  rw [e _ hs]
  exact f _ ((fan_upper _).union (inset_upper hs _))

attribute [local instance 10] Ranked.metricSpace

/-- If kernels agree on all rectangular subquotients (even just
the terminal rectangles) preimages agree on downsets. The terminal
rectangle from a amounts to modding out fan a. -/
theorem pre_of_same (T U : B.Action)
    (h : ∀ a, 0 ≤ a → (∀ i, a i < w i) →
      (T.act w).pre ((B.b w).cube.cut (fan a)) = (U.act w).pre ((B.b w).cube.cut (fan a)))
    {s} (hs : UpperEvent s) :
    (T.act w).pre ((B.b w).cube.cut s) = (U.act w).pre ((B.b w).cube.cut s) := by
  have t : (T.act w).pre ⊤ = (U.act w).pre ⊤ :=
    (T.act w).gc.u_top.trans (U.act w).gc.u_top.symm
  refine cut_induction _ (P := fun x => (T.act w).pre x = (U.act w).pre x)
    (isClosed_eq (T.continuous_pre w) (U.continuous_pre w)) ?_ t
    (fun x y g k => by rw [LocalLaw.RMap.pre_inf,LocalLaw.RMap.pre_inf,g,k]) hs
  intro a
  by_cases ha : ∀ i, a i < w i
  · let b (i) := max 0 (a i)
    have e : (B.b w).cube.cut (fan a) = (B.b w).cube.cut (fan b) := by
      rw [cut_fan,cut_fan]
      congr 1
      funext i
      rcases le_total (a i) 0 with p|p
      · rw [Frame.axis_bot _ _ p,show b i = 0 from max_eq_left p,Frame.axis_zero]
      · rw [show b i = _ from max_eq_right p]
    rw [e]
    exact h b (fun _ => le_max_left ..) (fun i => max_lt (w.pos i) (ha i))
  · push Not at ha
    obtain ⟨i,hi⟩ := ha
    have e : (B.b w).cube.cut (fan a) = ⊤ := by
      rw [cut_fan]
      exact top_unique (le_iSup_of_le i ((B.b w).axis_top i hi).ge)
    rw [e]
    exact t

end Street

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
