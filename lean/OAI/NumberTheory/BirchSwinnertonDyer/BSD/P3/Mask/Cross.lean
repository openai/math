module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Dial

/-!
# Projected products respect contact interpolation

Interpolate one
spectator score against the splitting coordinate. Do the argument
at finite coefficients and return to integral labels by finite range.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

open Stone Privacy

variable {R : Realization} {D : R.Rect} {U : R.sat.C}

abbrev castM (m : ℕ) : ℤ →+ ZMod m := (Int.castRingHom _).toAddMonoidHom

abbrev reduce (R : Realization) (m : ℕ) :=
  R.q.up.push (castM m)

variable {S : R.B.up.Privacy}

theorem reduce_part (m : ℕ) {x : G R U}
    (hx : (S.group R.q.up ℤ).part x) :
    (S.group R.q.up _).part (reduce R m x) := by
  have h := Subobject.part_mono (group_le_pull (castM m)) hx
  rw [Subobject.part_pull] at h
  exact h

theorem of_reduce (hs : R.q.up ≤ S) {x : G R U}
    (hx : ∀ (m : ℕ) [NeZero m], (S.group R.q.up _).part (reduce R m x)) :
    (S.group R.q.up ℤ).part x := by
  refine (S.group R.q.up ℤ).part.of_loc ((loc_cls x).mono fun a ⟨y,e⟩ => ?_)
  obtain ⟨l,hl⟩ := y.range_finite.bddBelow
  obtain ⟨r,hr⟩ := y.range_finite.bddAbove
  let m := (r-l).toNat+1
  have k := (S.group R.q.up _).part.res a (hx m)
  rw [PreAb.Hom.natural,← e,reduce,cls,push_cls,cls_group_iff hs] at k
  rw [← e, cls,cls_group_iff hs]
  let f (z : ZMod m) : ℤ := (z-l).val + l
  suffices g : (y.map (castM m)).map f = y from g ▸ k.map f
  ext i
  have p := hl (Set.mem_range_self i)
  have q := hr (Set.mem_range_self i)
  change (↑((↑(y i) : ZMod m) - l).val : ℤ) + l = y i
  rw [← Int.cast_sub]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega), sub_add_cancel]

variable {d : Desk} {I : Arc}

theorem reduce_pr (m : ℕ) {x : G R U} (hx : through (d.full D) x) :
    reduce R m (pr d I x) = project (blocks R _) d I (reduce R m x) :=
  (sp R).project_map I (blocks_split ..) ((reduce R m).appAdd U)
    (fun _ _ => reduce_part m) hx

variable {i : ℝ} {f : Dial} {s : ℝ}

section

variable {M : Type} [AddCommGroup M]

abbrev chamberPart (D : R.Rect) (i : ℝ) (f : Dial) (s : ℝ) (x : R.q.up.W M U) :=
  (chamber R D i f s M).part x

theorem chamberPart.cls (x : R.B.up.L U M) :
    chamberPart D i f s (R.q.up.cls x) ↔ (field R D i f s).read x :=
  cls_group_iff (q_le_field ..) x

theorem chamberPart.fits {x : R.q.up.W M U} (hx : chamberPart D i f s x) :
    (blocks R M D).part x :=
  Subobject.part_mono (chamber_le ..) hx

theorem chamberPart.anti {x : R.q.up.W M U} (hx : chamberPart D i f s x) {t} (ht : t ≤ s) :
    chamberPart D i f t x :=
  Subobject.part_mono (chamber_anti R D i f M ht) hx

variable (hne : i ≠ d.i)
include hne

theorem project_preserve (I : Arc)
    {x : R.q.up.W M U} (hx : chamberPart (d.full D) i f s x) :
    chamberPart (d.full D) i f s (project (blocks R M) d I x) := by
  cases f with
  | pole p _ =>
    let D' := tighten R (d.full D) i p s
    have e : d.full D' = D' := d.full_self (by simp [D',tighten,hne.symm])
    change (blocks R M D').part _ at hx ⊢
    rw [← e] at hx ⊢
    exact (blocks_split R M).project_mem_full I hx

/-- Can also throw in the tail. -/
theorem project_cross {x : R.q.up.W M U}
    (hx : (blocks R M (d.high D I.r) ⊔ chamber R (d.full D) i f s M).part x) :
    chamberPart (d.full D) i f s (project (blocks R M) d I x) := by
  have h := (blocks_split R M).mono (d.high_le D I.r_nonneg)
  have fit := Subobject.part_mono (sup_le h (chamber_le ..)) hx
  rw [Subobject.part_sup,RAb.Part.add_apply] at hx
  refine (chamber R _ i f s M).part.of_loc (hx.mono fun a ⟨y,z,hy,hz,e⟩ => ?_)
  rw [← (blocks_split R M).project_res I a fit, ← e,
    (blocks_split R M).project_add I (Subobject.part_mono h hy) (chamberPart.fits hz),
    (blocks_split R M).project_kill_high I hy,zero_add]
  exact project_preserve hne I hz

end

variable [R.World] (hne : i ≠ d.i)
include hne

variable {x y : L R U}

theorem pr_cross {I K N : Arc} {a b e : ℝ}
    (hx : through (d.arc D I) (cls x))
    (hy : through (d.arc D K) (cls y))
    (ha : chamberPart (d.full D) i f a (cls x))
    (hb : chamberPart (d.full D) i f b (cls y))
    (hl : K.l < I.l) (hab : a < b)
    (t : ℝ) (hN : N.r ≤ (1-t)*I.l + t*K.l)
    (he : e ≤ t*b + (1-t)*a) :
    chamberPart (d.full D) i f e (pr d N (cls (x*y))) := by
  have hxy := (hx.mono (d.arc_le D I)).mul (hy.mono (d.arc_le D K))
  refine of_reduce (q_le_field ..) fun m _ => ?_
  rw [reduce_pr m hxy]
  have h₁ : chamberPart (d.full D) d.i d.dial I.l (cls x) := by
    rw [chamberPart,dial_chamber _ _ _ _ I.nonneg]
    exact hx.mono (d.arc_le_high D I le_rfl)
  have h₂ : chamberPart (d.full D) d.i d.dial K.l (cls y) := by
    rw [chamberPart,dial_chamber _ _ _ _ K.nonneg]
    exact hy.mono (d.arc_le_high D K le_rfl)
  have k := field_interp R _ _ _ _ _ hl hab t
    (((chamberPart.cls x).mp h₁).map (castM m))
    (((chamberPart.cls x).mp ha).map (castM m))
    (((chamberPart.cls y).mp h₂).map (castM m))
    (((chamberPart.cls y).mp hb).map (castM m))
  apply project_cross hne
  have hm : (x*y).map (castM m) = x.map (castM m) * y.map (castM m) := by
    ext; exact Int.cast_mul ..
  rw [reduce,cls,push_cls,hm,← dial_chamber R D _ d N.r_nonneg]
  exact Subobject.part_mono (sup_le_sup
    (chamber_anti R _ _ _ _ (by linarith only [hN]))
    (chamber_anti R _ _ _ _ (by linarith only [he]))) k

theorem pr_contact {c : Contact} {a b e : ℝ}
    (hx : through (d.arc D c.mult) (cls x))
    (hy : through (d.arc D c.input) (cls y))
    (ha : chamberPart (d.full D) i f a (cls x))
    (hb : chamberPart (d.full D) i f b (cls y))
    (he : Reaches c.slope a b e) :
    chamberPart (d.full D) i f e (pr d c.output (cls (x*y))) := by
  rcases lt_or_ge a b with hab | hab
  · exact pr_cross hne hx hy ha hb c.left_lt hab c.slope.lo
      (Contact.clip_le_interp c.left_lt _) (he _ ⟨le_rfl,c.slope.le⟩)
  have hi := he _ ⟨c.slope.le,le_rfl⟩
  rcases le_or_gt e b with h | h
  · apply project_preserve hne
    apply (chamberPart.cls (x*y)).mpr
    exact ((chamberPart.cls x).mp (ha.anti (h.trans hab))).zipWith
      ((chamberPart.cls y).mp (hb.anti h)) (· * ·)
  have hs : c.slope.hi < 1 := by
    refine c.hi_le.lt_of_ne fun hh => ?_
    rw [hh] at hi
    simp at hi
    exact h.not_ge hi
  have ba : b < a := by
    refine hab.lt_of_ne fun hh => ?_
    rw [← hh] at hi
    linarith only [hi,h]
  have hxy := (hy.mono (d.arc_le D _)).mul (hx.mono (d.arc_le D _))
  have p : pr d.flip c.output.rev (cls (y*x)) = pr d c.output (cls (y*x)) := by
    rw [pr,(sp R).project_flip _ hxy,Arc.rev_rev]
  rw [mul_comm,← p]
  exact pr_cross (d := d.flip) (I := c.input.rev) (K := c.mult.rev) hne
    (by simpa using hy) (by simpa using hx) hb ha
    (sub_lt_sub_left c.right_lt _) ba (1-c.slope.hi)
    (by simp only [Arc.rev_l,Arc.rev_r]; linarith only [c.right_eq hs])
    (by simpa [add_comm] using hi)

end BSD.P3.Mask

namespace BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

variable {R : Realization} {U V : R.sat.C} {A : Finset ℝ} {X D E : R.Rect}
  {d : Desk} {i : ℝ} {c : Contact}

theorem through.inf {x : G R U} (h : through D x) (k : through E x) :
    through (D ⊓ E) x := by
  rw [through,Z,blocks_inf,Subobject.part_inf]
  exact ⟨h,k⟩

theorem through.combine {x : G R U} (h : through D x) (off : On A E D)
    (on : ∀ i ∈ A, ∃ F, through F x ∧ F i ≤ E i) :
    through E x := by
  have key (s : Finset ℝ) (hs : s ⊆ A) :
      ∃ F, through F x ∧ F ≤ D ∧ ∀ i ∈ s, F i ≤ E i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨D,h,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨F,f,k,u⟩ := ih ((Finset.subset_insert _ _).trans hs)
      obtain ⟨G,g,v⟩ := on i (hs (Finset.mem_insert_self ..))
      refine ⟨_,f.inf g,inf_le_of_left_le k,fun j hj => ?_⟩
      rw [Box.inf_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact inf_le_of_right_le v
      · exact inf_le_of_left_le (u _ hj)
  obtain ⟨F,f,k,u⟩ := key A le_rfl
  exact f.mono fun i => if hi : i ∈ A then u i hi else (k i).trans_eq (off i hi)

def centerRect (R : Realization) (A : Finset ℝ) (X : R.Rect) (g : ℝ → Arc) : R.Rect :=
  fill A X (fun i => (g i).pole R.b)

theorem on_center (g) : On A X (centerRect R A X g) := on_fill _ _ _

namespace Scene

variable (s : Scene R d A X) {g : ℝ → Arc}
include s

theorem center_le (g) : centerRect R A X g ≤ X :=
  (on_center g).le (.refl _ _) fun i hi => by
    rw [centerRect,fill_in hi,s.ref i hi]
    exact Arc.pole_le_ref _ R.b_pos.le

/-- Multiplier rectangle (with the active centers and contact arc). -/
def stage (_s : Scene R d A X) (g : ℝ → Arc) (c : Contact) : R.Rect :=
  d.arc (centerRect R A X g) c.mult

theorem stage_le : s.stage g c ≤ centerRect R A X g :=
  (d.arc_le _ _).trans_eq (s.full (on_center g))

theorem stage_arc : s.stage g c ≤ d.arc X c.mult :=
  d.arc_mono (s.center_le g) le_rfl

variable {x : L R U} {z : G R V}
  (hx : through (s.stage g c) (cls x))
include hx

theorem loc_H (h : On A X D) (hz : through D z) (a : V ⟶ U) :
    Loc fun b => ∃ y, cls y = (G R).res b (pr d c.input z) ∧
      through (d.arc D c.input) (cls y) ∧
      (G R).res b (run (s.H c x) a z) =
        pr d c.output (cls (pull (b ≫ a) x * y)) := by
  have hp := (s.fits h hz).pr c.input
  have k := s.project_fits h hz c.input
  refine (loc_cls (pr d c.input z)).mono fun b ⟨y,e⟩ => ⟨y,e,e.symm ▸ hp.res b,?_⟩
  rw [H,run_comp,s.run_P _ a h hz,run_res _ _ _ (k.area h),← e]
  exact s.run_S (separated (hx.mono s.stage_arc)) _ h (by rw [e]; exact k.res b)

theorem common_H (h : On A X D) (hl : centerRect R A X g ≤ D)
    (hz : through D z) (a : V ⟶ U) :
    through D (run (s.H c x) a z) := by
  refine (Z R D).part.of_loc ((s.loc_H hx h hz a).mono fun b ⟨y,_,hy,e⟩ => ?_)
  rw [e]
  exact s.project_fits h
    (((hx.mono (s.stage_le.trans hl)).pull _).mul
      (hy.mono ((d.arc_le D _).trans_eq (s.full h)))) _

variable [R.World]

theorem dial_H (h : On A X D) (hl : centerRect R A X g ≤ D) (hi : i ∈ A)
    {f : Dial} {m n l : ℝ}
    (hm : chamberPart D i f m (cls x)) (hn : chamberPart D i f n z)
    (he : Reaches c.slope m n l) (a : V ⟶ U) :
    chamberPart D i f l (run (s.H c x) a z) := by
  refine (chamber R D i f l ℤ).part.of_loc
    ((s.loc_H hx h hn.fits a).mono fun b ⟨y,k,hy,e⟩ => ?_)
  rw [e,← s.full h]
  rw [← s.full h] at hm hn
  exact pr_contact (s.ne hi) ((hx.mono (d.arc_mono hl le_rfl)).pull _) hy
    (by rw [← res_cls]; exact (chamber R _ i f m ℤ).part.res _ hm)
    (by rw [k]; exact (chamber R _ i f n ℤ).part.res _ (project_preserve (s.ne hi) _ hn))
    he

/-- Version for arbitrary nonnegative tightening direction (possibly zero). -/
theorem pole_H (h : On A X D) (hl : centerRect R A X g ≤ D) (hi : i ∈ A)
    {p : Pole} (hp : 0 ≤ p) {m n l : ℝ}
    (hm : through (tighten R D i p m) (cls x))
    (hn : through (tighten R D i p n) z)
    (he : Reaches c.slope m n l) (a : V ⟶ U) :
    through (tighten R D i p l) (run (s.H c x) a z) := by
  rcases hp.eq_or_lt with rfl|hp
  · simpa [tighten] using s.common_H hx h hl (by simpa [tighten] using hn) a
  · exact s.dial_H hx h hl hi (f:=.pole p hp) hm hn he a

omit s hx [R.World] in
private theorem pole_meet (c : Contact) (p q z r : Pole) (hr : r = p ⊔ q)
    (h : c.slope.Match p p q z) :
    (r - (1-c.slope.hi) • (r-p)) ⊓ (r - c.slope.lo • (r-q)) ≤ z := by
  intro i
  rw [Pole.inf_apply]
  have e : r i = p i ⊔ q i := by rw [hr,Pole.sup_apply]
  rcases le_total (p i) (q i) with lt|gt
  · rw [sup_of_le_right lt] at e
    refine inf_le_of_left_le ?_
    have k := h _ ⟨c.slope.le,le_rfl⟩ i
    simp only [Pole.add_apply,Pole.sub_apply,Pole.smul_apply,e] at k ⊢
    linarith only [k]
  · rw [sup_of_le_left gt] at e
    refine inf_le_of_right_le ?_
    have k := h _ ⟨le_rfl,c.slope.le⟩ i
    simp only [Pole.add_apply,Pole.sub_apply,Pole.smul_apply,e] at k ⊢
    linarith only [k]

omit s hx [R.World] in
theorem le_tighten (h : D ≤ E) (i : ℝ) :
    D ≤ tighten R E i (E i - D i) 1 := by
  intro j
  by_cases e : j = i
  · simp [tighten,e]
  · simpa [tighten,e] using h j

theorem carries_H : Carries (c.band g) (s.H c x) := by
  intro D E m V a z hz
  change through D z at hz
  let M := centerRect R A X g
  let F := M ⊔ D
  have l : M ≤ F := le_sup_left
  have r : D ≤ F := le_sup_right
  have h : On A X F := (on_center g).sup m.src
  refine (s.common_H hx h l (hz.mono r) a).combine (m.tgt.symm.trans h) fun i hi => ?_
  have u : through M (cls x) := hx.mono s.stage_le
  have hl : Reaches c.slope 1 0 (1-c.slope.hi) := fun _ h => by linarith only [h.2]
  have hr : Reaches c.slope 0 1 c.slope.lo := fun _ h => by simpa using h.1
  have wl := s.pole_H hx h l hi (sub_nonneg.mpr (l i))
    (u.mono (le_tighten l i)) (by simpa [tighten] using hz.mono r) hl a (z:=z)
  have wr := s.pole_H hx h l hi (sub_nonneg.mpr (r i))
    (by simpa [tighten] using u.mono l) (hz.mono (le_tighten r i)) hr a
  refine ⟨_,wl.inf wr,?_⟩
  simp only [Box.inf_apply,tighten,Box.update_self,
    posPart_eq_self.mpr (sub_nonneg.mpr c.hi_le),posPart_eq_self.mpr c.slope.pos.le]
  exact pole_meet c _ _ _ _ (Box.sup_apply ..)
    (by simp only [M,centerRect,fill_in hi]; exact m.matchesAxis i hi)

end Scene

end BSD.P3.Mask

end OAI.NumberTheory.BirchSwinnertonDyer
