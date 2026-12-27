module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Stone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Fare

/-!
# Products via strict masks

Extend project-after-multiplying to real multipliers, then the wide
rectangle argument: split y in a wider rectangle into two parts
both separated (in some directions) from x, so two complementary
components of each product come from strict masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)

open Stone
variable {R} {D E F : R.Rect} {Z : R.W.arch.Space} {i : ℝ}
variable {U : R.sat.C} {x y : R.B.up.RL U}

abbrev Accept (Z : R.W.arch.Space) (D : R.Rect) (x : R.B.up.RL U) := Reads (lift Z D) x

/-- Available through the box. -/
def Avail (D : R.Rect) (x : R.B.up.RL U) :=
  (rGroup R D).part (R.q.up.Rcls x)

theorem Accept.avail (hx : Accept Z D x) : Avail D x := by
  obtain ⟨z,_,e⟩ := Reads.iff_exists.mp hx
  rw [Avail,←e]
  exact Subobject.arrow_part ..

theorem avail_iff :
    Avail D x ↔ Loc (fun a => (R.field D).RRead (R.B.up.Rpull a x)) :=
  Privacy.RGroup_iff (R.q_le_field D)

theorem Avail.mono (hx : Avail D x) (e : D ≤ E) : Avail E x :=
  avail_iff.mpr ((avail_iff.mp hx).mono fun _ h => h.of_le (R.field_mono e))

theorem Avail.mul (hx : Avail D x) (hy : Avail D y) : Avail D (x*y) :=
  avail_iff.mpr (((avail_iff.mp hx).and (avail_iff.mp hy)).mono
    fun _ h _ _ e => congrArg₂ (·*·) (h.1 _ _ e) (h.2 _ _ e))

theorem Avail.rep (hx : Avail D x) : ∃ z, forgetBox R D z = R.q.up.Rcls x :=
  (Subobject.part_apply ..).mp hx

/-- The low projection accepts. -/
def Faces (Z : R.W.arch.Space) (s : Box.Split i D E F) (x : R.B.up.RL U) :=
  Reads ((lift Z D).pull (splLow s)) x

theorem both (s : Box.Split i D E F) (x : R.B.up.RL U)
    (h : Faces Z s x) (k : Faces Z s.symm x) : Accept Z D x := by
  obtain ⟨z,_,e⟩ := Reads.iff_exists.mp h
  rw [Faces, Reads.iff e, Ban.Space.part_pull, Part.preimage_apply] at h k
  refine (Reads.iff e).mpr ?_
  have r : (splLow s).hom z + (splLow s.symm).hom z = z :=
    RAb.congr_apply (splLow_add s) z
  rw [← r]
  exact (lift Z D).sub.isGroup_part.add h k

variable (h : PathStable Z)
include h

theorem accept_iff (e : D ≤ E) (hx : Avail D x) :
    Accept Z D x ↔ Accept Z E x := by
  obtain ⟨z,r⟩ := hx.rep
  rw [Accept, Accept, Reads.iff r, Reads.iff ((forget_rise e (𝟙 U) z).trans r)]
  exact (lift_inc h e z).symm

theorem Accept.mono (hx : Accept Z D x) (e : D ≤ E) : Accept Z E x :=
  (accept_iff h e hx.avail).mp hx

private theorem faces_bit (l : Lens R D) (b : l.d.c.Basic)
    (m : l.Tint U) (k : m.Bit) (hy : Accept Z D y) :
    Faces Z l.split (R.B.up.toRL m.x*y) := by
  have a : Avail l.inlet (R.B.up.toRL m.x) :=
    avail_iff.mpr (.pure fun _ => (((R.field _).RRead_toRL _).mpr m.read).pull _)
  obtain ⟨w,r⟩ := ((a.mono (l.inlet_le.trans l.split.right)).mul hy.avail).rep
  rw [Faces,Reads.iff r,Ban.Space.part_pull,Part.preimage_apply]
  obtain ⟨z,hz,e⟩ := Reads.iff_exists.mp hy
  have c := (m.represents_real (𝟙 U) y z e _).mpr rfl
  have er (u : R.B.up.RL U) : R.B.up.Rpull (𝟙 U) u = u := by ext; simp
  rw [Lens.Tint.product,er,←r] at c
  have eq := (forget_splLow l.split w).trans ((projection_iff l.split w _).mpr c)
  rw [RAb.app_eq_iff] at eq
  rw [eq]
  exact lift_map h (.mask b k) le_rfl _ hz

theorem faces_product (l : Lens R D) (b : l.d.c.Basic)
    (hx : Avail l.inlet x) (hy : Accept Z D y) : Faces Z l.split (x*y) := by
  refine Reads.of_loc ((avail_iff.mp hx).mono fun a u => ?_)
  refine RRead_total (T := fun v => Faces Z l.split (v * R.B.up.Rpull a y))
    (Reads.isClosed.preimage (continuous_id.mul continuous_const))
    (fun _ _ s t => by rw [add_mul]; exact Reads.add s t)
    (fun _ _ s => by rw [smul_mul_assoc]; exact Reads.smul s _) ?_ u
  intro v r k
  exact faces_bit h l b ⟨v, fun i => by rcases k i with h|h <;> simp [h], r⟩ k (hy.pull a)

private theorem split_classes (s : Box.Split i D E F) (hy : Accept Z D y) :
    ∃ e f, ambient (lift Z E) e ∧ ambient (lift Z F) f ∧ R.q.up.Rcls y = e+f := by
  obtain ⟨z,hz,r⟩ := Reads.iff_exists.mp hy
  refine ⟨_,_,Part.mem_image _ (lift_map h (.proj s) (by decide) (𝟙 U) hz),
    Part.mem_image _ (lift_map h (.proj s.symm) (by decide) (𝟙 U) hz), ?_⟩
  suffices R.q.up.Rcls y = forgetBox R E ((s.proj R.VDiagram).arch.hom z) +
    forgetBox R F ((s.symm.proj R.VDiagram).arch.hom z) from this
  rw [←r,←forget_splLow,←forget_splLow,← (forgetBox R D).app_add]
  exact congrArg (fun x => forgetBox R D x) (RAb.congr_apply (splLow_add s) z).symm

theorem split_labels (s : Box.Split i D E F) (hy : Accept Z D y) :
    Loc (fun a => ∃ e f, Accept Z E e ∧ Accept Z F f ∧ R.B.up.Rpull a y = e+f) := by
  obtain ⟨e,f,he,hf,r⟩ := split_classes h s hy
  refine (R.q.up.loc_Rcls f).mono ?_
  rintro V a ⟨v,r'⟩
  refine ⟨_ - v,v,?_,?_,(sub_add_cancel _ v).symm⟩
  · rw [Accept,Reads,map_sub,r',← Privacy.res_Rcls,r,PreAb.res_add,add_sub_cancel_right]
    exact (ambient _).res a he
  · rw [Accept,Reads,r']
    exact (ambient _).res a hf

private def cut (D : R.Rect) (i : ℝ) (v : Place ℚ) (t : ℝ) :=
  D.update i (D i - ((D i).width * t) • Pole.atBase v)

variable {v w : Place ℚ}

omit h in
private theorem split_cut (p : 0 < (D i).width) (ne : v ≠ w) (t : ℝ)
    (a : 0 ≤ t) (b : t ≤ 1) :
    Box.Split i D (cut D i w (1-t)) (cut D i v t) := by
  let d : Desk := ⟨i,_,p,.atBase ne⟩
  simpa only [d.full_self rfl] using! d.split D a b

omit h in
private theorem faces_congr (s : Box.Split i D E F) {E' F'} (s' : Box.Split i D E' F')
    (e : E = E') (f : F = F') : Faces Z s x ↔ Faces Z s' x := by subst E F; rfl

private theorem separated (p : 0 < (D i).width) (ne : v ≠ w)
    (hx : Accept Z (cut D i v (2/3)) x) (hy : Accept Z (cut D i w (1/2)) y) :
    Accept Z D (x*y) := by
  let l : Lens R D :=
    ⟨⟨_,_,p,.atBase ne⟩,rfl,2/3,3/5,by norm_num,by norm_num,by norm_num⟩
  let k : Lens R D :=
    ⟨⟨_,_,p,.atBase ne.symm⟩,rfl,1/2,1-3/5,by norm_num,by norm_num,by norm_num⟩
  apply both l.split
  · exact faces_product h l ⟨_,_,ne,rfl⟩ hx.avail (hy.mono h (k.inlet_le.trans k.split.right))
  · have eq : l.high = k.low := by
      change cut D i v (3/5) = cut D i v (1-(1-3/5))
      rw [sub_sub_cancel]
    rw [mul_comm, faces_congr l.split.symm k.split eq rfl]
    exact faces_product h k ⟨_,_,ne.symm,rfl⟩ hy.avail (hx.mono h (l.inlet_le.trans l.split.right))

omit h in
theorem infinite_places : Infinite (Place ℚ) :=
  Infinite.of_injective (fun q : Nat.Primes => (Place.finite (ratPlace q)))
    (fun _ _ h => Place.finite.inj h)

attribute [local instance] infinite_places

private theorem widened (p : 0 < (D i).width)
    (hx : Accept Z (cut D i v (2/3)) x) (hy : Accept Z D y) :
    Accept Z D (x*y) := by
  obtain ⟨w,hw⟩ := exists_ne v
  obtain ⟨z,hz⟩ := ((Set.finite_singleton v).insert w).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hz
  have s := split_cut p hz.1 (1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at s
  refine Reads.of_loc ((split_labels h s hy).mono ?_)
  rintro V a ⟨e,f,he,hf,r⟩
  change Accept Z D (R.B.up.Rpull a x * R.B.up.Rpull a y)
  rw [r,mul_add]
  exact (separated h p hw.symm (hx.pull a) he).add (separated h p (Ne.symm hz.2) (hx.pull a) hf)

theorem Accept.mul (hx : Accept Z D x) (hy : Accept Z D y) : Accept Z D (x*y) := by
  -- triple a fresh axis
  obtain ⟨i,hi⟩ := D.finite_live.exists_notMem
  have w : (D i).width = R.b := by simp [show D i = R.ref from not_not.mp hi]
  obtain ⟨v,w',ne⟩ := exists_pair_ne (Place ℚ)
  let E := D.update i (D i + (2*R.b) • Pole.atBase v)
  have t : (E i).width = 3*R.b := by simp [E,w]; ring
  have p : 0 < (E i).width := by rw [t]; exact mul_pos (by norm_num) R.b_pos
  have eq : cut E i v (2/3) = D := by
    rw [cut,t,show 3*R.b*(2/3)=2*R.b by ring]
    simp [E]
  have le := (split_cut p ne (2/3) (by norm_num) (by norm_num)).right
  rw [eq] at le
  rw [accept_iff h le (hx.avail.mul hy.avail)]
  exact widened (v:=v) h p (by rwa [eq]) (hy.mono h le)

theorem product (hx : Reads Z x) (hy : Reads Z y) : Reads Z (x*y) := by
  have rx : Accept Z .base x := by rw [Accept,lift_base]; exact hx
  have ry : Accept Z .base y := by rw [Accept,lift_base]; exact hy
  simpa [Accept,lift_base] using rx.mul h ry

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
