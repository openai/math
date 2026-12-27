module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Return
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Hom.ClosingNatural

/-!
# Closing into a fixed profile
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}
open Category Preadditive Limits Shore Rec P3.Paired P3.Vol

open OpenPort Laurent Returns

abbrev Gates := Finset (Place ℚ)

/-- Close finite places at integer depths k. -/
abbrev Hood (s : Gates) (a : Caps) (k : Place ℚ → ℤ) :=
  Closing sky s a 0 k

variable {C D : Shore R} {s : Gates} {a b : Caps} {k l : Place ℚ → ℤ}
    {q r : ℝ}

abbrev room (C : Shore R) (q : ℝ) (a : Caps) : ArchSea R :=
  litY (C.sea q) sky a arch_mem

abbrev hall (C : Shore R) (hs : arch ∈ s) : ArchSea R :=
  archY C s 0 hs

abbrev cover (C : Shore R) (q : ℝ) (e : Hood s a k) :
    litY (C.sea q) s 0 (e.sub arch_mem) ⟶ room C q a :=
  (lit R.W).map ((C.sea q).closeY arch_mem e)

/-- The edge to the compact port. -/
abbrev edge (C : Shore R) (e : Hood s a k) (hq : 0 ≤ q) :
    hall C (e.sub arch_mem) ⟶ room C q a :=
  cover C 0 e ≫ riseY C sky a arch_mem hq


variable (e : Hood s a k) (d : Hood s b l)
    {u : C ⟶ D} {m : C.sea q ⟶ D.sea r}

-- Also in OpenPort.Shut.
lemma cover_comm (h : m.AllowsOff sky a b) :
    cover C q e ≫ litYMap sky a b arch_mem m =
      litYMap s 0 0 (e.sub arch_mem) m ≫ cover D r d := by
  unfold cover litYMap
  rw [← Functor.map_comp, ← Functor.map_comp, Atlantic.Hom.actY_closeY arch_mem e d h]

lemma edge_eq (C : Shore R) (hq : 0 ≤ q) :
    edge C e hq = riseY C s 0 (e.sub arch_mem) hq ≫ cover C q e :=
  cover_comm e e (rise_off _ _)


lemma edge_square (hq : 0 ≤ q) (h : q ≤ r)
    (rep : u.Rep m) (w : u.Spends a b) (y : OpenPort.Good D) :
    edge C e hq ≫ litYMap sky a b arch_mem m =
      archYMap s 0 0 (e.sub arch_mem) u ≫ edge D d hq ≫ riseY D sky b arch_mem h := by
  rw [edge,assoc,riseY,litYMap_comp arch_mem (rep.spends.mp w),
      cover_comm e d ((rep.pre hq).spends.mp w)]
  rw [edge,assoc,riseY_comp, ←edge, edge_eq, archY_rule'_assoc _ _ _ _ y _ (rep.pre hq)]


abbrev porch (C : Shore R) (hs : arch ∈ s) : Cloud R :=
  (cirrus R).obj ((C.sea 0).Y s 0 hs)

lemma porch_nonneg (C : Shore R) (hs : arch ∈ s) :
    Shallow (porch C hs) :=
  ((C.sea 0).model s 0 hs).Y_nonneg

private lemma seam {P Q : Shore.L R} (w : P ⟶ Q) (h : Shallow ((cirrus R).obj P)) :
    unmix h ((cirrus R).map w) = (lit R.W).map w := rfl

lemma bringP_lit (a b : Caps) (m : C.sea q ⟶ D.sea r) :
    bringP a b m = litYMap sky a b arch_mem m :=
  seam (m.actY sky a b arch_mem) _

lemma edge_signal (hq : 0 ≤ q) (h : q ≤ r)
    (w : u.Pays q a r b) (y : OpenPort.Good D)
    {z : hall C (e.sub arch_mem) ⟶ hall D (d.sub arch_mem)}
    (hz : z = archYMap s 0 0 (e.sub arch_mem) u) :
    SignalStep r u (remix (I := porch C (e.sub arch_mem)) (porch_nonneg D (d.sub arch_mem)) z)
      (remixY (q := q) (a := a) (edge C e hq)) (remixY (q := q) (a := b) (edge D d hq)) := by
  subst z
  refine signal_step_p (porch_nonneg C (e.sub arch_mem)) _ w.reaches.spec h ?_
  rw [bringP_lit,bringP_lit]
  exact (edge_square e d hq h w.reaches.spec w.spends y)



abbrev halls (X : ℤ → Shore R) (hs : arch ∈ s) (n : ℤ) :=
  hall (X n) hs

abbrev gates (X : ℤ → Shore R) (hs : arch ∈ s) : Slots (Cloud R) :=
  mist (weave fun n => (fog R).obj (((X n).sea 0).Y s 0 hs))

variable {X : ℤ → Shore R} {r₀ : Radii} {L : Loom r₀ X}
    {x : Blocks X} {M : Motif L x} {p : Profile} {K : ℤ → Place ℚ → ℤ}

lemma Lantern.gate
    (A : Lantern M) (hp : Stable x p) (hs : arch ∈ s)
    (hq : 0 ≤ r₀.ell) (e : ∀ n, Hood s (p n) (K n))
    (z : Blocks (halls X hs)) (hz : IsDiff z)
    (law : ∀ t n, z.get t n = archYMap s 0 0 hs (x.get t n))
    (y : ∀ n, OpenPort.Good (X n))
    (c : Closes (turn (pass z hz)) (fun n => edge (X n) (e n) hq)) :
    ∃ j : pass z hz ⟶ A.wind hp, Ticket _ _ (turn (pass z hz)) (turn _) j.f := by
  refine A.ticket hp (gates X hs) (fun n => porch_nonneg (X n) hs)
    z hz (fun n => edge (X n) (e n) hq) c (fun t n => ?_)
  exact edge_signal (e n) (e (t.dst n)) hq
    (le_add_of_nonneg_right L.stack.gain_nonneg)
    ((M.admits hp r₀.a_ell le_rfl).1 t n) (y _) (law t n)



/-! ## Closing tails -/

section
variable (C)

abbrev hatch : room C 0 a ⟶ hall C (e.sub arch_mem) :=
  (lit R.W).map (((C.sea 0).closeYSES arch_mem e).s)

lemma hatch_cover : hatch C e ≫ cover C 0 e = 𝟙 _ := by
  rw [hatch,cover,← Functor.map_comp,Splitting.s_p,CategoryTheory.Functor.map_id]

abbrev lip (hs : arch ∈ s) (v : Closings sky s) :
    archL C v ⟶ hall C hs :=
  archProj C s 0 hs v.place

lemma lip_high (hq : 0 ≤ q) (v : Closings sky s) (m : ℤ) :
    (lip C (e.sub arch_mem) v ≫ edge C e hq).mat.Allows (k v) m := by
  let A := C.sea 0
  have h : tailIn A v (k v) ≫ lip C (e.sub arch_mem) v ≫ cover C 0 e = 0 := by
    rw [tailIn,lip,archProj,litProj,cover,← Functor.map_comp,← Functor.map_comp,assoc,
      Atlantic.tail_closeY,Functor.map_zero]
  have h' : (litGallery A v).tail (k v) ≫ lip C (e.sub arch_mem) v ≫ edge C e hq = 0 := by
    rw [← tailOut_in,edge,assoc,reassoc_of% h,zero_comp,comp_zero]
  refine .of_zero fun y x hx _ => ?_
  rw [← (litGallery_flush A v (k v)).left_yes _ y hx,
      ← MatSystem.mat_comp,h']
  rfl


abbrev hatchCol (v : Closings sky s) :
    hall C (e.sub arch_mem) ⟶ archL C v :=
  (lit R.W).map (((C.sea 0).closeYSES arch_mem e).r ≫ RCat.σπ _ v) ≫
    tailIn _ _ (k v)

lemma hatch_high (v : Closings sky s) :
    (hatchCol C e v).mat.Allows 0 (k v) := by
  have h : hatchCol C e v ≫ (litGallery (C.sea 0) v).tail (k v) = hatchCol C e v := by
    rw [hatchCol,assoc,tailIn_tail]
  rw [← h,MatSystem.mat_comp]
  exact .of_zero fun y x _ hy =>
    (litGallery_flush _ _ _).right_no _ x (not_le.mpr hy)


lemma hatch_total [Fintype (Closings sky s)] :
    ∑ v : Closings sky s, hatchCol C e v ≫ lip C (e.sub arch_mem) v =
      𝟙 _ - cover C 0 e ≫ hatch C e := by
  rw [eq_sub_iff_add_eq]
  simp only [hatchCol,lip,archProj,litProj,tailIn,cover,hatch,← Functor.map_comp,
    ← Functor.map_sum,← Functor.map_add]
  simp_rw [assoc, ← Atlantic.σι_tailsIn_assoc]
  simp_rw [← assoc (RCat.σπ ((C.sea 0).tailSlices sky s k) _)]
  rw [← comp_sum,← sum_comp, RCat.sigma_total, id_comp,
      Splitting.total, CategoryTheory.Functor.map_id]

end

section

variable (hq : 0 ≤ q)

/-- Qualitative inputs for a closing test. -/
structure TailMarks
    (T : End (hall C (e.sub arch_mem))) (m : ℝ) where
  pos (v : Closings sky s) : 1 ≤ k v
  op (v : Closings sky s) : End (archL C v)
  moves (v) : op v ≫ lip C (e.sub arch_mem) v = lip C (e.sub arch_mem) v ≫ T
  double (v : Closings sky s) {j} : k v ≤ j → (op v).mat.Allows j (2*j)
  drop v : (lip C (e.sub arch_mem) v).mat.Drop m

variable {e} {T : End (hall C (e.sub arch_mem))} {m' : ℝ}
    {g : room C q a ⟶ room C 0 a}

def TailMarks.test (t : TailMarks e T m')
    (hr : riseY C sky a arch_mem hq ≫ g = 𝟙 _) [Fintype (Closings sky s)] :
    TailTest (Closings sky s) T (edge C e hq) (g ≫ hatch C e) m' where
  L v := archL C v
  cut v := k v
  pos := t.pos
  proj := lip C (e.sub arch_mem)
  op := t.op
  move := t.moves
  double := t.double
  drop := t.drop
  zero := lip_high C e hq
  span := ⟨hatchCol C e,hatch_high C e,by
    rw [hatch_total,edge,assoc,reassoc_of% hr]⟩

end


structure HoodPrice (hq : 0 ≤ q) (e : ∀ n, Hood s (p n) (K n)) (X : ℤ → Shore R) : Prop where
  cover : ClearSlotsMap _ _ (fun n => Compare.cover (X n) 0 (e n))
  hatch : ClearSlotsMap _ _ (fun n => Compare.hatch (X n) (e n))
  rise : ClearSlotsMap _ _ (fun n => riseY (X n) sky (p n) arch_mem hq)
  down : ∃ g : ∀ n, room (X n) q (p n) ⟶ room (X n) 0 (p n),
    ClearSlotsMap _ _ g ∧
    (∀ n, riseY (X n) sky (p n) arch_mem hq ≫ g n = 𝟙 _) ∧
    (∀ n, g n ≫ riseY (X n) sky (p n) arch_mem hq = 𝟙 _)



lemma edge_close {hq : 0 ≤ q} {hs : arch ∈ s}
    {e : ∀ n, Hood s (p n) (K n)}
    (price : HoodPrice hq e X)
    {T : ∀ n, End (halls X hs n)} (fast : Fast _ T)
    {m : ℤ → ℝ} (hd : Moderate lane m)
    (t : ∀ n, TailMarks (e n) (T n) (m n)) :
    Closes T (fun n => edge (X n) (e n) hq) := by
  obtain ⟨g,hg,r,r'⟩ := price.down
  have ret (n) : (g n ≫ hatch (X n) (e n)) ≫ edge (X n) (e n) hq = 𝟙 _ := by
    rw [assoc,edge,← assoc (hatch ..),hatch_cover,id_comp,r']
  let := Fintype.ofFinite (Closings sky s)
  refine ⟨_, ticket_of_tail (fun _ => Closings sky s) fast ?_
      (price.cover.comp price.rise) (hg.comp price.hatch) ret hd
      (fun n => (t n).test hq (r n)), ret⟩
  exact fun n => (((X n).sea q).model _ _ _).Y_nonneg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare
