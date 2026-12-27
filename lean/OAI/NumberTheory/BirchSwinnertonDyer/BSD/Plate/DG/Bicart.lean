module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG

/-!
# Bicartesian squares (up to quasi-isomorphism)
-/

open Function

variable {A B C D A' B' C' D' E E' : DG} {k : ℤ} {R : Type} [CommRing R]

variable {p : A.Hom B} {q : A.Hom C} {i : B.Hom D} {j : C.Hom D}
  {p' : A'.Hom B'} {q' : A'.Hom C'} {i' : B'.Hom D'} {j' : C'.Hom D'}

/-- A square of complexes

    A -p→ B
    q     i
    ↓     ↓
    C -j→ D

which commutes strictly and for which the map of vertical fibers is a
quasiisomorphism. Equivalently, a strict triangle

    A → B×C → D

with maps `(p,q)` and `i-j`. -/
structure Bicart (p : A.Hom B) (q : A.Hom C) (i : B.Hom D) (j : C.Hom D) : Prop where
  comm (x) : i (p x) = j (q x)
  qi : (q.fiberMap i p j comm).QI

namespace Bicart

theorem iff_qi (e : ∀ x, i (p x) = j (q x)) :
    Bicart p q i j ↔ (q.fiberMap i p j e).QI :=
  ⟨fun h => h.qi, fun h => ⟨e, h⟩⟩

section
variable (p q i j) (e : ∀ x, i (p x) = j (q x))

/-- Interchange the fibers of a commutative square. -/
def switch : (q.fiberMap i p j e).Fiber.Hom
    (p.fiberMap j q i (fun x => (e x).symm)).Fiber := by
  refine .mkZero
    { toFun := fun x => ((x.1.1, x.2.1), (x.1.2, -x.2.2))
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp [add_comm] }
    (.of_part ?_) ?_
  · intro k x; ext <;> simp
  · intro x; ext <;> simp; rw [sub_add_eq_sub_sub_swap]

@[simp] theorem switch_apply (x) :
    switch p q i j e x = ((x.1.1, x.2.1), (x.1.2, -x.2.2)) := rfl

theorem switch_linear (R : Type) [CommRing R]
    [Module R A] [Module R B] [Module R C] [Module R D] :
    (switch p q i j e).Linear R := by
  intro r x
  exact Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (smul_neg r x.2.2).symm)

theorem switch_bijective : Bijective (switch p q i j e) :=
  bijective_iff_has_inverse.mpr ⟨switch q p j i (fun x => (e x).symm),
    fun x => by simp, fun x => by simp⟩

end

/-! Horizontal pasting. -/

section

variable {p₂ : B.Hom E} {j₂ : D.Hom E'} {i₂ : E.Hom E'}
variable (e : ∀ x, i (p x) = j (q x)) (e₂ : ∀ x, i₂ (p₂ x) = j₂ (i x))

theorem comp_iff :
    Bicart (p₂.comp p) q i₂ (j₂.comp j) ↔
      ((i.fiberMap i₂ p₂ j₂ e₂).comp (q.fiberMap i p j e)).QI := by
  rw [iff_qi (by simp [e₂, e] : ∀ x, i₂ ((p₂.comp p) x) = (j₂.comp j) (q x))]
  have : ∀ h, q.fiberMap i₂ (p₂.comp p) (j₂.comp j) h =
      (i.fiberMap i₂ p₂ j₂ e₂).comp (q.fiberMap i p j e) := by
    intro
    ext <;> simp
  rw [this]

theorem comp (h : Bicart p q i j) (h' : Bicart p₂ i i₂ j₂) :
    Bicart (p₂.comp p) q i₂ (j₂.comp j) :=
  (comp_iff h.comm h'.comm).mpr (h'.qi.comp h.qi)

theorem comp_right_iff (h : Bicart p q i j) (e₂ : ∀ x, i₂ (p₂ x) = j₂ (i x)) :
    Bicart (p₂.comp p) q i₂ (j₂.comp j) ↔ Bicart p₂ i i₂ j₂ := by
  rw [comp_iff h.comm e₂, iff_qi e₂, h.qi.comp_right_iff]

theorem comp_left_iff (h : Bicart p₂ i i₂ j₂) (e : ∀ x, i (p x) = j (q x)) :
    Bicart (p₂.comp p) q i₂ (j₂.comp j) ↔ Bicart p q i j := by
  rw [comp_iff e h.comm, iff_qi e, h.qi.comp_left_iff]

end

theorem flip (h : Bicart p q i j) : Bicart q p j i := by
  rw [iff_qi (fun x => (h.comm x).symm), Hom.qi_iff_fiber_acyclic]
  exact ((Hom.qi_of_bijective _ (switch_bijective p q i j h.comm)).acyclic_iff.mp
    ((Hom.qi_iff_fiber_acyclic _).mp h.qi))

theorem qi_iff (h : Bicart p q i j) : q.QI ↔ i.QI := by
  rw [Hom.qi_iff_fiber_acyclic, Hom.qi_iff_fiber_acyclic, h.qi.acyclic_iff]

theorem of_qi (e : ∀ x, i (p x) = j (q x)) (hp : p.QI) (hj : j.QI) :
    Bicart p q i j :=
  ⟨e, Hom.fiberMap_qi _ _ _ _ _ hp hj⟩

theorem equiv
    (u : A.Hom A' k) (v : B.Hom B' k) (w : C.Hom C' k) (z : D.Hom D' k)
    (ep : ∀ x, p' (u x) = v (p x)) (eq : ∀ x, q' (u x) = w (q x))
    (ei : ∀ x, i' (v x) = z (i x)) (ej : ∀ x, j' (w x) = z (j x))
    (e : ∀ x, i (p x) = j (q x)) (e' : ∀ x, i' (p' x) = j' (q' x))
    (hu : u.QI) (hv : v.QI) (hw : w.QI) (hz : z.QI) :
    Bicart p q i j ↔ Bicart p' q' i' j' := by
  rw [iff_qi e, iff_qi e', Hom.QI, Hom.QI]
  have h : (i.fiberMap i' v z ei).H ∘ (q.fiberMap i p j e).H =
      (q'.fiberMap i' p' j' e').H ∘ (q.fiberMap q' u w eq).H :=
    funext (Hom.H_comm (by intro; ext <;> simp [ep,ej]))
  rw [← (i.fiberMap_qi i' v z ei hv hz).bijective.of_comp_iff', h,
    (q.fiberMap_qi q' u w eq hu hw).bijective.of_comp_iff]

theorem iff_triangle : Bicart p q i j ↔ Triangle (p.prod q) (i.coprod (-j)) := by
  by_cases e : ∀ x, i (p x) = j (q x)
  · have z : ∀ x, (i.coprod (-j)) ((p.prod q) x) = 0 := by simp [e]
    rw [iff_qi e, Triangle.iff_lift z,
      Hom.qi_iff_fiber_acyclic, Hom.qi_iff_fiber_acyclic]
    let f : (q.fiberMap i p j e).Fiber.Hom
        ((i.coprod (-j)).fiberLift (p.prod q) z).Fiber :=
      .mkZero
        { toFun := fun x => (x.1.1, (x.2.1,x.1.2), x.2.2)
          map_zero' := rfl, map_add' := fun _ _ => rfl }
        (.of_part (fun _ _ => rfl))
        (by intro; ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc])
    exact (f.qi_of_bijective (bijective_iff_has_inverse.mpr
      ⟨fun x => ((x.1,x.2.1.2),(x.2.1.1,x.2.2)),fun _ => rfl, fun _ => rfl⟩)).acyclic_iff
  · exact iff_of_false (fun h => e h.comm)
      (fun h => e fun x => sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h.zero x))

variable (s : Bicart p q i j)
include s

theorem triangle : Triangle (p.prod q) (i.coprod (-j)) :=
  iff_triangle.mp s

/-- Connecting morphism (sign as in `Triangle` and `SES`: lift, d). -/
abbrev δ : D.H.Hom A.H 1 := s.triangle.δ

theorem δ_linear [Module R A] [Module R B] [Module R C] [Module R D]
    [A.Linear R] [B.Linear R] [C.Linear R] [D.Linear R]
    (hp : p.Linear R) (hq : q.Linear R) (hi : i.Linear R) (hj : j.Linear R) :
    s.δ.Linear R :=
  s.triangle.δ_linear (hp.prod hq) (hi.coprod hj.neg)

theorem δ_eq_iff {x y} (hx : D.Cycle x) (hy : A.Cycle y) :
    s.δ (D.cl x hx) = A.cl y hy ↔
    ∃ b c, p y = B.d b ∧ q y = C.d c ∧ D.Boundary (i b - j c - x) := by
  rw [s.triangle.δ_eq_iff]
  constructor
  · rintro ⟨⟨b,c⟩,e,r⟩
    exact ⟨b,c, congrArg Prod.fst e, congrArg Prod.snd e, by rw [sub_eq_add_neg (i b)]; exact r⟩
  · rintro ⟨b,c,p,q,r⟩
    rw [sub_eq_add_neg (i b)] at r
    exact ⟨(b,c),Prod.ext p q,r⟩

theorem δ_eq {x y} (hx : D.Cycle x) (hy : A.Cycle y)
    (b c) (pb : p y = B.d b) (qc : q y = C.d c) (e : i b - j c = x) :
    s.δ (D.cl x hx) = A.cl y hy :=
  (s.δ_eq_iff hx hy).mpr
    ⟨b,c,pb,qc,by simp [e]⟩

theorem flip_δ : s.flip.δ = -s.δ := by
  ext x
  obtain ⟨x,hx,rfl⟩ := D.exists_cl x
  obtain ⟨y,hy,e⟩ := A.exists_cl (s.δ (D.cl x hx))
  obtain ⟨b,c,pb,qc,r⟩ := (s.δ_eq_iff hx hy).mp e.symm
  rw [Hom.neg_apply, ← e, ← cl_neg, s.flip.δ_eq_iff]
  exact ⟨-c,-b,by simp [qc],by simp [pb],by simpa [sub_eq_add_neg, add_comm] using r⟩

theorem naturality (s' : Bicart p' q' i' j')
    (u : A.Hom A' k) (v : B.Hom B' k) (w : C.Hom C' k) (z : D.Hom D' k)
    (ep : ∀ x, p' (u x) = v (p x)) (eq : ∀ x, q' (u x) = w (q x))
    (ei : ∀ x, i' (v x) = z (i x)) (ej : ∀ x, j' (w x) = z (j x)) (x) :
    s'.δ (z.H x) = tw k (u.H (s.δ x)) :=
  s.triangle.naturality s'.triangle u (v.prodMap w) z
    (fun x => Prod.ext (ep x) (eq x)) (by simp [ei,ej]) x

theorem δ_of_fiberIn (y) (x)
    (h : (q.fiberMap i p j s.comm).H y = -i.fiberIn.H x) :
    s.δ x = q.fiberFst.H y := by
  obtain ⟨x,hx,rfl⟩ := D.exists_cl x
  obtain ⟨y,hy,rfl⟩ := q.Fiber.exists_cl y
  rw [Hom.H_cl,Hom.H_cl,← cl_neg,cl_eq,sub_neg_eq_add] at h
  obtain ⟨⟨b,d⟩,e⟩ := h
  rw [Hom.H_cl,s.δ_eq_iff]
  have p := congrArg Prod.fst e
  have i := congrArg Prod.snd e
  simp at p i
  refine ⟨b,y.2,p.symm,((Hom.Fiber.cycle_iff q).mp hy).2,d,?_⟩
  rw [sub_sub,← i,sub_sub_cancel]

theorem δ_via_fiber (x) : s.δ x =
    - q.fiberFst.H (((q.fiberMap i p j s.comm).H.inverse s.qi) (i.fiberIn.H x)) := by
  rw [← map_neg]
  exact s.δ_of_fiberIn _ _ (by rw [map_neg, Hom.apply_inverse])

variable (s' : Bicart p' q' i' j')

theorem δ_pair_left
    (u : A.Pair E A') (v : B.Pair E B') (w : C.Pair E C') (z : D.Pair E D')
    (ep : ∀ x y, p' (u x y) = v (p x) y) (eq : ∀ x y, q' (u x y) = w (q x) y)
    (ei : ∀ x y, i' (v x y) = z (i x) y) (ej : ∀ x y, j' (w x y) = z (j x) y)
    (x y) : s'.δ (z.H x y) = u.H (s.δ x) y := by
  obtain ⟨a,⟨b,c⟩,ha,hz,e,rfl,k⟩ := s.triangle.representatives x
  obtain ⟨y,hy,rfl⟩ := E.exists_cl y
  have pb : p a = B.d b := congrArg Prod.fst e
  have qc : q a = C.d c := congrArg Prod.snd e
  rw [δ, δ, ← k, Pair.H_cl, Pair.H_cl]
  exact s'.δ_eq _ _ (v b y) (w c y)
    (by simp [ep,pb,hy.eq]) (by simp [eq,qc,hy.eq]) (by simp [ei,ej,sub_eq_add_neg])

theorem δ_pair_right
    (u : E.Pair A A') (v : E.Pair B B') (w : E.Pair C C') (z : E.Pair D D')
    (ep : ∀ x y, p' (u x y) = v x (p y)) (eq : ∀ x y, q' (u x y) = w x (q y))
    (ei : ∀ x y, i' (v x y) = z x (i y)) (ej : ∀ x y, j' (w x y) = z x (j y))
    (x y) : s'.δ (z.H x y) = u.H (E.H.odd x) (s.δ y) := by
  obtain ⟨a,⟨b,c⟩,ha,hz,e,rfl,k⟩ := s.triangle.representatives y
  obtain ⟨x,hx,rfl⟩ := E.exists_cl x
  have pb : p a = B.d b := congrArg Prod.fst e
  have qc : q a = C.d c := congrArg Prod.snd e
  rw [δ, δ, ← k, odd_cl, Pair.H_cl, Pair.H_cl]
  exact s'.δ_eq _ _ (v x b) (w x c)
    (by simp [ep,pb,hx.eq]) (by simp [eq,qc,hx.eq]) (by simp [ei,ej,sub_eq_add_neg])

include s'

/-- A map between bicartesian squares gives a bicartesian square of fibers. -/
theorem fiber
    (u : A.Hom A') (v : B.Hom B') (w : C.Hom C') (z : D.Hom D')
    (ep : ∀ x, v (p x) = p' (u x)) (eq : ∀ x, w (q x) = q' (u x))
    (ei : ∀ x, z (i x) = i' (v x)) (ej : ∀ x, z (j x) = j' (w x)) :
    Bicart (u.fiberMap v p p' ep) (u.fiberMap w q q' eq)
      (v.fiberMap z i i' ei) (w.fiberMap z j j' ej) := by
  let ma := u.fiberMap w q q' eq
  let mb := v.fiberMap z i i' ei
  let ma' := q.fiberMap q' u w (fun x => (eq x).symm)
  let mb' := i.fiberMap i' v z (fun x => (ei x).symm)
  let a : ma.Fiber.Hom ma'.Fiber := switch q u w q' eq
  let b : mb.Fiber.Hom mb'.Fiber := switch i v z i' ei
  have ha : a.QI := a.qi_of_bijective (switch_bijective ..)
  have hb : b.QI := b.qi_of_bijective (switch_bijective ..)
  have e : ∀ x, mb ((u.fiberMap v p p' ep) x) = w.fiberMap z j j' ej (ma x) := by
    intro; ext <;> simp [ma,mb,s.comm,s'.comm]
  have e' : ∀ x, mb' ((q.fiberMap i p j s.comm) x) =
      q'.fiberMap i' p' j' s'.comm (ma' x) := by
    intro; ext <;> simp [mb',ma',ep,ej]
  have h : b.comp (ma.fiberMap mb _ _ e) = (ma'.fiberMap mb' _ _ e').comp a := by
    ext <;> simp [a,b,ma,mb,ma',mb']
  refine ⟨e,hb.comp_left_iff.mp ?_⟩
  rw [h]
  exact (ma'.fiberMap_qi mb' _ _ e' s.qi s'.qi).comp ha

omit s'

theorem les : LES (p.H.prod q.H) (i.H.coprod (-j.H)) s.δ := by
  refine (LES.equiv A.H.id (HProd B C) D.H.id ?_ ?_ ?_
    bijective_id (bijective_HProd ..) bijective_id).mp s.triangle.les
  · simp
  · intro x
    obtain ⟨x,rfl⟩ := (bijective_prodH B C).surjective x
    simp
  · exact fun _ => rfl

theorem exact_left (a) :
    p.H a = 0 ∧ q.H a = 0 ↔ ∃ d, s.δ d = a :=
  (Prod.ext_iff.symm.trans (s.les.left a))

theorem exact_middle (b c) :
    i.H b = j.H c ↔ ∃ a, p.H a = b ∧ q.H a = c := by
  rw [← sub_eq_zero,sub_eq_add_neg]
  exact (s.les.middle (b,c)).trans (exists_congr fun _ => Prod.ext_iff)

theorem exact_right (d) :
    s.δ d = 0 ↔ ∃ b c, i.H b - j.H c = d := by
  rw [s.les.right d]
  constructor
  · rintro ⟨⟨b,c⟩,rfl⟩
    exact ⟨b,c,sub_eq_add_neg ..⟩
  · rintro ⟨b,c,rfl⟩
    exact ⟨(b,c),(sub_eq_add_neg ..).symm⟩

theorem glue {b c} (h : i.H b = j.H c) : ∃ a, p.H a = b ∧ q.H a = c :=
  (s.exact_middle b c).mp h

theorem glue_deg {b c} (db : B.H.Deg k b) (dc : C.H.Deg k c)
    (h : i.H b = j.H c) :
    ∃ a, A.H.Deg k a ∧ p.H a = b ∧ q.H a = c := by
  obtain ⟨a,pa,qa⟩ := s.glue h
  refine ⟨_, deg_part _ k a, ?_, ?_⟩
  · rwa [← Hom.part_apply₀,pa]
  · rwa [← Hom.part_apply₀,qa]

section
variable (u : A.Hom A' k) (v : B.Hom B' k) (w : C.Hom C' k) (z : D.Hom D' k)
    (ep : ∀ x, p' (u x) = v (p x)) (eq : ∀ x, q' (u x) = w (q x))
    (ei : ∀ x, i' (v x) = z (i x)) (ej : ∀ x, j' (w x) = z (j x))
include s' ep eq ei ej

theorem qi_left (hv : v.QI) (hw : w.QI) (hz : z.QI) : u.QI :=
  s.triangle.qi_left s'.triangle u (v.prodMap w) z
    (fun x => Prod.ext (ep x) (eq x)) (by simp [ei,ej]) (hv.prodMap hw) hz

theorem qi_middle (hu : u.QI) (hz : z.QI) : v.QI ∧ w.QI :=
  (Hom.qi_prodMap ..).mp (s.triangle.qi_middle s'.triangle u (v.prodMap w) z
    (fun x => Prod.ext (ep x) (eq x)) (by simp [ei,ej]) hu hz)

theorem qi_right (hu : u.QI) (hv : v.QI) (hw : w.QI) : z.QI :=
  s.triangle.qi_right s'.triangle u (v.prodMap w) z
    (fun x => Prod.ext (ep x) (eq x)) (by simp [ei,ej]) hu (hv.prodMap hw)

end

omit s

theorem of_ses (h : SES (p.prod q) (i.coprod (-j))) : Bicart p q i j :=
  iff_triangle.mpr h.triangle

end Bicart

theorem ses_square_iff :
    SES (p.prod q) (i.coprod (-j)) ↔
      (∀ a, p a = 0 → q a = 0 → a = 0) ∧
      (∀ b c, i b = j c ↔ ∃ a, p a = b ∧ q a = c) ∧
      (∀ d, ∃ b c, i b - j c = d) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a pa qa
      apply h.injective
      simp [pa,qa]
    · intro b c
      rw [← sub_eq_zero,sub_eq_add_neg]
      exact (h.exact (b,c)).trans (exists_congr fun _ => Prod.ext_iff)
    · intro d
      obtain ⟨⟨b,c⟩,rfl⟩ := h.surjective d
      exact ⟨b,c,sub_eq_add_neg ..⟩
  · rintro ⟨inj,e,surj⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a h
      exact inj a (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨b,c⟩
      specialize e b c
      rw [← sub_eq_zero,sub_eq_add_neg] at e
      exact e.trans (exists_congr fun _ => by symm; exact Prod.ext_iff)
    · intro d
      obtain ⟨b,c,rfl⟩ := surj d
      exact ⟨(b,c),(sub_eq_add_neg ..).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG
