module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open mappingFiber

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable (F : C ⥤ D) {Y E U Y' E' U' : Arrow (CochainComplex C ℤ)} {W W' : D}

/-- The fiber map. -/
abbrev mf (i : Y ⟶ E) : mappingFiber Y.hom ⟶ mappingFiber E.hom :=
  mappingFiber.map _ _ _ _ (Arrow.w i)

/-- H¹ of fiber (after applying F). -/
abbrev center (A : Arrow (CochainComplex C ℤ)) : D :=
  F.obj ((mappingFiber A.hom).homology 1)

/-- Action on H¹. -/
abbrev centerMap (i : Y ⟶ E) : center F Y ⟶ center F E :=
  F.map (homologyMap (mf i) 1)

@[reassoc] lemma mf_comp (i : Y ⟶ E) (p : E ⟶ U) :
    mf (i ≫ p) = mf i ≫ mf p :=
  (mappingFiber.functor C).map_comp ..

omit [Abelian D] in
@[reassoc] lemma centerMap_comp (i : Y ⟶ E) (p : E ⟶ U) :
    centerMap F (i ≫ p) = centerMap F i ≫ centerMap F p := by
  unfold centerMap
  rw [mf_comp, homologyMap_comp, F.map_comp]

structure ArrowSES (i : Y ⟶ E) (p : E ⟶ U) : Prop where
  left : IsSES i.left p.left
  right : IsSES i.right p.right

section
variable (A : Arrow (CochainComplex C ℤ))

/-- Relative cycle: (dx, f(x)−b). -/
def inscription (x : W ⟶ F.obj (A.left.X 0)) (b : W ⟶ F.obj (A.right.X 0)) :
    W ⟶ F.obj ((mappingFiber A.hom).X 1) :=
  (x ≫ F.map (inl A.hom 0) ≫ F.map ((mappingFiber A.hom).d 0 1)) -
    (b ≫ F.map (inr A.hom 1 0 rfl))

variable (x : W ⟶ F.obj (A.left.X 0)) (b : W ⟶ F.obj (A.right.X 0))

lemma comp_inscription (e : W' ⟶ W) :
    e ≫ inscription F A x b = inscription F A (e ≫ x) (e ≫ b) := by
  simp [inscription]

lemma inscription_mf (p : A ⟶ U) :
    inscription F A x b ≫ F.map ((mf p).f 1) =
      inscription F U (x ≫ F.map (p.left.f 0)) (b ≫ F.map (p.right.f 0)) := by
  simp only [inscription, sub_comp, assoc, ← F.map_comp]
  rw [← (mf p).comm, mf, inl_map_f_assoc, inr_map_f]

variable [F.Additive]

lemma inscription_eq :
    inscription F A x b =
      ((x ≫ F.map (A.left.d 0 1)) ≫ F.map (inl A.hom 1)) +
      (((x ≫ F.map (A.hom.f 0)) - b) ≫ F.map (inr A.hom 1 0 rfl)) := by
  rw [inscription, ← F.map_comp, inl_d _ 0 1 rfl, F.map_add, comp_add,
    F.map_comp, F.map_comp, sub_comp, assoc, assoc, add_sub_assoc]

lemma inscription_snd :
    inscription F A x b ≫ F.map (snd A.hom 1 0 rfl) =
      (x ≫ F.map (A.hom.f 0)) - b := by
  rw [inscription_eq, add_comp, assoc, ← F.map_comp, inl_snd, F.map_zero, comp_zero, zero_add,
    assoc, ← F.map_comp, inr_snd, F.map_id, comp_id]

lemma inscription_closed (hb : b ≫ F.map (A.right.d 0 1) = 0) :
    inscription F A x b ≫ F.map ((mappingFiber A.hom).d 1 2) = 0 := by
  rw [inscription, sub_comp, assoc, assoc, assoc, ← F.map_comp, d_comp_d, F.map_zero,
    comp_zero, comp_zero, ← F.map_comp, inr_d _ 1 2 _ rfl, F.map_neg, comp_neg, F.map_comp,
    ← assoc, hb, zero_comp, neg_zero, sub_self]

end

section
variable (i : Y ⟶ E) (p : E ⟶ U)

/-- The relative cycle represents a class for the sub-coefficient. -/
def Writes (x : W ⟶ F.obj (E.left.X 0)) (b : W ⟶ F.obj (E.right.X 0))
    (a : W ⟶ center F Y) : Prop :=
  ∃ z, IsRep (mappingFiber Y.hom) F 1 z a ∧
    z ≫ F.map ((mf i).f 1) = inscription F E x b

/-- Source unit cycle and target lift satisfy connecting conditions. -/
structure Printed (w : W ⟶ F.obj (U.left.X 0)) (b : W ⟶ F.obj (E.right.X 0)) : Prop where
  closed : w ≫ F.map (U.left.d 0 1) = 0
  target : b ≫ F.map (E.right.d 0 1) = 0
  lifted : w ≫ F.map (U.hom.f 0) = b ≫ F.map (p.right.f 0)

/-- Relative connecting class: represented after some epi precomposition.
For a SES and printed data it exists uniquely; the representation
then works after *any* precomposition for *any* lift. -/
def Ticket (w : W ⟶ F.obj (U.left.X 0)) (b : W ⟶ F.obj (E.right.X 0))
    (a : W ⟶ center F Y) : Prop :=
  ∃ (V : D) (e : V ⟶ W) (_ : Epi e) (x : V ⟶ F.obj (E.left.X 0)),
    x ≫ F.map (p.left.f 0) = e ≫ w ∧ Writes F i x (e ≫ b) (e ≫ a)

end

variable {F} {i : Y ⟶ E} {p : E ⟶ U} {i' : Y' ⟶ E'} {p' : E' ⟶ U'}
variable {w : W ⟶ F.obj (U.left.X 0)} {x y : W ⟶ F.obj (E.left.X 0)}
  {b : W ⟶ F.obj (E.right.X 0)} {a a' : W ⟶ center F Y}

lemma Writes.comp (h : Writes F i x b a) (e : W' ⟶ W) :
    Writes F i (e ≫ x) (e ≫ b) (e ≫ a) := by
  obtain ⟨z, hz, h⟩ := h
  exact ⟨_, hz.comp e, by rw [assoc, h, comp_inscription]⟩

lemma Printed.comp (h : Printed F p w b) (e : W' ⟶ W) :
    Printed F p (e ≫ w) (e ≫ b) :=
  ⟨by rw [assoc, h.closed, comp_zero], by rw [assoc, h.target, comp_zero],
    by rw [assoc, h.lifted, assoc]⟩

lemma Writes.map (h : Writes F i x b a)
    (f : Y ⟶ Y') (g : E ⟶ E') (hf : f ≫ i' = i ≫ g) :
    Writes F i' (x ≫ F.map (g.left.f 0)) (b ≫ F.map (g.right.f 0)) (a ≫ centerMap F f) := by
  obtain ⟨z, hz, h⟩ := h
  refine ⟨_, hz.map (mf f), ?_⟩
  rw [assoc, ← F.map_comp, ← comp_f, ← mf_comp, hf, mf_comp, comp_f, F.map_comp,
    ← assoc, h, inscription_mf]

lemma Ticket.map (h : Ticket F i p w b a)
    (f : Y ⟶ Y') (g : E ⟶ E') (k : U ⟶ U')
    (hf : f ≫ i' = i ≫ g) (hk : g ≫ p' = p ≫ k) :
    Ticket F i' p' (w ≫ F.map (k.left.f 0)) (b ≫ F.map (g.right.f 0)) (a ≫ centerMap F f) := by
  obtain ⟨V, e, he, x, hx, h⟩ := h
  refine ⟨V, e, he, x ≫ F.map (g.left.f 0), ?_, ?_⟩
  · rw [assoc, ← F.map_comp, ← comp_f, ← Arrow.comp_left, hk, Arrow.comp_left, comp_f,
      F.map_comp, ← assoc, hx, assoc]
  · rw [← assoc, ← assoc]
    exact h.map _ _ hf

lemma ArrowSES.middle (S : ArrowSES i p) : IsSES (mf i) (mf p) :=
  mappingFiber.isSES_map S.left S.right

variable [F.Additive] (S : ArrowSES i p)
include S

/-- The specified target lifts the projection of the input also in
a weak format with only the cycle formula given. -/
lemma Writes.lifted (h : Writes F i x b a) :
    (x ≫ F.map (p.left.f 0)) ≫ F.map (U.hom.f 0) = b ≫ F.map (p.right.f 0) := by
  obtain ⟨z, _, h⟩ := h
  rw [← sub_eq_zero, ← inscription_snd, ← inscription_mf, ← h, assoc z, ← F.map_comp,
    (S.middle.f 1).zero, F.map_zero, comp_zero, zero_comp]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma Writes.unique (h : Writes F i x b a) (h' : Writes F i y b a')
    (hh : x ≫ F.map (p.left.f 0) = y ≫ F.map (p.left.f 0)) : a = a' := by
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨z', hz', h'⟩ := h'
  let s := (S.left.f 0).map F
  let t := s.lift (x-y) (by rw [sub_comp, hh, sub_self])
  have ht : t ≫ F.map (i.left.f 0) = x-y := s.lift_f ..
  have := ((S.middle.f 1).map F).mono
  rw [← sub_eq_zero]
  apply (hz.sub hz').unique
  have zz : z-z' = inscription F Y t 0 := by
    rw [← cancel_mono (F.map ((mf i).f 1)), sub_comp, h, h', inscription_mf, ht,
      zero_comp, inscription, inscription, inscription, zero_comp, sub_zero, sub_comp,
      sub_sub_sub_cancel_right]
  rw [zz, inscription, zero_comp, sub_zero, ← assoc]
  exact IsRep.boundary ..

lemma writes_of_lift (hw : Printed F p w b)
    (hx : x ≫ F.map (p.left.f 0) = w) :
    ∃ a, Writes F i x b a := by
  have e : inscription F E x b ≫ F.map ((mf p).f 1) = 0 := by
    rw [inscription_mf, hx, inscription_eq, hw.closed, hw.lifted, sub_self,
      zero_comp, zero_comp, add_zero]
  let s := (S.middle.f 1).map F
  let z := s.lift _ e
  have hz : z ≫ F.map ((mf i).f 1) = inscription F E x b := s.lift_f ..
  have dz : z ≫ F.map ((mappingFiber Y.hom).d 1 2) = 0 := by
    have := ((S.middle.f 2).map F).mono
    rw [← cancel_mono (F.map ((mf i).f 2)), assoc, ← F.map_comp, ← (mf i).comm,
      F.map_comp, ← assoc, hz, inscription_closed F E x b hw.target, zero_comp]
  obtain ⟨a, ha⟩ := exists_isRep dz
  exact ⟨a, z, ha, hz⟩

lemma Ticket.eq_at (h : Ticket F i p w b a)
    (e : W' ⟶ W) {x : W' ⟶ F.obj (E.left.X 0)}
    (hx : x ≫ F.map (p.left.f 0) = e ≫ w)
    {r : W' ⟶ center F Y} (hr : Writes F i x (e ≫ b) r) :
    e ≫ a = r := by
  obtain ⟨V, f, hf, y, hy, h⟩ := h
  obtain ⟨Z, k, hk, l, hl⟩ := surjective_up_to_refinements_of_epi f e
  have ht := h.comp l
  rw [← assoc, ← hl, assoc] at ht
  rw [← cancel_epi k, ← assoc, hl, assoc]
  apply ht.unique S (hr.comp k)
  rw [assoc, hy, assoc, hx, ← assoc, ← hl, assoc]

lemma Ticket.writes (h : Ticket F i p w b a) (hw : Printed F p w b)
    (hx : x ≫ F.map (p.left.f 0) = w) :
    Writes F i x b a := by
  obtain ⟨a', ha'⟩ := writes_of_lift S hw hx
  have e : 𝟙 _ ≫ a = a' := h.eq_at S _ (hx.trans (id_comp _).symm) (by rwa [id_comp])
  rwa [(id_comp _).symm.trans e]

lemma Ticket.unique (h : Ticket F i p w b a) (h' : Ticket F i p w b a') : a = a' := by
  obtain ⟨V, e, he, x, hx, h'⟩ := h'
  exact (cancel_epi e).mp (h.eq_at S e hx h')

lemma existsUnique_ticket (hw : Printed F p w b) :
    ∃! a, Ticket F i p w b a := by
  have := ((S.left.f 0).map F).epi
  obtain ⟨V, e, he, x, hx⟩ := surjective_up_to_refinements_of_epi (F.map (p.left.f 0)) w
  obtain ⟨v, hv⟩ := writes_of_lift S (hw.comp e) hx.symm
  have h0 : Writes F i (0 : kernel e ⟶ _) 0 0 :=
    ⟨0, IsRep.zero, by simp [inscription]⟩
  have dz : kernel.ι e ≫ v = 0 := by
    have h := hv.comp (kernel.ι e)
    rw [kernel.condition_assoc, zero_comp] at h
    apply h.unique S h0
    rw [assoc, ← hx, kernel.condition_assoc, zero_comp, zero_comp]
  let s := IsSES.kernel e
  have h : Ticket F i p w b (s.desc _ dz) :=
    ⟨V, e, he, x, hx.symm, by rwa [s.g_desc]⟩
  exact ⟨_, h, fun _ h' => Ticket.unique S h' h⟩

/-- Uniqueness in a format without reference to the projected unit. Used
when comparing with an explicit relative class transported along the
compact comparison. -/
lemma Ticket.eq_of_writes (h : Ticket F i p w b a)
    [Mono (U.hom.f 0)] (h' : Writes F i x b a') : a = a' := by
  obtain ⟨V, e, he, y, hy, h⟩ := h
  have k := h'.comp e
  apply (cancel_epi e).mp
  apply h.unique S k
  rw [← cancel_mono (F.map (U.hom.f 0)), h.lifted S, k.lifted S]

omit S [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma Printed.map (h : Printed F p w b)
    (g : E ⟶ E') (k : U ⟶ U') (hk : g ≫ p' = p ≫ k) :
    Printed F p' (w ≫ F.map (k.left.f 0)) (b ≫ F.map (g.right.f 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [assoc, ← F.map_comp, k.left.comm, F.map_comp, ← assoc, h.closed, zero_comp]
  · rw [assoc, ← F.map_comp, g.right.comm, F.map_comp, ← assoc, h.target, zero_comp]
  · rw [assoc, ← F.map_comp, ← comp_f, Arrow.w, comp_f, F.map_comp, ← assoc, h.lifted,
      assoc, assoc, ← F.map_comp, ← F.map_comp, ← comp_f, ← comp_f, ← Arrow.comp_right,
      ← Arrow.comp_right, hk]

lemma printed_of_match [Mono (U.hom.f 1)]
    (hb : b ≫ F.map (E.right.d 0 1) = 0)
    (y' : W ⟶ F.obj (Y.right.X 0)) (hy' :
      y' ≫ F.map (i.right.f 0) = (x ≫ F.map (E.hom.f 0)) - b) :
    Printed F p (x ≫ F.map (p.left.f 0)) b := by
  have m : (x ≫ F.map (p.left.f 0)) ≫ F.map (U.hom.f 0) =
      b ≫ F.map (p.right.f 0) := by
    rw [assoc, ← F.map_comp, ← comp_f, Arrow.w, comp_f, F.map_comp, ← assoc, ← sub_eq_zero,
      ← sub_comp, ← hy', assoc, ← F.map_comp, (S.right.f 0).zero, F.map_zero, comp_zero]
  refine ⟨?_, hb, m⟩
  rw [← cancel_mono (F.map (U.hom.f 1)), zero_comp, assoc _ (F.map (U.left.d 0 1)),
    ← F.map_comp, ← U.hom.comm, F.map_comp, ← assoc _ (F.map (U.hom.f 0)), m, assoc,
    ← F.map_comp, p.right.comm, F.map_comp, ← assoc, hb, zero_comp]

omit S in
/-- Relative class for a prescribed target. -/
def Relative (F : C ⥤ D) (i : Y ⟶ E) (p : E ⟶ U) (b : W ⟶ F.obj (E.right.X 0))
    (a : W ⟶ center F Y) : Prop :=
  ∃ w, Printed F p w b ∧ Ticket F i p w b a

lemma exists_relative (hw : Printed F p w b) :
    ∃ a, Relative F i p b a := by
  obtain ⟨a, ha, _⟩ := existsUnique_ticket S hw
  exact ⟨a, w, hw, ha⟩

omit S [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma Relative.map (h : Relative F i p b a)
    (f : Y ⟶ Y') (g : E ⟶ E') (k : U ⟶ U')
    (hf : f ≫ i' = i ≫ g) (hk : g ≫ p' = p ≫ k) :
    Relative F i' p' (b ≫ F.map (g.right.f 0)) (a ≫ centerMap F f) := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨_, hw.map _ _ hk, h.map _ _ _ hf hk⟩

variable [Mono (U.hom.f 0)]

omit S in
lemma Printed.unique (h : Printed F p w b) {w'} (hw : Printed F p w' b) :
    w = w' := by rw [← cancel_mono (F.map (U.hom.f 0)), h.lifted, hw.lifted]

lemma Relative.unique (h : Relative F i p b a) (h' : Relative F i p b a') : a = a' := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  obtain rfl := hw.unique hw'
  exact h.unique S h'

lemma Relative.writes (h : Relative F i p b a) (hx : Printed F p (x ≫ F.map (p.left.f 0)) b) :
    Writes F i x b a := by
  obtain ⟨w, hw, h⟩ := h
  exact h.writes S hw (hx.unique hw)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
