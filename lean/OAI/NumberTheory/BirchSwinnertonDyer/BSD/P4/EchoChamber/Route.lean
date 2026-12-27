module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.DetTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe u

namespace BSD.P4.EchoChamber

open Probe P3.Vol SharedCat

variable {P : Probe.{u}} [P.Saturated]

structure Route (U J : QForm P) where
  T : QForm P
  A : QForm P
  B : QForm P
  iA : T ⟶ A
  pA : A ⟶ U
  iB : T ⟶ B
  pB : B ⟶ J
  sesA : IsSES iA pA
  sesB : IsSES iB pB
  d : A ⟶ B
  e : B ⟶ A
  de : ExactPair d e
  ed : ExactPair e d

namespace Route

variable {U J : QForm P} (r : Route U J)

private lemma parity (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

def duo {M : ZMod 2 → Sort*} (x : M 0) (y : M 1) : ∀ i, M i :=
  Fin.cases x (Fin.lastCases y (fun i => Fin.elim0 i))

abbrev terms : ZMod 2 → QForm P := duo r.A r.B
abbrev step : ∀ i, r.terms i ⟶ r.terms (i+1) := duo r.d r.e

@[instance_reducible]
def cycle : CochainComplex (QForm P) (ZMod 2) :=
  .of r.terms r.step (by
    intro i
    rcases parity i with rfl|rfl
    · exact r.de.zero
    · exact r.ed.zero)

lemma odd : r.cycle.d 1 0 = r.e := CochainComplex.of_d r.terms r.step 1
lemma even : r.cycle.d 0 1 = r.d := CochainComplex.of_d r.terms r.step 0

lemma strict : (⊤ : ObjectProperty (QForm P)).StrictAcyclic r.cycle := by
  refine ⟨?_, fun _ => trivial, fun _ => trivial⟩
  intro i
  rcases parity i with rfl|rfl
  · rw [r.cycle.exactAt_iff' 1 _ 1 (by simp) (by simp)]
    have h : ExactPair (r.cycle.d 1 0) (r.cycle.d 0 1) := by rw [odd,even]; exact r.ed
    exact h.exact
  · rw [r.cycle.exactAt_iff' 0 _ 0 (by simp) (by simp; rfl)]
    have h : ExactPair (r.cycle.d 0 1) (r.cycle.d 1 0) := by rw [odd,even]; exact r.de
    exact h.exact

def shift (v : Place ℚ) : ℝ :=
  (QForm.haar P v).torsion r.cycle -
    (QForm.haar P v).ses r.iA r.pA +
    (QForm.haar P v).ses r.iB r.pB

open Lambda

lemma shift_key : Key.mark U - Key.mark J + Key.entry r.shift = 0 := by
  let ses {X Y Z : QForm P} (f : X ⟶ Y) (g : Y ⟶ Z) (v : Place ℚ) :=
    (QForm.haar P v).ses f g
  have hs : r.shift =
      ses (r.cycle.iCycles 0) (r.cycle.toCycles 0 1) -
      ses (r.cycle.iCycles 1) (r.cycle.toCycles 1 0) -
      ses r.iA r.pA + ses r.iB r.pB := rfl
  rw [hs, map_add, map_sub, map_sub]
  linear_combination (norm := abel!)
    Key.rel (r.strict.ses 0 1 rfl).shortExact.ses -
    Key.rel (r.strict.ses 1 0 rfl).shortExact.ses -
    Key.rel r.sesA + Key.rel r.sesB

lemma shift_hasSum : HasSum r.shift 0 := by
  have h := congrArg Lambda.reduce r.shift_key
  apply cl_zero_iff.mp
  simpa [reduce_mark, reduce_entry] using h

open QForm

variable (v : Place ℚ)

abbrev wheel : CochainComplex P.RAb (ZMod 2) :=
  ((realizeFunctor P v).mapHomologicalComplex _).obj r.cycle

lemma wheel_even : (r.wheel v).d 0 1 = realizeMap v r.d :=
  congrArg ((realizeFunctor P v).map) r.even
lemma wheel_odd : (r.wheel v).d 1 0 = realizeMap v r.e :=
  congrArg ((realizeFunctor P v).map) r.odd

lemma strict_wheel : LC.StrictAcyclic (r.wheel v) := r.strict.map (realize_exact P v)

lemma shift_eq :
    r.shift v =
      (haarDet P).torsion (r.wheel v) -
      (haarDet P).ses (realizeMap v r.iA) (realizeMap v r.pA) +
      (haarDet P).ses (realizeMap v r.iB) (realizeMap v r.pB) + origin v U - origin v J := by
  rw [shift, wheel, haar_eq, Det.shift_torsion, Det.shift_ses, Det.shift_ses,
    Det.pullback_ses, Det.pullback_ses, Det.torsion_map _ r.strict (realize_exact P v)]
  ring!

lemma ladder (K : CochainComplex P.RAb (ZMod 2))
    (a : r.A.realize v ≅ K.X 0) (b : r.B.realize v ≅ K.X 1)
    (hd : a.hom ≫ K.d 0 1 = realizeMap v r.d ≫ b.hom)
    (he : b.hom ≫ K.d 1 0 = realizeMap v r.e ≫ a.hom) :
    LC.StrictAcyclic K ∧ (haarDet P).torsion K - (haarDet P).torsion (r.wheel v) =
      (haarDet P).iso a.hom - (haarDet P).iso b.hom := by
  let e : r.wheel v ≅ K := HomologicalComplex.Hom.isoOfComponents (duo a b) (by
    rintro i _ rfl
    rcases parity i with rfl|rfl
    · erw [wheel_even]; exact hd
    · erw [wheel_odd]; exact he)
  exact ⟨(r.strict_wheel v).of_iso e, (haarDet P).torsion_iso e (r.strict_wheel v)⟩

variable {U' J' : QForm P}

lemma shift_iso (s : Route U' J')
    (u : U.realize v ≅ U'.realize v) (j : J.realize v ≅ J'.realize v)
    (t : r.T.realize v ≅ s.T.realize v)
    (a : r.A.realize v ≅ s.A.realize v) (b : r.B.realize v ≅ s.B.realize v)
    (ia : t.hom ≫ realizeMap v s.iA = realizeMap v r.iA ≫ a.hom)
    (pa : a.hom ≫ realizeMap v s.pA = realizeMap v r.pA ≫ u.hom)
    (ib : t.hom ≫ realizeMap v s.iB = realizeMap v r.iB ≫ b.hom)
    (pb : b.hom ≫ realizeMap v s.pB = realizeMap v r.pB ≫ j.hom)
    (hd : a.hom ≫ realizeMap v s.d = realizeMap v r.d ≫ b.hom)
    (he : b.hom ≫ realizeMap v s.e = realizeMap v r.e ≫ a.hom) :
    s.shift v = r.shift v +
      ((haarDet P).iso u.hom + origin v U' - origin v U) -
      ((haarDet P).iso j.hom + origin v J' - origin v J) := by
  have ha := (haarDet P).naturality (lc_ses P v r.sesA) (lc_ses P v s.sesA)
    t.hom a.hom u.hom ia pa
  have hb := (haarDet P).naturality (lc_ses P v r.sesB) (lc_ses P v s.sesB)
    t.hom b.hom j.hom ib pb
  have h := (r.ladder v (s.wheel v) a b
    (by rw [wheel_even]; exact hd) (by rw [wheel_odd]; exact he)).2
  rw [shift_eq, shift_eq]
  linear_combination (norm := ring!) h - ha + hb

lemma close (u : U.realize v ≅ J.realize v) (a : r.A.realize v ≅ r.B.realize v)
    (hi : realizeMap v r.iA ≫ a.hom = realizeMap v r.iB)
    (hp : a.hom ≫ realizeMap v r.pB = realizeMap v r.pA ≫ u.hom) :
    r.shift v + ((haarDet P).iso u.hom + origin v J - origin v U) =
      (haarDet P).torsion (r.wheel v) + (haarDet P).iso a.hom := by
  have h := (haarDet P).naturality (lc_ses P v r.sesA) (lc_ses P v r.sesB) (𝟙 _) a.hom u.hom
    (by rw [Category.id_comp, hi]) hp
  rw [(haarDet P).toPreDet.iso_id (r.T.lc_realize v)] at h
  rw [shift_eq]
  linear_combination h

end Route

section
variable {Q : Probe.{0}} [Q.Saturated] {W T A B U J : Lat Q}

lemma arc (s : SumFrame T U A) : IsSES s.inl.toQ s.snd.toQ := by
  let t := s.image (Lat.toQFunctor Q)
  let S := ShortComplex.mk t.inl t.snd t.inl_snd
  let h : S.Splitting := ⟨t.fst, t.inr, t.inl_fst, t.inr_snd, t.total⟩
  exact h.shortExact.ses

@[instance_reducible]
def Route.ofSplit (even : SumFrame T U A) (odd : SumFrame T J B)
    (d : A ⟶ B) (e : B ⟶ A) (de : ExactPair d.toQ e.toQ) (ed : ExactPair e.toQ d.toQ) :
    Route U.toQ J.toQ where
  T := T.toQ
  A := A.toQ
  B := B.toQ
  iA := even.inl.toQ
  pA := even.snd.toQ
  iB := odd.inl.toQ
  pB := odd.snd.toQ
  sesA := arc even
  sesB := arc odd
  d := d.toQ
  e := e.toQ
  de := de
  ed := ed

@[instance_reducible]
def Reel.route (g : Reel W U J) : Route U.toQ J.toQ :=
  Route.ofSplit g.even g.odd g.d g.e g.de g.ed

end

end BSD.P4.EchoChamber

end OAI.NumberTheory.BirchSwinnertonDyer
