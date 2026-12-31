module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step.Transition
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.TransitionCech
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Bix.Persists
import Mathlib.Data.Set.Card

/-!
# Local killing criterion

Consider any system of spaces with coefficients. We allow specified transitions,
closed under composition. A transition simultaneously changes the space (via
pullback) and the coefficient.

Assume that, after transitions, all cohomology classes become locally zero in a
suitable sense (on good finite covers). We assume this also for classes on any
"test", a class of spaces over each stage closed under composition and transition
pullback. One may think of étale sites and finitely presented étale charts.

Then `Flow.kill`, with a cover descent hypothesis, says all classes become zero
after transition. No filteredness hypothesis needed. Proof: If a class survives
all transitions, use a cover as above, then Čech filtration. Some positive
column must have a persistent contribution. But each component can be killed by
induction on degree; there are only finitely many!
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open NumberTheory.Langlands.AG CategoryTheory Space

variable {ι : Type*} {X : ι → Spc}

@[expose] public section

/-- Specify permitted transitions in a system of coefficients. -/
structure Flow (A : ∀ i, Coeff (X i)) where
  ok : ∀ {i j}, (A i).Step (A j) → Prop
  next {i j k} {t : (A i).Step (A j)} {s : (A j).Step (A k)} :
    ok t → ok s → ok (t.next s)

namespace Flow

variable {A : ∀ i, Coeff (X i)}
variable (F : Flow A)

def Dies {i} {U} (u : U ⟶ X i) {n} (x : ((A i).val u).H n) : Prop :=
    ∃ (j : ι) (t : (A i).Step (A j)), F.ok t ∧
      ∃ (V : Spc) (g : V ⟶ U) (v : V ⟶ X j) (sq : IsPullback g v u t.f),
        (t.cross g sq.w).H n x = 0

def Kill (P : MorProp ℤ) (n : ℕ) : Prop :=
  ∀ (i) {U} (u : U ⟶ X i), P u → ∀ x : ((A i).val u).H n, F.Dies u x

structure Good (S : Site) (P : MorProp ℤ) {U : Spc} (Q : Family U) : Prop where
  cover : Q.Cover S
  fin : Finite Q.I
  test (i : Q.I) : P (Q.u i)

def LocalKill (S : Site) (P : MorProp ℤ) (n : ℕ) : Prop :=
  ∀ (i) {U} (u : U ⟶ X i), P u → ∀ x : ((A i).val u).H n,
    ∃ (j : ι) (t : (A i).Step (A j)), F.ok t ∧
      ∃ (V : Spc) (g : V ⟶ U) (v : V ⟶ X j) (sq : IsPullback g v u t.f)
        (Q : Family V), Good S P Q ∧
        ∀ a, ((A j).r v (Q.u a)).H n ((t.cross g sq.w).H n x) = 0

variable (A)
def HasDesc (S : Site) (P : MorProp ℤ) : Prop :=
  ∀ (i) {U} (u : U ⟶ X i), P u → ∀ Q : Family U, Good S P Q → ((A i).pull u).Desc Q

variable {A} {S : Site} {P : MorProp ℤ}

lemma Good.pull [BaseStable P] {U V} {Q : Family U} (h : Good S P Q) (g : V ⟶ U) :
    Good S P (Q.pull g) :=
  ⟨h.cover.pull g, h.fin, fun i => BaseStable.pb_fst P (h.test i) g⟩

lemma Good.meet [BaseStable P] [CompStable P] {U} {Q : Family U}
    (h : Good S P Q) {n} (w : Q.Word n) : P (Q.base w) := by
  induction n with
  | zero =>
    exact BaseStable.base (P := P) (CompStable.id U)
      (IsPullback.of_horiz_isIso
        (show CommSq (Q.base w) (Q.base w) (𝟙 U) (𝟙 U) from ⟨rfl⟩))
  | succ n ih =>
    exact CompStable.comp (BaseStable.base (P := P) (h.test _) (Q.step w)) (ih _)

variable {F}

lemma Dies.back {i j} {U V} {u : U ⟶ X i} {v : V ⟶ X j} {n}
    {x : ((A i).val u).H n} {t : (A i).Step (A j)} {g : V ⟶ U}
    (h : F.ok t) (sq : IsPullback g v u t.f)
    (h' : F.Dies v ((t.cross g sq.w).H n x)) :
    F.Dies u x := by
  obtain ⟨k, s, hs, W, g', w, sq', hx⟩ := h'
  refine ⟨k, _, F.next h hs, W, g' ≫ g, w, sq'.paste_horiz sq, ?_⟩
  rw [← t.cross_cross s _ sq.w _ sq'.w, Cx.Hom.comp_H]
  exact hx

lemma Dies.universal {i} {U} {u : U ⟶ X i} {n} {x : ((A i).val u).H n}
    (h : F.Dies u x) :
    ∃ (j : ι) (t : (A i).Step (A j)), F.ok t ∧
      ∀ (W) (g : W ⟶ U) (w : W ⟶ X j) (e : g ≫ u = w ≫ t.f),
        (t.cross g e).H n x = 0 := by
  obtain ⟨j, t, ht, V, f, v, sq, hx⟩ := h
  refine ⟨j, t, ht, fun W g w e => ?_⟩
  rw [← t.cross_congr (sq.lift_fst g w e) (by rw [sq.lift_fst, e]),
    ← t.res_cross _ sq.w _ (sq.lift_snd g w e),
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, hx, map_zero]

lemma Kill.global [CompStable P] {n} (h : F.Kill P n)
    (i) (x : (A i).Ob.H n) :
    ∃ (j : ι) (t : (A i).Step (A j)), F.ok t ∧ t.run.H n x = 0 := by
  obtain ⟨j, t, ht, hx⟩ := (h i _ (CompStable.id _) x).universal
  exact ⟨j, t, ht, hx _ t.f (𝟙 _) rfl⟩

end Flow
end

namespace Flow

variable {A : ∀ i, Coeff (X i)} {S : Site} {P : MorProp ℤ}

structure Table (F : Flow A) (S : Site) (P : MorProp ℤ) where
  i : ι
  U : Spc
  u : U ⟶ X i
  test : P u
  Q : Family U
  good : Good S P Q

namespace Table

variable {F : Flow A} (D D' : Table F S P)

abbrev coeff := (A D.i).pull D.u
abbrev bix := (D.coeff.cech D.Q).bix

structure Edge where
  t : (A D.i).Step (A D'.i)
  ok : F.ok t
  g : D'.U ⟶ D.U
  sq : IsPullback g D'.u D.u t.f
  map : D'.Q.Hom D.Q g

abbrev part {p q} (x : (D.bix.col p).H q) :=
  D.coeff.wordPart D.Q p q x

def support {p q} (x : (D.bix.col p).H q) : Set (D.Q.Word (p+1)) :=
  {w | D.part x w ≠ 0}

lemma nonempty {p q} {x : (D.bix.col p).H q} (hx : x ≠ 0) :
    (D.support x).Nonempty := by
  by_contra h
  apply hx
  apply (D.coeff.wordPart_bijective D.Q p q).1
  rw [map_zero]
  exact funext fun w => by_contra fun e => h ⟨w, e⟩

variable {D D'}

namespace Edge

variable (e : Edge D D')

abbrev step : D.coeff.Step D'.coeff :=
  e.t.over e.g e.sq.w

abbrev trans : D.bix.Hom D'.bix :=
  (e.step.cech e.map).bix

lemma aug (n x) :
    e.trans.total.H n ((D.coeff.aug D.Q).H n x) =
      (D'.coeff.aug D'.Q).H n ((e.t.cross e.g e.sq.w).H n x) := by
  rw [← e.t.over_run _ e.sq.w]
  exact e.step.cech_aug e.map n x

lemma part_trans {p q} (x : (D.bix.col p).H q) (w : D'.Q.Word (p+1)) :
    D'.part ((e.trans.col p).H q x) w =
      (e.t.cross (e.map.meet w)
        (u := D.Q.base (fun a => e.map.index (w a)) ≫ D.u)
        (v := D'.Q.base w ≫ D'.u)
        (by rw [← Category.assoc, e.map.meet_base, Category.assoc, e.sq.w]; rfl)
      ).H q (D.part x (fun a => e.map.index (w a))) := by
  rw [← e.t.over_cross _ e.sq.w _ (e.map.meet_base w)]
  exact e.step.wordPart_cech _ _ _ _ _

end Edge

variable [BaseStable P] [CompStable P]

lemma shrink {p q} (kill : F.Kill P q)
    (D : Table F S P) (x : (D.bix.col p).H q) (hx : x ≠ 0) :
    ∃ (D' : Table F S P) (e : Edge D D'),
      (D'.support ((e.trans.col p).H q x)).ncard < (D.support x).ncard := by
  obtain ⟨w, hw⟩ := D.nonempty hx
  obtain ⟨j, t, ht, h⟩ := (kill _ _
    (CompStable.comp (D.good.meet w) D.test) (D.part x w)).universal
  have sq := pb.isPullback D.u t.f
  let g := pb.fst D.u t.f
  let D' : Table F S P :=
    ⟨j, _, _, BaseStable.base D.test sq, _, D.good.pull g⟩
  let e : Edge D D' := ⟨t, ht, g, sq, D.Q.pullHom g⟩
  refine ⟨D', e, ?_⟩
  have := D.good.fin
  refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (D.support x).toFinite
  · intro z hz h0
    apply hz
    have hz' : D.part x (fun a => e.map.index (z a)) = 0 := h0
    rw [e.part_trans, hz', map_zero]
  · intro he
    apply he hw
    erw [e.part_trans]
    exact h _ _ _ _

lemma transient {p q} (kill : F.Kill P q)
    (C : (D : Table F S P) → (D.bix.col p).H q → Prop)
    (ne : ∀ D, ¬ C D 0)
    (st : ∀ {D D'} (e : Edge D D') x, C D x → C D' ((e.trans.col p).H q x))
    (D x) : ¬ C D x := by
  generalize hc : (D.support x).ncard = c
  induction c using Nat.strong_induction_on generalizing D with
  | h c ih =>
    intro hx
    obtain ⟨D', e, h⟩ := D.shrink kill x (fun eq => ne D (eq ▸ hx))
    exact ih _ (hc ▸ h) D' _ rfl (st e x hx)

/--
If a class locally dies for this table's cover, but survives all transitions,
then persistence of its Čech image gives a nonzero first-column component:
impossible.
-/
lemma dies {n} (desc : HasDesc A S P) (kill : ∀ q < n, F.Kill P q)
    (D : Table F S P) (x : D.coeff.Ob.H n)
    (hx : ∀ a, (D.coeff.ρ (D.Q.u a)).H n x = 0)
    (hne : x ≠ 0) :
    F.Dies D.u x := by
  let B (D : Table F S P) y :=
    ∃ x, x ≠ 0 ∧ ¬ F.Dies D.u x ∧ (D.coeff.aug D.Q).H n x = y
  have ne (D) : ¬ B D 0 := by
    rintro ⟨z, hz, _, h⟩
    exact hz ((desc _ _ D.test _ D.good n).1 (by rw [map_zero]; exact h))
  by_contra hn
  refine Bix.persists_proj (fun D : Table F S P => D.bix) Edge.trans n
    (fun p q _ _ => transient (kill q (by omega)))
    B ne ?_ D _ ⟨x, hne, hn, rfl⟩ (proj_aug_zero hx)
  rintro T T' e _ ⟨z, _, hz, rfl⟩
  exact ⟨_, fun h => hz ⟨_, _, e.ok, _, _, _, e.sq, h⟩,
    fun h => hz (Dies.back e.ok e.sq h), (e.aug n z).symm⟩

end Table

/-- If transition arrows eventually kill all classes locally (on all tests),
they eventually kill all classes globally. -/
public theorem kill [BaseStable P] [CompStable P]
    (F : Flow A) (desc : HasDesc A S P) (n : ℕ)
    (h : ∀ m ≤ n, F.LocalKill S P m) :
    F.Kill P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i U u hu x
    obtain ⟨j, t, ht, V, g, v, sq, Q, good, hx⟩ := h n le_rfl i u hu x
    by_cases e : (t.cross g sq.w).H n x = 0
    · exact ⟨_, _, ht, _, _, _, sq, e⟩
    exact Dies.back ht sq (Table.dies desc (fun q l => ih q l fun m r => h m (r.trans l.le))
      ⟨j, V, v, BaseStable.base hu sq, Q, good⟩ _ hx e)

end Flow
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
