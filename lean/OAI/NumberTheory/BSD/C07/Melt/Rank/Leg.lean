module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Make
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Flow
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Cup
public import OAI.NumberTheory.BSD.C06.LexCut.Width

/-!
# Trial reading criterion

A scene for measuring a recipe at a given vertical slot. Fix
one or two trial legs. Each leg has its own rig and dial, and
a vertical axis.

`measure_one`: to read an event (`observe`), give a focus on
a pencil with cut:
* a splitting iso of the pencil evaluation as the trial branch,
  and similarly at high width,
* the base split takes the cut to the amplified reference,
* for each valid slip, its marker action is carried by the
  splits to the corresponding trial operator.

`measure_pair`: similarly, with a paired evaluation splittable
in either order, and a one-sided constraint on the cut.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen
open Trial

structure Leg (κ : Type) where
  i : κ
  r : Rig
  d : Dial
  τ : Dyad

variable {κ : Type}

namespace Leg
variable (L : Leg κ)

abbrev start := L.r.start L.d
abbrev high := L.r.high L.d
abbrev half := L.r.half L.d
abbrev pour := L.r.pour L.d
abbrev read := L.r.read L.d

def SlipOK (E : Geo) (s : Slip) : Prop :=
  s.Valid E (L.r.inkY L.d) (L.r.inkZ L.d) L.r.inkP

end Leg

variable [RFClosed]

structure Scene (S : ArithSys) (E : Geo) (κ : Type) [Finite κ] where
  probes : Probes E S.A.N
  T : Thermos S E κ
  a : κ → ℚ
  B : Box
  w : ℝ

variable {S : ArithSys} {E : Geo} [Finite κ]

namespace Scene

variable (s : Scene S E κ) (L : Leg κ)

abbrev Y := s.T.Y s.a s.B s.w
abbrev hot := L.d.hot L.i s.a
abbrev Y' := s.T.Y (s.hot L) s.B s.w
abbrev board := Recipe.board s.T s.a s.B s.w L.d
abbrev R := make S E s.probes L.r L.d
abbrev leg := (s.R L).leg
abbrev base (k : Sig) := s.Y ⊗ᵦ s.leg L k
abbrev high (k : Sig) := s.Y' L ⊗ᵦ (s.R L).flask k
abbrev total := s.Y ⊗ᵦ (s.R L).fuel

abbrev yMap (y : MarkVal) : s.Y ⟶ᵦ s.Y' L :=
  (s.T.mark L.i (yLabel E L.r L.d y) s.a (s.hot L)).slot s.B s.w

abbrev op (k : Sig) (t : Slip) : s.base L k ⟶ᵦ s.high L k :=
  s.yMap L t.y ⊗ₕᵦ zMap S E L.r L.d t.z ⊗ₕᵦ pMap S E s.probes L.r k.1 t.p

abbrev flash (k : Sig) := (s.R L).flash s.T L.i s.a s.B s.w k
abbrev proj (k : Sig) := (s.R L).proj k

lemma flash_eq (k : Sig) (α β : Colr) :
    s.flash L k α β = ((L.r.paper L.d E k.2 α β).map (s.op L k)).sum := by
  unfold flash
  rw [Recipe.flash_expand]
  exact congrArg List.sum List.map_map

section At

variable (P : S.A.Point)

abbrev BoardCut := (P.obj (s.board L).obj).DCut

/-- Spark with the reference condition on the base board. -/
def observe (D : s.BoardCut L P) (k : Sig) : (P.obj (s.total L)).DCut :=
  (s.R L).sparkAt s.T L.i s.a s.B s.w P k ⊓
    (s.R L).sprayAt s.T s.a s.B s.w P D

abbrev reference (D : s.BoardCut L P) (k : Sig) : (P.obj (s.base L k)).Cut :=
  cup P ((s.R L).v k) (ofDual D)

lemma glass (D : s.BoardCut L P) (k : Sig) :
    Glass (fun α β => P.map (s.flash L k α β))
      (fun β => P.map (s.Y.id ⊗ₕᵦ s.proj L k β))
      (ofDual (s.observe L P D k)) (s.reference L P D k) := by
  have he :
      ofDual (s.observe L P D k) =
      frost (fun α β => P.map (s.flash L k α β))
        (fun β => P.map (s.Y.id ⊗ₕᵦ s.proj L k β)) ⊔
        cup P ((s.R L).aux) (ofDual D) := by
    rw [observe, ofDual_inf, Recipe.sparkAt, ofDual_iSup, frost, cup_dual]
    refine congrArg (· ⊔ _) (iInf_congr fun α => ?_)
    rw [Hom.ofDual_drange, Recipe.burst_expand, P.map_sum]
    simp only [P.map_comp]
    rfl
  rw [he]
  classical
  exact glass_cup P (ι := Colr) (BPorts.spices (s.R L).v k) _ (ofDual D)

end At

lemma ports (k : Sig) :
    ∃ q, Ports (fun β => (s.proj L k β).fiber) q := by
  classical
  exact ⟨_, ((BPorts.spices (ι := Colr) (s.R L).v k).tens _).point S.A.genPoint⟩

variable {s L}

omit [RFClosed] in
private lemma list_sq {ι : Type} {C : Stage} {A B X Y : C.Obj}
    {f : A ⟶ₒ X} {g : B ⟶ₒ Y}
    {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (l : List ι) {u : ι → M} {v : ι → N}
    (r : M →+ (A ⟶ₒ B)) (t : N →+ (X ⟶ₒ Y))
    (h : ∀ i ∈ l, Sq f g (r (u i)) (t (v i))) :
    Sq f g (r (l.map u).sum) (t (l.map v).sum) := by
  induction l with
  | nil => constructor; simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add, map_add]
    exact (h i (List.mem_cons_self ..)).hadd (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

variable {k : Sig} {J : Scope} {U H : Width}

private lemma flash_sq [MarkAPI] {C : Stage} {F : LexMod (widthChart E J) C}
    {A B : C.Obj} {f : F.eval U ⟶ₒ A} {g : F.eval H ⟶ₒ B}
    (r : (s.base L k ⟶ᵦ s.high L k) →+ (A ⟶ₒ B))
    (h : ∀ t, L.SlipOK E t → Sq f g (F.act U H t.entry) (r (s.op L k t)))
    (α β : Colr) :
    Sq f g ((L.pour k.2).test F U H α β) (r (s.flash L k α β)) := by
  have ink := L.r.paper_spec L.d E k.2 α β
  unfold Pour.test Leg.pour
  rw [← ink.2, flash_eq]
  exact list_sq _ (F.actAddHom U H) r (fun t ht => h t (ink.1 t ht))

section One
variable {P : S.A.Point} {F : LexMod (widthChart E J) P.D}

variable (s L k) in
def Focus (D : s.BoardCut L P) (X : F.Cut) : Prop :=
  ∃ f : F.eval L.start ≅ₒ P.obj (s.base L k),
  ∃ g : F.eval L.high ≅ₒ P.obj (s.high L k),
    f.hom.map (X.eval L.start) = s.reference L P D k ∧
    ∀ t, L.SlipOK E t →
      Sq f.hom g.hom (F.act L.start L.high t.entry) (P.map (s.op L k t))

lemma measure_one [MarkAPI] (flow : FreeFlow E J P.D) (hJ : J = L.r.scope)
    {D : s.BoardCut L P} {X : F.Cut} (h : s.Focus L k D X)
    (hg : F.Good L.half) (hx : X.Good L.half) :
    F.Good (L.read k.2) ∧ X.Good (L.read k.2) ∧
    len (s.observe L P D k) = len (toDual (X.eval (L.read k.2))) := by
  subst J
  obtain ⟨f,g,hcut,hop⟩ := h
  rw [DCut.len_def]
  refine reading flow (L.r.loaded ..) hg hx ?_
  exact ⟨_, (s.glass L P D k).branch f g hcut
    (fun α β => (flash_sq (P.mapAdd ..) hop α β).w)⟩

end One

section Pair

variable {F : LexMod (widthChart E J) S.A.G}

variable (s L) in
abbrev GenericCut := s.BoardCut L S.A.genPoint

/-- Joint event. -/
def double {L' : Leg κ} (D : s.GenericCut L) (k : Sig) (D' : s.GenericCut L') (k' : Sig) :
    (s.total L ⊗ᵦ (s.R L').fuel).DCut :=
  s.observe L S.A.genPoint D k ⊗ᵈ ⊤ ⊓
    (rightComm ..).hom.dmap (s.observe L' S.A.genPoint D' k' ⊗ᵈ ⊤)

variable {L' : Leg κ} {k' : Sig}

lemma ofDual_double (D : s.GenericCut L) (D' : s.GenericCut L') :
    ofDual (double D k D' k') =
      joint (ofDual (s.observe L S.A.genPoint D k))
        (ofDual (s.observe L' S.A.genPoint D' k')) := by
  rw [double, ofDual_inf, Hom.ofDual_dmap, joint, ← Iso.symm_hom_comap_eq, rightComm_symm]
  rw [DCut.ofDual_tens, ofDual_top, Cut.cross_bot, DCut.ofDual_tens, ofDual_top, Cut.cross_bot]

variable (s L k) in
/-- One side: the supplied low split carries the reference
constraint into the one from the pencil cut; in addition, there
is a high split such that slip actions on the leg correspond to
the respective marker actions. Both clauses amplified by the
spectator. -/
def Side (D : s.GenericCut L) (X : F.Cut) {Z : S.A.G.Obj}
    (f : F.eval U ≅ₒ (s.base L k).fiber ⊗ₒ Z) (H : Width) : Prop :=
  s.reference L S.A.genPoint D k ⊗ₛ ⊤ ≤ f.hom.map (X.eval U) ∧
  ∃ g : F.eval H ≅ₒ (s.high L k).fiber ⊗ₒ Z, ∀ t, L.SlipOK E t →
    Sq f.hom g.hom (F.act U H t.entry) ((s.op L k t).fiber ⊗ₕ Z.id)

variable {D : s.GenericCut L} {D' : s.GenericCut L'} {X : F.Cut}

variable (s L k L' k') in
def PairFocus (D : s.GenericCut L) (D' : s.GenericCut L') (X : F.Cut) : Prop :=
  ∃ f : F.eval (L.start + L'.start) ≅ₒ
        (s.base L k).fiber ⊗ₒ (s.leg L' k').fiber,
  ∃ f' : F.eval (L.start + L'.start) ≅ₒ
        (s.base L' k').fiber ⊗ₒ (s.leg L k).fiber,
    f.trans (rightComm ..) = f' ∧
    s.Side L k D X f (L.high + L'.start) ∧
    s.Side L' k' D' X f' (L.start + L'.high)

variable [MarkAPI]

private lemma Side.flash {Z : S.A.G.Obj} {f : F.eval U ≅ₒ (s.base L k).fiber ⊗ₒ Z}
    (h : s.Side L k D X f H) :
    ∃ g : F.eval H ≅ₒ (s.high L k).fiber ⊗ₒ Z, ∀ α β,
      g.hom ∘ₒ (L.pour k.2).test F U H α β =
      (s.flash L k α β).fiber ⊗ₕ Z.id ∘ₒ f.hom := by
  obtain ⟨g,hg⟩ := h.2
  exact ⟨g, fun α β =>
    (flash_sq ((Z.tensRight.mapAdd ..).comp (S.A.genPoint.mapAdd ..)) hg α β).w⟩

lemma measure_pair (flow : FreeFlow E J S.A.G)
    (hJ : J = L.r.scope ∪ L'.r.scope)
    (h : s.PairFocus L k L' k' D D' X)
    (hg : F.Good (L.half + L'.half)) (hx : X.Good (L.half + L'.half)) :
    F.Good (L.read k.2 + L'.read k'.2) ∧ X.Good (L.read k.2 + L'.read k'.2) ∧
    len (toDual (X.eval (L.read k.2 + L'.read k'.2))) ≤ len (double D k D' k') := by
  subst J
  obtain ⟨f, f', e, side, side'⟩ := h
  obtain ⟨g, act⟩ := side.flash
  obtain ⟨g', act'⟩ := side'.flash
  obtain ⟨_, ports⟩ := s.ports L k
  obtain ⟨_, ports'⟩ := s.ports L' k'
  have ready := L.r.loaded L.d E k.2
  have ready' := L'.r.loaded L'.d E k'.2
  rw [DCut.len_def (double ..), ofDual_double]
  refine reading_pair flow (ready.union ready'.base) (ready'.union' ready.base) ?_ hg hx ?_
  · unfold Leg.read
    rw [ready'.front.dst_eq, add_assoc]
  exact duo_pair ports ports'
    (s.glass L S.A.genPoint D k).frontier
    (s.glass L' S.A.genPoint D' k').frontier
    f f' e g g' side.1 side'.1 act act'

end Pair

end Scene

end OAI.NumberTheory.BSD.C07.Rank
