module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resite

/-! Connecting map to the mapping fiber; compatibility with SES. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Coeff

namespace Path

variable {X Y : Spc} {A B C A' B' : Coeff X}

def twin (A B : Cx) : Cx where
  X i := .of (A.X i × B.X i)
  d i := .prodMap (A.d i) (B.d i)
  d_d i _ := Prod.ext (A.d_d i _) (B.d_d i _)

def twinMap {A B C D : Cx} (f : A.Hom B) (g : C.Hom D) :
    (twin A C).Hom (twin B D) where
  f i := .prodMap (f.f i) (g.f i)
  comm i _ := Prod.ext (f.comm i _) (g.comm i _)

def pair (A B : Coeff X) : Coeff X where
  val u := twin (A.val u) (B.val u)
  r u v := twinMap (A.r u v) (B.r u v)
  laws.r_id u i _ := Prod.ext (A.r_id u i _) (B.r_id u i _)
  laws.r_r u v w i _ := Prod.ext (A.r_r u v w i _) (B.r_r u v w i _)

def duo (f : A.Hom B) (g : A.Hom C) : A.Hom (pair B C) where
  app u := {
    f i := .prod ((f.app u).f i) ((g.app u).f i)
    comm i _ := Prod.ext ((f.app u).comm i _) ((g.app u).comm i _) }
  natural u v i _ := Prod.ext (f.natural u v i _) (g.natural u v i _)

def fst : (pair A B).Hom A where
  app _ := ⟨fun _ => .fst _ _, fun _ _ => rfl⟩
  natural _ _ _ _ := rfl

def snd : (pair A B).Hom B where
  app _ := ⟨fun _ => .snd _ _, fun _ _ => rfl⟩
  natural _ _ _ _ := rfl

lemma pairSES : SES (duo A.id 0) (snd (B := B)) := by
  intro U u i
  exact {
    inj := fun _ _ e => congrArg Prod.fst e
    exact := fun x => ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩
    surj := fun x => ⟨(0,x), rfl⟩ }

variable (g : A.Hom B) {S T : Site}

abbrev paths (_ : A.Hom B) := pair A B.id.fiber
def park : A.Hom (paths g) := duo A.id 0

def base : g.fiber.Hom (paths g) :=
  duo g.outFiber (g.mapFiber _ g B.id (by rfl))

def exit : (paths g).Hom B :=
  g.comp fst + -(B.id.outFiber.comp snd)

lemma ses : LocalSES S (base g) (exit g) := by
  apply localSES_of
  intro U u _ i
  constructor
  · intro x y e
    have a := congrArg Prod.fst e
    have b := congrArg (fun x => Prod.snd x.2) e
    refine Prod.ext a ?_
    cases i
    · rfl
    · exact b
  · intro x
    constructor
    · intro h
      change (g.app u).f i x.1 + -x.2.1 = 0 at h
      exact ⟨(x.1,x.2.2), Prod.ext rfl (Prod.ext (add_neg_eq_zero.mp h) (by cases i <;> rfl))⟩
    · rintro ⟨x,rfl⟩
      exact add_neg_cancel _
  · intro x
    refine ⟨(0, -x, 0), ?_⟩
    change (g.app u).f i 0 + - -x = _
    rw [map_zero, neg_neg, zero_add]

lemma park_local : (park g).Local S := by
  apply Hom.local_of
  intro U u _ i
  let h := pairSES (A := A) (B := B.id.fiber) u
  let s : (B.id.fiber.val u).Acyclic := (Cx.Hom.qi_fiber _).mp Cx.Hom.id_qi
  constructor
  · cases i with
    | zero => exact h.injective
    | succ i =>
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (h.exact_left i x).mp hx
      rw [(s i).allEq y 0, map_zero]
  · intro x
    exact (h.exact_middle i x).mp ((s i).allEq _ _)

/-- Connecting to mapping fiber (the sign compatible with connecting in SES). -/
def step (S : Site) (i) : B.HH S i →+ g.fiber.HH S (i+1) :=
  (ses g).R.δ i

lemma resite (j : S.Inclusion T) (i x) :
    g.fiber.resite j (i+1) (step g S i x) = step g T i (B.resite j i x) :=
  ((ses g).resite j (ses g) i x).symm

lemma pull (S : Site) (f : Y ⟶ X) (i x) :
    g.fiber.pullH S f (i+1) (step g S i x) = step (g.pull f) S i (B.pullH S f i x) :=
  ((ses g).R.naturality (ses (g.pull f)).R (g.fiber.pullR S f) ((paths g).pullR S f)
    (B.pullR S f) (fun i x => ((base g).pullR S f i x).symm)
    (fun i x => ((exit g).pullR S f i x).symm) x).symm

lemma map (S : Site) (g' : A'.Hom B') (a : A.Hom A') (b : B.Hom B')
    (e : g'.comp a = b.comp g) (i x) :
    (g.mapFiber g' a b e).HH S (i+1) (step g S i x) = step g' S i (b.HH S i x) := by
  let v : (paths g).Hom (paths g') :=
    duo (a.comp fst) ((B.id.mapFiber _ b b (by rfl)).comp snd)
  have ew {U} (u : U ⟶ X) j c :
      (g'.app u).f j ((a.app u).f j c) = (b.app u).f j ((g.app u).f j c) :=
    congrArg (fun k => (k.app u).f j c) e
  refine ((ses g).HH_naturality (ses g') _ v _ ?_ ?_ i x).symm
  · ext U u j c
    exact Prod.ext rfl (Prod.ext (ew ..) (by cases j <;> rfl))
  · ext U u j c
    change (g'.app u).f j ((a.app u).f j c.1) + -((b.app u).f j c.2.1) =
      (b.app u).f j ((g.app u).f j c.1 + -c.2.1)
    rw [map_add, map_neg, ew]

variable {g} (f : C.Hom A) (e : g.comp f = 0)

/-- From kernel. -/
def via (e : g.comp f = 0) : C.Hom g.fiber where
  app u := {
    f i := .prod ((f.app u).f i) 0
    comm i x := Prod.ext ((f.app u).comm ..) (by
      have h : (g.app u).f i ((f.app u).f i x) = 0 :=
        congrArg (fun k => (k.app u).f i x) e
      change (B.val u).shift.d i 0 + (g.app u).f i ((f.app u).f i x) = 0
      rw [map_zero, zero_add, h]) }
  natural u v i x := Prod.ext (f.natural ..) (map_zero ((B.r u v).shift.f i))

lemma via_base : (base g).comp (via f e) = (park g).comp f := by
  ext U u i x
  exact Prod.ext rfl (Prod.ext (congrArg (fun k => (k.app u).f i x) e)
    (map_zero (((B.id).app u).shift.f i)))

lemma exit_park : (exit g).comp (park g) = B.id.comp g := by
  ext U u i x
  change (g.app u).f i x + -0 = (g.app u).f i x
  rw [neg_zero, add_zero]

variable {f}

lemma via_step (s : LocalSES S f g) (i x) :
    (via f e).HH S (i+1) (s.R.δ i x) = step g S i x := by
  rw [← s.HH_naturality (ses g) _ _ _ (via_base f e) exit_park, id_HH]
  rfl

lemma via_stalk (p : S.Pt X)
    (s : Cx.SES (f.stalk S p.x) (g.stalk S p.x)) :
    ((via f e).stalk S p.x).QI := by
  have hb : B.id.Local S := Hom.local_of (fun _ _ _ => Cx.Hom.id_qi)
  refine s.qi_left (ses g p) ?_ ?_ (park_local g p) (hb p)
  · have h := congrArg (Hom.stalk S p.x) (via_base f e)
    simp only [Hom.stalk_comp] at h
    exact fun i x => congrArg (fun k => k.f i x) h
  · have h := congrArg (Hom.stalk S p.x) (exit_park (g := g))
    simp only [Hom.stalk_comp] at h
    exact fun i x => congrArg (fun k => k.f i x) h

lemma via_local (s : LocalSES S f g) : (via f e).Local S :=
  fun p => via_stalk e p (s p)

end Path
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
