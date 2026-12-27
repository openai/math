module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stage

/-!
# Signals on driven gear

On each cut term we work with actions specified in hard
precision (`Ray.On`). We only require equivariance in soft
precision (`Ray.Safe`). A driven frame with static legs
supplies compatible actions on the complex, given any actions
on the cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Preadditive
open BSD.SharedCat BSD.P3.Vol BSD.P3.Stars

namespace BSD.P6.Gear

open Motion

variable {C : Type*} [Category C] [Preadditive C]
  [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
  {W : C} {s t z : Region W} {R : Ray W}


abbrev Sockets (R : Ray W) {J : Type*} [Category* J] (X : J ⥤ PCat s.stage) :=
  ∀ i, R.On s (X.obj i)

abbrev Tones (R : Ray W) (K : CochainComplex (PCat s.stage) ℤ) :=
  ∀ n, R.On s (K.X n)

section

variable {J : Type} [Finite J] [Preorder J] {c : Cell J}
  {X : J ⥤ PCat s.stage} {K : CochainComplex (PCat s.stage) ℤ}
  {a : c.Frame X K}

/-- The term-actions are compatible with the face-actions on cuts. -/
structure Plugs (R : Ray W) (x : Driven a) (α : Sockets R X) (u : Tones R K) : Prop where
  π (n i) : R.Safe s (u n) (α i) (s.read (x.π n i))
  ι (n i) : R.Safe s (α i) (u n) (s.read (x.ι n i))


private lemma legLift {P Q : PCat s.stage} {f : P ⟶ Q} (hf : Forward f) (st : f.Static) :
    ∃ g : s.plain P ⟶ s.plain Q, (s.static false).map g = s.read hf :=
  ⟨s.hard.map ((s.stage.toD.map f).cut s.stage.depth s.stage.depth),
    (s.stage.Pos.cut_static (s.stage.Pos_stable (hf.map s.stage.toD)).ok
      (st.reindex _)).symm⟩

omit [Finite J] [Preorder J] in
private lemma exists_tone [Fintype J] {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] {B : Bimod C} {E : Bimod D}
    {F : C ⥤ D} (m : Bimod.Map B E F)
    {U : C} {V : J → C} (P : J → Prop)
    (π : ∀ j, F.obj U ⟶ F.obj (V j)) (ι : ∀ j, F.obj (V j) ⟶ F.obj U)
    (hp : ∀ j, ∃ f, F.map f = π j) (hi : ∀ j, ∃ g, F.map g = ι j)
    (diag : ∀ j, P j → ι j ≫ π j = 𝟙 _)
    (off : ∀ {i j}, i ≠ j → ι i ≫ π j = 0)
    (none : ∀ j, ¬ P j → π j = 0 ∧ ι j = 0)
    (α : ∀ j, B.Hom (V j) (V j)) :
    ∃ u : B.Hom U U, (∀ j, E.Equivar (π j) (m.edge u) (m.edge (α j))) ∧
      ∀ j, E.Equivar (ι j) (m.edge (α j)) (m.edge u) := by
  choose p ep using hp
  choose i ei using hi
  refine ⟨∑ j, B.transfer (α j) (p j) (i j),?_,?_⟩ <;> intro j
  · by_cases h : P j
    · rw [Bimod.Equivar,Bimod.Square,m.sum,E.sum_post,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [ep,ei,Bimod.transfer,diag j h]
      · intro k _ ne; simp [ep,ei,Bimod.transfer,off ne]
    · rw [(none j h).1]
      exact Bimod.Square.zero ..
  · by_cases h : P j
    · rw [Bimod.Equivar,Bimod.Square,m.sum,E.pre_sum,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · rw [m.transfer,Bimod.transfer,ep,ei,← E.comp_pre,diag j h,E.id_pre]
      · intro k _ ne
        rw [m.transfer,Bimod.transfer,ep,← E.comp_pre,off ne.symm,E.zero_pre]
    · rw [(none j h).2]
      exact Bimod.Square.zero ..

lemma FixedLegs.tones (fa : FixedLegs a) (x : Driven a) (α : Sockets R X) :
    ∃ u, Plugs R x α u := by
  let := Fintype.ofFinite J
  let f := x.cut s.stage.Dcut
  have h n := exists_tone (V := fun j => s.plain (X.obj j)) (U := s.plain (K.X n))
    (R.embed s false) (fun i => c.deg i = n) (f.π n) (f.ι n)
    (fun i => legLift (x.π ..) (fa.π ..)) (fun i => legLift (x.ι ..) (fa.ι ..))
    (fun _ => f.ι_π) (f.ι_π_ne n) (fun _ ne => ⟨f.π_zero ne,f.ι_zero ne⟩) α

  exact ⟨_,fun n => (h n).choose_spec.1,fun n => (h n).choose_spec.2⟩

namespace Plugs

variable {α : Sockets R X} {u : Tones R K} {x : Driven a}
  {n : ℤ} {P : PCat s.stage} {v : R.On s P}

lemma into (h : Plugs R x α u)
    {f : P ⟶ K.X n} (hf : Forward f)
    (g : ∀ i, R.Safe s v (α i) (s.read (hf.comp (x.π n i)))) :
    R.Safe s v (u n) (s.read hf) := by
  let := Fintype.ofFinite J
  let t := x.cut s.stage.Dcut
  refine (R.jet s false).square_of_post
    (c := fun i => (R.embed s false).edge (α i))
    (t.π n) (t.ι n) (t.total n) (h.π n) (fun i => ?_)
  have gi := g i
  rw [s.read_comp] at gi
  exact gi

lemma out (h : Plugs R x α u)
    {f : K.X n ⟶ P} (hf : Forward f)
    (g : ∀ i, R.Safe s (α i) v (s.read ((x.ι n i).comp hf))) :
    R.Safe s (u n) v (s.read hf) := by
  let := Fintype.ofFinite J
  let t := x.cut s.stage.Dcut
  refine (R.jet s false).square_of_pre
    (c := fun i => (R.embed s false).edge (α i))
    (t.ι n) (t.π n) (t.total n) (h.ι n) (fun i => ?_)
  have gi := g i
  rw [s.read_comp] at gi
  exact gi

end Plugs
end

variable {K L M : CochainComplex (PCat s.stage) ℤ}
  {V : t.Vacuum Place.cost} {p : Place → End W} {k : ℤ}

def extend (h : s.Adds V z p) (w : R.Wire V) (u : Tones R K) : Tones R (CImage h.extend K) :=
  fun n => R.extend h (u n) w

structure Glides (R : Ray W) (u : Tones R K) (v : Tones R L) (f : PMor k K L) : Prop where
  going : GoingMap f
  safe (n) : R.Safe s (u n) (v n) (s.read (going n))

namespace Glides
variable {u : Tones R K} {v : Tones R L} {w : Tones R M} {f : PMor k K L} {g : PMor k L M}

lemma comp (hf : Glides R u v f) (hg : Glides R v w g) : Glides R u w (f.comp g) where
  going := hf.going.comp hg.going
  safe n := by
    rw [s.read_congr _ ((hf.going n).comp (hg.going n)) (PMor.comp_f ..),s.read_comp (hf.going n) (hg.going n)]
    exact (hf.safe n).then (hg.safe n)

lemma map (h : s.Adds V z p) (w : R.Wire V)
    (hf : Glides R u v f) :
    Glides R (extend h w u) (extend h w v) (f.map h.extend) where
  going := hf.going.map h.extend
  safe n := R.safe_extend h (hf.safe n) w
end Glides


variable {S G : Type} [LinearOrder S] [Group G]
  {q q' : Aster S G → Prop} {X : Subtype q ⥤ PCat s.stage} {Y : Subtype q' ⥤ PCat z.stage}
  {A B : Sample q} {a : Gear X A K} {b : Gear X B L}

abbrev Sockets.sample (α : Sockets R X) (A : Sample q) : Sockets R (A.stars ⋙ X) :=
  fun i => α (A.stars.obj i)

abbrev Hums (R : Ray W) (x : Driven a) (α : Sockets R X) (u : Tones R K) :=
  Plugs R x (α.sample A) u

lemma glides_entries {x : Driven a} {y : Driven b} {α : Sockets R X} {u : Tones R K} {v : Tones R L}
    (hu : Hums R x α u) (hv : Hums R y α v)
    {f : PMor k K L} (hf : GoingMap f)
    (e : ∀ n i j,
      R.Safe s (α (A.stars.obj i)) (α (B.stars.obj j))
        (s.read ((x.ι n i).comp ((hf n).comp (y.π n j))))) :
    Glides R u v f where
  going := hf
  safe n := hv.into (hf n) (fun j => hu.out _ (fun i => e n i j))


section

variable {P Q : PCat s.stage}

/-- A forward iso, read. -/
def readIso (e : P ≅ Q) (eh : Forward e.hom) (ei : Forward e.inv) :
    s.soft P ≅ s.soft Q :=
  s.stage.Dcut.mapIso (show FCat.of P ≅ .of Q from
    ⟨⟨e.hom,eh⟩,⟨e.inv,ei⟩,FCat.Hom.ext e.hom_inv_id,FCat.Hom.ext e.inv_hom_id⟩)

lemma safe_inv (e : P ≅ Q) (eh : Forward e.hom) (ei : Forward e.inv)
    {α : R.On s P} {β : R.On s Q}
    (he : R.Safe s α β (s.read eh)) :
    R.Safe s β α (s.read ei) := by
  change R.Safe s α β (readIso e eh ei).hom at he
  change R.Safe s β α (readIso e eh ei).inv
  rw [← IsIso.Iso.inv_hom]
  exact Bimod.Square.inv he

end

namespace Move.Flows

variable {i : q ≤ q'} (h : s.Adds V z p) {m : Move i h.extend X Y}
  (g : m.Flows)

/-- Extension isomorphism respects the action of the external vacuum. -/
def Waves (g : m.Flows) (R : Ray W) (w : R.Wire V) (α : Sockets R X) (β : Sockets R Y) : Prop :=
  ∀ j, R.Safe z (R.extend h (α j) w) (β (⟨_,i _ j.property⟩)) (z.read (g.hom j))


variable {h g} {α : Sockets R X} {β : Sockets R Y} {w : R.Wire V}

omit [LinearOrder S] in
lemma Waves.inv (e : g.Waves h R w α β) (j) :
    R.Safe z (β ⟨_,i _ j.property⟩) (R.extend h (α j) w) (z.read (g.inv j)) :=
  safe_inv (m.iso.app j) (g.hom j) (g.inv j) (e j)

lemma Waves.push (e : g.Waves h R w α β) {x : Driven a} {u}
    (hu : Hums R x α u) :
    Hums R (g.push x) β (extend h w u) where
  π n j := by
    let j' := A.stars.obj j
    erw [z.read_comp ((x.π n j).map h.extend) (g.hom j')]
    exact Ray.Safe.then (R.safe_extend h (hu.π n j) w) (e j')
  ι n j := by
    let j' := A.stars.obj j
    erw [z.read_comp (g.inv j') ((x.ι n j).map h.extend)]
    exact Ray.Safe.then (e.inv j') (R.safe_extend h (hu.ι n j) w)

end Move.Flows
end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
