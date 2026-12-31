module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Port
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wake

/-!
# Beaching a parcel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)


open Classical in
def trail {D : Type} [SmallCategory D] {X Y : D} (f : X ⟶ Y) : Brand D :=
  if _ : IsIso f then sig (asIso f) else 1

omit [Serre.Available] in
lemma trail_eq {D : Type} [SmallCategory D] {X Y : D} (f : X ⟶ Y) [IsIso f] :
    trail f = sig (asIso f) := by unfold trail; rw [dite_eq_left (inferInstance : IsIso f)]

omit [Serre.Available] in
lemma trail_fits {D : Type} [SmallCategory D] {X Y : D} (f : X ⟶ Y) (h : IsIso f) :
    Fits (trail f) X Y := by
  rw [trail_eq]
  exact fits _

abbrev surf (v : z.Y F L) (c : Cover g X X') :=
  trail (W.start v c)

/-- Standard compression. -/
abbrev pressIn (m : S.Move) (f : x.Ws.arr X Y) : x.Ws.arr X Y :=
  x.Ws.stored.move (U.std m) f


lemma press_store {m : S.Move} (hm : Snug L m) (f : x.Ws.arr X Y) :
    StoredHere L (pressIn m f) := by
  have le : S.act m ⊤ ≤ L.regionSeed := hm.symm.le
  have h := (Parcel.pack le f).supports_arr
  rw [Parcel.arr_pack] at h
  exact h

variable (m : S.Move) (i : DyeIndex) (v : z.Y F L)

abbrev Seas (f : (rainbow p).arr X Y)
    (h : η.ob (A.cell v X) ⟶ η.ob (A.cell v Y))
    (c : Cover g X X') (d : Cover g Y Y') : Prop :=
  Across (surf W v c) (surf W v d) h
    (B.parcel (W.echo v) (pressIn m (beach p i c d f)))

def lake (f : (rainbow p).arr X Y) : η.ob (A.cell v X) ⟶ η.ob (A.cell v Y) :=
  Classical.epsilon (fun h => ∀ ⦃X' Y'⦄ (c : Cover g X X') (d : Cover g Y Y'),
    Seas p W m i v f h c d)

variable {m} (hm : Snug L m)
variable [Db.Law] [S.Pulls] [U.CI] [V.CI] [WakeLaw]

lemma surf_fits (c : Cover g X X') :
    Fits (surf W v c) (η.ob (A.cell v X)) (B.cell (W.echo v) X') :=
  trail_fits _ (W.iso v c)

variable [Probe.PricingAPI] [PrismLaw] [InkLaw] [PIT.Rollout.Tools]


private lemma low (m : S.Move) (c : Cover g X X') (d : Cover g X Y') :
    Seas p W m i v (aid _) (𝟙 _) c d := by
  have := W.iso v c
  have := W.iso v d
  have a : StoredHere L (aid (x.Ws.F X)) := Stored.supports_aid ..
  unfold Seas surf pressIn
  rw [beach_aid_moved, trail_eq, trail_eq, across]
  have h := W.parcel v c d a
  rw [W.left.parcel_id, η.h.map_id] at h
  exact h

include hm

omit [WakeLaw] [U.CI] in
private lemma splice {f : (rainbow p).arr X Y} {k : (rainbow p).arr Y Z}
    {c : Cover g X X'} {d : Cover g Y Y'} {e : Cover g Z Z'} {a h}
    (r : Seas p W m i v f a c d) (s : Seas p W m i v k h d e) :
    Seas p W m i v (f ≫ₐ k) (a ≫ h) c e := by
  unfold Seas pressIn
  rw [beach_seq p i c d e, Stored.move_seq,
    W.right.parcel_seq _ (press_store hm _) (press_store hm _)]
  exact Across.comp r s


theorem beaches (f : (rainbow p).arr X Y)
    (c : Cover g X X') (d : Cover g Y Y') :
    Seas p W m i v f (lake p W m i v f) c d := by
  obtain ⟨a,h⟩ : ∃ a, Seas p W m i v f a c d :=
    (surf_fits W v c).source (surf_fits W v d) _
  have t : ∀ ⦃X'' Y''⦄ (c' : Cover g X X'') (d' : Cover g Y Y''), Seas p W m i v f a c' d' := by
    intro _ _ c' d'
    have k := splice p W i v hm
      (splice p W i v hm (low p W i v m c' c) h)
      (low p W i v m d d')
    rw [Mor.aid_seq, Mor.seq_aid, Category.id_comp, Category.comp_id] at k
    exact k
  exact Classical.epsilon_spec (p := fun a => ∀ ⦃X'' Y''⦄ (c' : Cover g X X'')
    (d' : Cover g Y Y''), Seas p W m i v f a c' d') ⟨a,t⟩ c d

lemma lake_sheen (s : DyeIndex) (f : (rainbow p).arr X Y) :
    lake p W m i v (sheen p s f) = lake p W m (i*s) v f := by
  obtain ⟨_,⟨c⟩⟩ := H.k.exists_cover X
  obtain ⟨_,⟨d⟩⟩ := H.k.exists_cover Y
  have t := beaches p W i v hm (sheen p s f) c d
  unfold Seas at t
  rw [beach_sheen] at t
  exact t.symm.unique (Across.symm (beaches p W (i*s) v hm f c d))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
