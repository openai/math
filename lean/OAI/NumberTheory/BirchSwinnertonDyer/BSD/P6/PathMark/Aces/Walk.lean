module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Parcel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Prism

/-!
# Split arrows and their diagrams

The functor `reel` reads one axis of a cube as a pair of composable arrows
between lower-dimensional cubes. It is fully faithful.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint CategoryTheory.Limits Preadditive

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Fully faithful additive functors reflect biproducts. -/
theorem bisect_reflect {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    {F : C ⥤ D} [F.Additive] (h : F.FullyFaithful) (b : Bisect (F.map i) (F.map p)) :
    Bisect i p := by
  obtain ⟨r,s,b⟩ := b
  refine ⟨h.preimage r, h.preimage s, ?_⟩
  constructor <;> apply h.map_injective <;>
    simp only [F.map_comp,F.map_add,h.map_preimage,F.map_id,F.map_zero,b.ir,b.sp,b.sr,b.ip,b.total]

section

variable {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}

/-- Change complement to a prescribed section. -/
theorem bisect_section (b : Bisect i p) (t : Z ⟶ Y) (ht : t ≫ p = 𝟙 _) :
    ∃ r, Pairing i p r t := by
  obtain ⟨r,s,h⟩ := b
  let q := 𝟙 Y - p ≫ t
  have iq : i ≫ q = i := by
    unfold q
    rw [comp_sub, ← Category.assoc, h.ip]
    simp
  have tq : t ≫ q = 0 := by
    unfold q
    rw [comp_sub, ← Category.assoc, ht]
    simp
  have qp : q ≫ p = 0 := by simp [q,ht]

  have e : (q ≫ r) ≫ i = q := by
    apply h.ext
    · simp [h.ir]
    · simp [h.ip, qp]
  exact ⟨q ≫ r, by rw [← Category.assoc,iq,h.ir], ht,h.ip,
    by rw [← Category.assoc,tq,zero_comp],
    by rw [e]; exact sub_add_cancel ..⟩

end

section

variable {J : Type*} [Category* J] {X Y Z : J ⥤ C}
variable {i : X ⟶ Y} {p : Y ⟶ Z}

theorem bisect_from_section (b : ∀ a, Bisect (i.app a) (p.app a)) (t : Z ⟶ Y)
    (ht : ∀ a, t.app a ≫ p.app a = 𝟙 _) :
    Bisect i p := by
  choose r h using fun a => bisect_section (b a) (t.app a) (ht a)
  refine ⟨⟨r,?_⟩, t, pair_apps h⟩
  intro a b f
  apply (h a).coext
  · rw [← Category.assoc, ← i.naturality, Category.assoc, (h b).ir,
      ← Category.assoc (i.app a), (h a).ir]
    simp
  · rw [← Category.assoc, ← t.naturality, Category.assoc, (h b).sr,
      ← Category.assoc (t.app a), (h a).sr]
    simp

end

namespace Peg

def three {α : Peg → Type*} (l : α L) (m : α M) (r : α R) : (a : Peg) → α a
  | L => l
  | M => m
  | R => r

def make {I : Type*} [Category* I] {F G : Peg ⥤ I}
    (l : F.obj L ⟶ G.obj L) (m : F.obj M ⟶ G.obj M) (r : F.obj R ⟶ G.obj R)
    (hl : F.map lm ≫ m = l ≫ G.map lm)
    (hr : F.map mr ≫ r = m ≫ G.map mr) :
    F ⟶ G := lift (three l m r) hl hr

def NicePair (X : Peg ⥤ C) : Prop := Bisect (X.map lm) (X.map mr)

theorem NicePair.zero {X : Peg ⥤ C} (h : NicePair X) : X.map lm ≫ X.map mr = 0 := by
  obtain ⟨_,_,h⟩ := h; exact h.ip

/-- Pointwise split implies diagrammatically split between nice pairs. -/
theorem bisect_of_pt {X Y Z : Peg ⥤ C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hy : NicePair Y) (hz : NicePair Z)
    (hb : ∀ a, Bisect (i.app a) (p.app a)) :
    Bisect i p := by
  obtain ⟨r,s,h⟩ := hz
  obtain ⟨_,l,hl⟩ := hb L
  obtain ⟨_,t,ht⟩ := hb M
  let u := r ≫ l ≫ Y.map lm + Z.map mr ≫ s ≫ t
  let v := s ≫ t ≫ Y.map mr
  have e : Z.map lm ≫ u = l ≫ Y.map lm := by
    unfold u
    rw [comp_add, ← Category.assoc, h.ir, ← Category.assoc (Z.map lm), h.ip]
    simp
  have d : Z.map mr ≫ v = u ≫ Y.map mr := by simp [u,v,hy.zero]
  apply bisect_from_section hb (make l u v e d)
  rintro (_|_|_)
  · exact hl.sp
  · have : l ≫ p.app L ≫ Z.map lm = Z.map lm := by rw [← Category.assoc,hl.sp,Category.id_comp]
    change u ≫ p.app M = _
    simp [u,this,ht.sp,h.total]
  · have : t ≫ p.app M ≫ Z.map mr = Z.map mr := by rw [← Category.assoc,ht.sp,Category.id_comp]
    change v ≫ p.app R = _
    simp [v,this,h.sp]

variable [Ship C]

def lseq (C : Type*) [Category* C] [Preadditive C] [Ship C] : C ⥤ Peg ⥤ C :=
  (walk (𝟙 (𝟭 C)) (0 : _ ⟶ (Functor.const _).obj (parcel C).nil)).flip

def rseq (C : Type*) [Category* C] [Preadditive C] [Ship C] : C ⥤ Peg ⥤ C :=
  (walk (0 : (Functor.const _).obj (parcel C).nil ⟶ 𝟭 C) (𝟙 _)).flip

theorem lseq_pair (X : C) : NicePair ((lseq C).obj X) :=
  (Pairing.trivial_right X (parcel C).zero).bisect

theorem rseq_pair (X : C) : NicePair ((rseq C).obj X) :=
  (Pairing.trivial_left X (parcel C).zero).bisect

variable {X : Peg ⥤ C}

def lmap (h : NicePair X) : (lseq C).obj (X.obj L) ⟶ X :=
  make (𝟙 (X.obj L)) (X.map lm) 0 rfl (comp_zero.trans h.zero.symm)

def rmap (h : NicePair X) : X ⟶ (rseq C).obj (X.obj R) :=
  make 0 (X.map mr) (𝟙 (X.obj R)) (h.zero.trans zero_comp.symm) rfl

theorem bisect_seq (h : NicePair X) : Bisect (lmap h) (rmap h) :=
  bisect_of_pt h (rseq_pair _) (by
    rintro (_|_|_)
    · exact (Pairing.trivial_right (X.obj L) (parcel C).zero).bisect
    · exact h
    · exact (Pairing.trivial_left (X.obj R) (parcel C).zero).bisect)

theorem lmap_nat {Y : Peg ⥤ C} (h : NicePair X) (g : NicePair Y) (f : X ⟶ Y) :
    (lseq C).map (f.app L) ≫ lmap g = lmap h ≫ f := by
  apply NatTrans.ext; funext a; cases a
  · change f.app L ≫ 𝟙 _ = 𝟙 _ ≫ f.app L
    simp
  · exact (f.naturality lm).symm
  · exact (parcel C).zero.eq_of_src _ _

theorem rmap_nat {Y : Peg ⥤ C} (h : NicePair X) (g : NicePair Y) (f : X ⟶ Y) :
    f ≫ rmap g = rmap h ≫ (rseq C).map (f.app R) := by
  apply NatTrans.ext; funext a; cases a
  · exact (parcel C).zero.eq_of_tgt _ _
  · exact (f.naturality mr).symm
  · change f.app R ≫ 𝟙 _ = 𝟙 _ ≫ f.app R
    simp

end Peg

variable {I : Type*} [Category* I]

def Squeezed (F G H : I ⥤ C) : Prop :=
  ∃ (i : F ⟶ G) (p : G ⟶ H), ∀ x, Bisect (i.app x) (p.app x)

def atPeg (F : I ⥤ Peg ⥤ C) (a) := F ⋙ (evaluation ..).obj a

theorem squeezed_seq [Ship C] (F : I ⥤ Peg ⥤ C) (h : ∀ x, Peg.NicePair (F.obj x)) :
    Squeezed (atPeg F L ⋙ Peg.lseq C) F (atPeg F R ⋙ Peg.rseq C) :=
  ⟨⟨fun x => Peg.lmap (h x), fun _ _ f => Peg.lmap_nat _ _ (F.map f)⟩,
    ⟨fun x => Peg.rmap (h x), fun _ _ f => Peg.rmap_nat _ _ (F.map f)⟩,
    fun x => Peg.bisect_seq (h x)⟩

open CategoryTheory.Functor

theorem squeezed_reflect {F G H : I ⥤ C} {T : C ⥤ D} [T.Additive] (h : T.FullyFaithful)
    (hb : Squeezed (F ⋙ T) (G ⋙ T) (H ⋙ T)) : Squeezed F G H := by
  let R := (whiskeringRight I _ _).obj T
  have r : R.FullyFaithful := h.whiskeringRight I
  obtain ⟨i,p,b⟩ := hb
  obtain ⟨i,rfl⟩ := r.map_surjective (X := F) (Y := G) i
  obtain ⟨p,rfl⟩ := r.map_surjective (X := G) (Y := H) p
  exact ⟨i,p,fun x => bisect_reflect h (b x)⟩

end BSD.P6.PathMark.Aces

namespace BSD.P6.PathMark.Aces

open Paint CategoryTheory.Functor

variable {C : Type 1} [Category.{0} C] {A : Aces C}
variable {I : Type*} [Category* I] {k : ℕ}

/-- Strand across the new axis. -/
def strand (A : Aces C) (i : Fin (k+1)) :
    Peg ⥤ A.Tube (k+1) ⥤ A.Tube k where
  obj := A.face i
  map f := {
    app := fun X => (unwind i X.val).map f
    naturality := fun _ _ g => NatTrans.ext (funext fun x =>
      ((exposeTube A _).map g |>.naturality ((rail i x).map f)).symm)
  }
  map_id _ := NatTrans.ext (funext fun X => (unwind i X.val).map_id _)
  map_comp f g := NatTrans.ext (funext fun X => (unwind i X.val).map_comp f g)

def reel (A : Aces C) (i : Fin (k+1)) := (strand A i).flip

theorem strand_trail (i : Fin (k+1)) (X : A.Tube (k+1)) (v : Tri k) :
    A.Trail ((A.reel i).obj X ⋙ A.tubeEval v) :=
  X.sharp (rail_line i v)

/-- Equality of a planned reel can be checked on its exposed tube. -/
def spread (F : I ⥤ Peg ⥤ A.Tube k) : Peg ⥤ Tri k ⥤ I ⥤ C :=
  (F.flip ⋙ (whiskeringRight ..).obj (A.exposeTube k)) ⋙ flipFunctor _ _ _

theorem spread_reel (i : Fin (k+1)) (F : I ⥤ A.Tube (k+1)) :
    spread (F ⋙ A.reel i) = unwind i (plan F) := rfl

theorem spread_inj : Function.Injective (spread (I := I) (A := A) (k := k)) := by
  intro F G h
  suffices F.flip = G.flip from congrArg (fun q => q.flip) this
  let t := (whiskeringRight I _ _).obj (A.exposeTube k)
  have ht : Emb t := {
    obj := fun _ _ h => tubeEmb.ext h
    arr := fun h => NatTrans.ext (funext fun x => NatTrans.congr_app h x)
  }
  exact ht.ext (congrArg (fun q => q ⋙ flipFunctor _ _ _) h)

/-- Rewind functorial plans. -/
theorem rewind (i : Fin (k+1)) (F : I ⥤ Peg ⥤ A.Tube k)
    (h : ∀ x y, A.Trail (F.obj x ⋙ A.tubeEval y)) :
    ∃ G, G ⋙ A.reel i = F := by
  refine ⟨mount A (wind i (spread F)).flip ?_, ?_⟩
  · intro x
    exact Braid.sharp_plan i (spread F) x (fun a => ((F.obj x).obj a).sharp) (h x)
  · apply spread_inj
    rw [spread_reel]; exact unwind_wind i (spread F)

def exposeFF (A : Aces C) (k) : (exposeTube A k).FullyFaithful where
  preimage x := x

def peelFF (A : Aces C) : A.peel.FullyFaithful :=
  (CategoryTheory.Equivalence.mk A.peel A.bare
    (eqToIso (peel_bare A).symm) (eqToIso (bare_peel A))).fullyFaithfulFunctor

def wideFF (i : Fin (k+1)) : ((whiskeringLeft _ _ C).obj (widen i)).FullyFaithful :=
  (CategoryTheory.Equivalence.mk
    ((whiskeringLeft _ _ C).obj (widen i))
    ((whiskeringLeft _ _ C).obj (narrow i))
    (eqToIso (congrArg ((whiskeringLeft _ _ C).obj) (narrow_widen i).symm))
    (eqToIso (congrArg ((whiskeringLeft _ _ C).obj) (widen_narrow i)))).fullyFaithfulFunctor

def reelFF (A : Aces C) (i : Fin (k+1)) : (A.reel i).FullyFaithful := by
  let T := (whiskeringRight Peg _ _).obj (A.exposeTube k)
  haveI : T.Faithful := ((A.exposeFF k).whiskeringRight Peg).faithful
  apply FullyFaithful.ofCompFaithful (G := T)
  exact ((A.exposeFF (k+1)).comp (wideFF i)).comp fullyFaithfulCurry

end BSD.P6.PathMark.Aces

end
end OAI.NumberTheory.BirchSwinnertonDyer
