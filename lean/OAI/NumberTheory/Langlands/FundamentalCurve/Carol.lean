module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hymn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Overlay.Leveling

/-! Stamp Carol. Building a Deco.Family by matching supports. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open _root_.CategoryTheory Sites Standard Shape Forms
variable {k : Type} [Field k]

namespace Forms.Deco.Family

theorem Exact.of_deck {G : Type} [Group G] {D : Display k} {s : Deck D G}
    {U : Deco.Family s.quot} (h : (U.restrict s.incl).Exact) : U.Exact := by
  have hs (g : G) (X) :
      U.dec (s.incl.obj ((s.move g).obj X)) = U.dec (s.incl.obj X) := by
    have a := U.hom (s.shift g X)
    have b := U.hom (inv (s.shift g X))
    have r := congrArg baseMap (IsIso.hom_inv_id (s.shift g X))
    erw [baseMap_comp, s.base_shift, baseMap_id, Category.id_comp] at r
    rw [s.base_shift] at a
    rw [r] at b
    exact a.antisymm b
  intro X Y f
  obtain ⟨w,e⟩ := s.factor (X := s.up X) (Y := s.up Y) (s.tag f) f rfl
  erw [e, baseMap_comp, s.base_shift, s.incl.base_map, Category.id_comp]
  exact (h w).trans (hs ..)

def sew {C : Type} [SmallCategory C] {P : Pseudo k C}
    (U : ∀ i, Deco.Family (P.obj i))
    (h : ∀ {i j} (f : i ⟶ j), (U j).Mapping (U i) (P.map f)) :
    Deco.Family P.total where
  dec a := (U a.data.idx).dec a.data.fiber
  hom f := ((U _).hom f.val).comp (h _ _)

end Forms.Deco.Family

namespace Sites.Pseudo

variable {C : Type} [SmallCategory C] (P : Pseudo k C) {i j l : C}

theorem patch_trans (f : i ⟶ j) (g : j ⟶ l) {h} (r : f ≫ g = h) (U : (P.obj l).Patch) :
    (U.restrict (P.map g)).restrict (P.map f) = U.restrict (P.map h) := by
  refine Display.Patch.ext fun x => ?_
  have e := U.map (P.mult f g r x)
  erw [P.mult_base, preimage_id] at e
  exact e

theorem patch_unit (U : (P.obj i).Patch) :
    U.restrict (P.map (𝟙 _)) = U := by
  refine Display.Patch.ext fun x => ?_
  have e := U.map (P.unit x)
  erw [P.unit_base, preimage_id] at e
  exact e.symm

end Sites.Pseudo

namespace Standard

theorem beacon_lost {P : Pseudo k Timed} (d : Deletion P) (S : Cof) (p) (h : p ∉ S.val) :
    (beacon P p).restrict (P.map (forgetPrimes S)) = ⊤ := by
  obtain ⟨V,-,min,point,period,onto⟩ := id d
  obtain ⟨W,r,c⟩ := point p
  have b : Beacon P p (V p) := ⟨(min _).mpr ⟨_,rfl⟩,W,r,c,period _ _ r c⟩
  rw [← (Beacon.eq_iff d ..).mp b]
  exact Display.Patch.ext fun x => (onto S).mem x p h

namespace Shape

abbrev Oct := Option Nat.Primes

abbrev Fret : Shape → Type
  | left => Oct
  | mid S | right S => S.val

def fret : (i : Shape) → i.Fret ↪ Oct
  | left => .refl _
  | mid _ | right _ => ⟨fun p => some p.val, fun _ _ e => Subtype.ext (Option.some.inj e)⟩

def scale : (i : Shape) → ℕ ≃ i.Fret
  | left =>
    letI := Encodable.ofCountable Oct
    letI := Denumerable.ofEncodableOfInfinite Oct
    (Denumerable.eqv Oct).symm
  | mid S | right S => S.enumerate

theorem range_fret {i j} (h : ok i j) (x : i.Fret) : ∃ y, j.fret y = i.fret x := by
  cases j
  · exact ⟨_,rfl⟩
  · cases i <;> first | cases h | exact ⟨⟨_,h x.property⟩,rfl⟩
  · cases i <;> first | cases h | exact ⟨⟨_,h x.property⟩,rfl⟩

def casing : Shape → Prop
  | right _ => True
  | _ => False

theorem casing_mono {i j} (h : ok i j) : i.casing → j.casing := by
  cases i <;> cases j <;> simp_all [ok,casing]

end Shape


namespace Canvas

variable (C : Canvas k)

abbrev rows (i : Shape) := C.sheet.obj ⟨⟨i⟩⟩

abbrev leftNote (S) : C.Arrow (mid S) left := arrow _ trivial 1 1
abbrev rightNote (S) : C.Arrow (mid S) (right S) := arrow _ (Set.Subset.refl _) 1 1
abbrev toFull (S) : C.Arrow (right S) (right Cof.all) := arrow _ (Set.subset_univ _) 1 1
abbrev midFull (S) : C.Arrow (mid S) (right Cof.all) := arrow _ (Set.subset_univ _) 1 1

def highNote : Oct → (C.rows (right Cof.all)).Patch
  | some p => beacon C.span p
  | none => ⊤

abbrev Prelude := Oct → (C.rows left).Patch

variable {C} {i j : Shape}

def part (m : C.Prelude) : (i : Shape) → Oct → (C.rows i).Patch
  | left => m
  | right S => fun v => (C.highNote v).restrict (C.sheet.map (C.toFull S))
  | mid S => fun v => (C.highNote v).restrict (C.sheet.map (C.midFull S))

def partMarks (m : C.Prelude) (i : Shape) : Markings (C.rows i) :=
  fun n => part m i (i.fret (i.scale n))

structure Matched (m : C.Prelude) : Prop where
  delete : Deletion C.span
  stable (f : C.Arrow left left) (v) : (m v).restrict (C.sheet.map f) = m v
  compare (S v) : (m v).restrict (C.sheet.map (C.leftNote S)) = part m (mid S) v

variable {m : C.Prelude}

private theorem high_stays (d : Deletion C.span) (t : Time) (v) :
    (C.highNote v).restrict (C.sheet.map (arrow _ (Set.Subset.refl _) t 1)) =
      C.highNote v := by
  cases v with
  | none => rfl
  | some p => exact (d.beacon p).1.2.1 t

private theorem to_high (d : Deletion C.span) (m : C.Prelude)
    (f : C.Arrow i (right Cof.all)) (v) :
    (C.highNote v).restrict (C.sheet.map f) = part m i v := by
  let a : C.Arrow i (right Cof.all) := arrow _ f.base.base.ok 1 1
  let t : C.Arrow (right Cof.all) (right Cof.all) :=
    arrow _ (Set.Subset.refl _) f.base.tag 1
  have e : a ≫ t = f :=
    Groups.Arr.ext (Groups.Arr.ext rfl (mul_one _)) rfl
  rw [← C.sheet.patch_trans _ _ e, high_stays d]
  cases i
  · exact False.elim f.base.base.ok
  · rfl
  · rfl

theorem Matched.cvc (h : Matched m) (f : C.Arrow i j) (v) :
    (part m j v).restrict (C.sheet.map f) = part m i v := by
  cases j with
  | right S =>
    exact (C.sheet.patch_trans f (C.toFull S) rfl _).trans (to_high h.delete m _ v)
  | mid S =>
    exact (C.sheet.patch_trans f (C.midFull S) rfl _).trans (to_high h.delete m _ v)
  | left =>
    cases i with
    | right _ => exact False.elim f.base.base.ok
    | left => exact h.stable f _
    | mid S =>
      let b : C.Arrow left left := arrow _ trivial f.base.tag f.tag
      have e : C.leftNote S ≫ b = f :=
        Groups.Arr.ext (Groups.Arr.ext rfl (mul_one _)) (mul_one _)
      change (m v).restrict _ = _
      rw [← C.sheet.patch_trans _ _ e, h.stable, h.compare]

theorem Matched.lost (h : Matched m) {v} (hv : v ∉ Set.range i.fret) :
    part m i v = ⊤ := by
  have hr (S) (hs : v ∉ Set.range (right S).fret) :
      part m (right S) v = ⊤ := by
    cases v with
    | none => rfl
    | some p => exact beacon_lost h.delete S p (fun k => hs ⟨⟨p,k⟩,rfl⟩)
  cases i with
  | left => exact (hv ⟨_,rfl⟩).elim
  | right S => exact hr S hv
  | mid S => rw [← h.cvc (C.rightNote S), hr S hv]; rfl

theorem Matched.selects (h : Matched m) (f : C.Arrow i j) :
    (partMarks m i).Selects (partMarks m j) (C.sheet.map f) := by
  constructor
  · intro n
    change Markings.Omission _ ((part m j (j.fret (j.scale n))).restrict _)
    rw [h.cvc]
    by_cases k : j.fret (j.scale n) ∈ Set.range i.fret
    · obtain ⟨x,e⟩ := k
      obtain ⟨u,rfl⟩ := i.scale.surjective x
      rw [← e]
      exact .one u
    · rw [h.lost k]; exact .top
  · choose e he using range_fret f.base.base.ok
    let g : i.Fret ↪ j.Fret := ⟨e,fun x y r => i.fret.injective (by rw [← he, ← he, r])⟩
    refine ⟨i.scale.toEmbedding.trans (g.trans j.scale.symm.toEmbedding), fun n => ?_⟩
    change (part m j (j.fret (j.scale (j.scale.symm (e _))))).restrict _ = _
    rw [h.cvc, Equiv.apply_symm_apply, he]
    rfl


variable [HaveComponent k]

abbrev refrain (m : C.Prelude) (i) := (partMarks m i).native i.casing

def Matched.songbook (h : Matched m) : Deco.Family C.span.total :=
  (Deco.Family.sew (P := C.sheet) (fun i => refrain m i.obj.obj)
    (fun f => (h.selects f).mapping (casing_mono f.base.base.ok))).restrict
      (Overlay.unroll C.deck)

theorem Matched.song (h : Matched m) (i) :
    C.asLeaf h.songbook i = refrain m i := rfl

theorem Matched.mid_song (h : Matched m) (S e) :
    C.asLeaf h.songbook (.mid S) = (C.midMarks S e).native False := by
  rw [h.song, refrain]
  refine Markings.native_eq (e.trans S.enumerate.symm) ?_ _
  intro n
  change part m (mid S) (some (S.enumerate (S.enumerate.symm (e n))).val) = _
  rw [Equiv.apply_symm_apply, ← h.cvc (C.rightNote S)]
  rfl

def Principals (m : C.Prelude) : Prop :=
  ∀ i, (partMarks m i).Principal

theorem Matched.song_exact (h : Matched m) (pr : Principals m) (i) :
    (h.songbook.restrict (C.span.incl i)).Exact := by
  refine Deco.Family.Exact.of_deck (s := (C.deck i).deck) (U := h.songbook.restrict (C.span.incl i)) ?_
  change (C.asLeaf h.songbook i.obj).Exact
  rw [h.song, refrain]
  exact (pr _).exact _

theorem Matched.song_rightful (h : Matched m) (pr : Principals m) :
    Rightful C.span h.songbook := by
  have e (S : Cof) (a : ℕ ≃ S.val) (n) :
      partMarks m (right S) ((a.trans S.enumerate.symm) n) = rightMarks C.span S a n := by
    change part m (right S) (some (S.enumerate (S.enumerate.symm (a n))).val) = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨fun S a => Markings.native_eq _ (e S a) True, fun S a n => ?_⟩
  erw [← e]
  exact pr _ _

end Canvas
end Standard
end OAI.NumberTheory.Langlands.FundamentalCurve
