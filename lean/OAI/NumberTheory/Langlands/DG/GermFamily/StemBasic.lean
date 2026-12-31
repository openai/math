module

public import OAI.NumberTheory.Langlands.DG.GermFamily.Local

/-!
# Local germ projection

Same H⁰ argument as `HZero`, using the local representative
version (objects literally tuples, not normalized germ representatives).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.GermFamily

open CategoryTheory DGCat Filter


variable (s : GermFamily) {x y : s.P.Obj}

def send : Strict s.P s.localCat where
  obj X := X
  map := s.pr
  map_id _ := rfl
  map_comp _ _ := rfl

theorem send_surj_map (x y) : Function.Surjective (@s.send.map x y) :=
  s.surj

theorem send_deg {n} (f : s.P.hom x y) :
    Deg n (s.send.map f) ↔ ∀ᶠ i in s.l, Deg n ((s.p i).map f) :=
  s.deg_π

theorem send_eq (f g : s.P.hom x y) :
    s.send.map f = s.send.map g ↔ ∀ᶠ i in s.l, (s.p i).map f = (s.p i).map g :=
  s.eq

theorem send_zmap_surjective (x y) :
    Function.Surjective (@Strict.zmap _ _ s.send x y) := by
  classical
  rintro ⟨f,h,k⟩
  obtain ⟨t,rfl⟩ := s.send_surj_map x y f
  have h' := (s.send_deg (n := 0) t).mp h
  have k := k
  change (s.localCat.hom ..).d _ = 0 at k
  rw [Chain.d,← map_zero s.send.map.val,s.send_eq] at k
  let val (i) := (s.p i).map t
  let Z (i) := (s.C i).Z ((s.p i).obj x) ((s.p i).obj y)
  let a (i) : Z i := if e : val i ∈ Z i then ⟨_,e⟩ else 0
  refine ⟨piCycle a,Subtype.ext ((s.send_eq (piCycle a).1 t).mpr ?_)⟩
  refine (h'.and k).mono fun i ⟨hi,ki⟩ => ?_
  rw [map_zero,← Chain.d] at ki
  change (a i).1 = val i
  have w : val i ∈ Z i := ⟨hi,ki⟩
  rw [show a i = ⟨_,w⟩ from dite_eq_left w]

theorem send_h_surjective (x y) :
    Function.Surjective (@s.send.h.map x y) := by
  intro f
  obtain ⟨f,rfl⟩ := s.localCat.π_surjective f
  obtain ⟨f,rfl⟩ := s.send_zmap_surjective x y f
  exact ⟨s.P.π f,rfl⟩

theorem of_send_h {f g : x ⟶ y} (h : s.send.h.map f = s.send.h.map g) :
    ∀ᶠ i in s.l, (s.p i).h.map f = (s.p i).h.map g := by
  obtain ⟨f,rfl⟩ := s.P.π_surjective f
  obtain ⟨g,rfl⟩ := s.P.π_surjective g
  rw [Strict.h_map_π,Strict.h_map_π] at h
  obtain ⟨t,ht,e⟩ := s.localCat.π_eq_iff.mp h
  obtain ⟨t,rfl⟩ := s.send_surj_map x y t
  rw [send_deg] at ht
  change (s.localCat.hom ..).d _ = s.send.map f.1 - s.send.map g.1 at e
  rw [Chain.d,← map_sub,s.send_eq] at e
  refine (ht.and e).mono fun i ⟨a,b⟩ => ?_
  rw [← Chain.d,map_sub] at b
  rw [Strict.h_map_π,Strict.h_map_π]
  exact (s.C i).π_eq_iff.mpr ⟨_,a,b⟩


lemma send_map_eq_iff (f g : x ⟶ y) : s.send.h.map f = s.send.h.map g ↔
    ∀ᶠ i in s.l, piEval f i = piEval g i := by
  refine ⟨s.of_send_h, fun h => ?_⟩
  let lift (i) (f : x i ⟶ y i) := ((s.C i).π_surjective f).choose
  let σ (f : x ⟶ y) := piCycle (fun i => lift i (piEval f i))
  have eq (f : x ⟶ y) : s.P.π (σ f) = f :=
    piEval_ext fun i => ((s.C i).π_surjective (piEval f i)).choose_spec
  rw [← eq f, ← eq g, Strict.h_map_π, Strict.h_map_π]
  exact congrArg _ (Subtype.ext ((s.send_eq (σ f).1 (σ g).1).mpr (h.mono
    fun i hi => congrArg (fun t => (lift i t).1) hi)))

end OAI.NumberTheory.Langlands.DG.GermFamily
