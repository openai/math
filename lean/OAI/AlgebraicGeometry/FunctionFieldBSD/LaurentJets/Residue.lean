module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact

/-!
# Boundary with finite support

For an inclusion of module sheaves M→N with cokernel of finite closed support
(or more generally, closed discrete support), the boundary gives a natural
map from raw stalk assignments in N to H¹(M).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open _root_.AlgebraicGeometry CategoryTheory Function Filter Topology

variable {X Y : Scheme.{0}} {M N : X.Mod}

/-- Injective with cokernel supported on a closed discrete set. -/
structure Thin (g : M.Hom N) : Prop where
  inj (x) : Injective (g x)
  near (x : X) : ∀ᶠ y : X in 𝓝 x, y ≠ x → Surjective (g y)

namespace Thin

variable {g : M.Hom N} (h : Thin g)



include h

private lemma seq : ShortExact g g.range.mkQ := g.shortExact_coker h.inj

private lemma reg (s : g.range.quotient.Raw) (x : X) : g.range.quotient.RegAt x s := by
  obtain ⟨t,ht,e⟩ := exists_regAt g.range.quotient (s x)
  refine ht.congr ((h.near x).mono (fun y hy ↦ ?_))
  by_cases b : y = x
  · subst y; exact e
  obtain ⟨v,hv⟩ := h.seq.surj y (t y - s y)
  rw [← sub_eq_zero, ← hv]
  exact (h.seq.exact y v).mpr (hy b v)

private def toQuot : N.Raw →+ g.range.quotient.Sections where
  toFun s := Sheets.mkGlobal _ (g.range.mkQ.rawMap s) (Sheets.global_of_regAt (h.reg _))
  map_zero' := by ext x; exact map_zero (g.range.mkQ x)
  map_add' s t := by ext x; exact map_add (g.range.mkQ x) (s x) (t x)

/-- Boundary of a raw stalk assignment. -/
@[no_expose] def res : N.Raw →+ M.H 1 :=
  (h.seq.conn (show (0:ℤ)+1=1 from rfl)).comp
    (g.range.quotient.hZero.toAddMonoidHom.comp h.toQuot)

private lemma res_def (s) :
    h.res s = h.seq.conn (show (0:ℤ)+1=1 from rfl) (g.range.quotient.hZero (h.toQuot s)) := rfl

lemma res_surjective (hv : Subsingleton (N.H 1)) : Surjective h.res := by
  intro a
  obtain ⟨b,rfl⟩ := (h.seq.les.left (show (0:ℤ)+1=1 from rfl) a).mp (hv.elim _ _)
  obtain ⟨s,rfl⟩ := g.range.quotient.hZero.surjective b

  choose v hv using fun x ↦ h.seq.surj x (s x ())
  have e : h.toQuot v = s := by ext x; exact hv x
  exact ⟨v, by rw [res_def,e]⟩

lemma res_zero (s : N.Raw) :
    h.res s = 0 ↔ ∃ t : N.Raw, N.sheets.Global t ∧ s - t ∈ Set.range g.rawMap := by
  rw [res_def, h.seq.les.right]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨t,rfl⟩ := N.hZero.surjective a
    rw [Hom.H_hZero, AddEquiv.apply_eq_iff_eq] at ha
    have l (x) : s x - t x () ∈ Set.range (g x) := by
      rw [← h.seq.exact, map_sub, sub_eq_zero]
      exact congrArg (fun v ↦ v x ()) ha.symm
    choose v hv using l
    exact ⟨_, t.isGlobal, v, funext hv⟩
  · rintro ⟨t,ht,v,hv⟩
    refine ⟨N.hZero (Sheets.mkGlobal _ t ht), ?_⟩
    rw [Hom.H_hZero, AddEquiv.apply_eq_iff_eq]
    symm
    ext x
    change g.range.mkQ x (s x) = g.range.mkQ x (t x)
    rw [← sub_eq_zero, ← map_sub, h.seq.exact]
    exact ⟨v x, congrFun hv x⟩

lemma res_rawMap (u) : h.res (g.rawMap u) = 0 := by
  exact (h.res_zero _).mpr ⟨0,(0 : N.Sections).isGlobal,by rw [sub_zero]; exact ⟨u,rfl⟩⟩

lemma res_map {M' N' : Y.Mod} {g' : M'.Hom N'} (h' : Thin g')
    {f : Geom (TopSite Y) (TopSite X)} {φ : RingSh.Map f X.𝒪 Y.𝒪}
    (a : Map φ M M') (b : Map φ N N')
    (w : ∀ y v, g' y (a y v) = b y (g (f y) v)) (s) :
    a.H 1 (h.res s) = h'.res (b.rawMap s) := by
  let c : Map φ g.range.quotient g'.range.quotient :=
    { stalk := fun y ↦ Submodule.mapQ _ _ (b y) (by
        rintro _ ⟨v,rfl⟩
        exact ⟨_,w y v⟩)
      good := Sheets.map_of_regAt fun y _ _ ↦ h'.reg _ y }
  have e : c.sections (h.toQuot s) = h'.toQuot (b.rawMap s) := by ext; rfl
  rw [res_def, res_def, ← h.seq.conn_arrow h'.seq a b c ?_ ?_, Map.H_hZero, e]
  · ext y v; exact w y v
  · ext; rfl

lemma res_hom {M' N' : X.Mod} {g' : M'.Hom N'} (h' : Thin g')
    (a : M.Hom M') (b : N.Hom N')
    (w : ∀ x v, g' x (a x v) = b x (g x v)) (s) :
    a.H 1 (h.res s) = h'.res (b.rawMap s) := by
  rw [← Map.ofId_H]
  exact h.res_map h' (Map.ofId a) (Map.ofId b) w s

lemma res_smul {R : Type*} [CommRing R] (α : R →+* X.𝒪.Sections) (r : R) (s : N.Raw) :
    letI := M.scalar α
    h.res ((fun x ↦ α r x () : X.𝒪.Raw) • s) = r • h.res s := by
  let := M.scalar α
  rw [← smulEnd_H α]
  exact (h.res_hom h _ (N.smulEnd (α r)) (fun x v ↦ (g x).map_smul _ _) s).symm

end Thin

end OAI.NumberTheory.Transcendence.ModSh
