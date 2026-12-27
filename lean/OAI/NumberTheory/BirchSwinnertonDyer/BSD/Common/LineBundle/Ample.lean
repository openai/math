module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Presents
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics

/-!
# Very ampleness and Segre products

Basic operations with line bundles that give closed embeddings into projective space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open AlgebraicGeometry CategoryTheory

namespace LineBundle

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y : Sch R} {L M : LineBundle X} {f : R →+* S} {g : R →+* T}
variable {ι κ : Type*} {s : ι → L.Section}

theorem Generated.of_iso (h : Generated s) (e : Iso L M) :
    Generated (e.sections ∘ s) := by
  refine Generated.of_field _ fun x => ?_
  obtain ⟨i,hi⟩ := h.field x
  exact ⟨i, fun hz => hi ((e.app x).injective (hz.trans (map_zero _).symm))⟩

theorem Separates.of_iso (h : Separates s) (e : Iso L M) :
    Separates (e.sections ∘ s) where
  generated := Generated.of_iso h.generated e
  separate u v he := by
    obtain ⟨u,rfl⟩ := e.total.surjective u
    obtain ⟨v,rfl⟩ := e.total.surjective v
    exact h.separate u v fun i => by simpa using he i

theorem Generated.of_span (h : Generated s) (t : κ → L.Section)
    (ht : ∀ i, s i ∈ Submodule.span R (Set.range t)) : Generated t := by
  refine Generated.of_field t fun x => ?_
  obtain ⟨i,hi⟩ := h.field x
  by_contra! hz
  have le : Submodule.span R (Set.range t) ≤ LinearMap.ker (L.evalSection x) :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hz j)
  exact hi (le (ht i))

theorem Separates.of_span (h : Separates s) (t : κ → L.Section)
    (ht : ∀ i, s i ∈ Submodule.span R (Set.range t)) : Separates t where
  generated := Generated.of_span h.generated t ht
  separate u v e :=
    h.separate u v fun i => LinearMap.eqOn_span (f := u.coordLinear) (g := v.coordLinear)
      (by rintro _ ⟨j,rfl⟩; exact e j) (ht i)

theorem Separates.pull (h : Separates s) (a : Y ⟶ X) (ha : Mono a) :
    Separates (fun i => (s i).pull a) where
  generated := Generated.pull h.generated a
  separate u v e := (Sch.mono_iff_app a).mp ha _
    (h.separate (u.ofPull a) (v.ofPull a) e)

theorem Separates.bc (h : Separates s) (f : R →+* S) :
    Separates (fun i => (s i).bc f) where
  generated := Generated.bc h.generated f
  separate u v e := h.separate u v e

theorem Generated.of_bc (hf : f.FaithfullyFlat)
    (h : Generated (fun i => (s i).bc f)) : Generated s := by
  apply Generated.of_field s
  intro K _ k x
  obtain ⟨A,_,i,j,hi,e⟩ := ff_square hf k
  let u : L.Total k := ⟨x, Classical.ofNonempty⟩
  by_contra! hz
  have le : (⊤ : Ideal A) ≤ ⊥ := by
    rw [← h.coords (f := j) (L.mapTotal i e u), Ideal.span_le]
    rintro _ ⟨n,rfl⟩
    change (L.mapTotal i e u).coord (s n) = 0
    simp [show u.coord (s n) = 0 by simp [Total.coord, u, hz]]
  exact one_ne_zero (hi.injective (by rw [map_one, map_zero]; exact le (by trivial)))

theorem Separates.of_bc (hf : f.FaithfullyFlat)
    (h : Separates (fun i => (s i).bc f)) : Separates s where
  generated := Generated.of_bc hf h.generated
  separate {_} _ _ {k} u v e := by
    obtain ⟨A,_,i,j,hi,hi'⟩ := ff_square hf k
    apply X.map_injective_ff hi hi'
    apply h.point (f := j) (L.mapTotal i hi' u) (L.mapTotal i hi' v)
    intro n
    change (L.mapTotal i hi' u).coord (s n) = (L.mapTotal i hi' v).coord (s n)
    simp [e]

variable {t : κ → M.Section}

theorem Generated.mul (h : Generated s) (ht : Generated t) :
    Generated (fun ij : ι × κ => (s ij.1).mul (t ij.2)) := by
  apply Generated.of_field
  intro K _ k x
  obtain ⟨i,hi⟩ := h.field x
  obtain ⟨j,hj⟩ := ht.field x
  exact ⟨(i,j), mt (LineMod.tmul_eq_zero _ _).mp (not_or_intro hi hj)⟩

theorem Total.cross (u v : L.Total f) (e : u.point = v.point) (s t : L.Section) :
    u.coord s * v.coord t = u.coord t * v.coord s := by
  obtain ⟨x,a⟩ := u
  obtain ⟨y,b⟩ := v
  change x = y at e
  subst y
  obtain ⟨r,rfl⟩ : ∃ r : Sˣ, r • a = b := ⟨_, LineMod.Frame.ratio_smul ..⟩
  simp [Total.coord, LineMod.Frame.coord_smul]
  ring

theorem segre_split [IsLocalRing S] (u : (L*M).Total f)
    (s : L.Section) (t : M.Section) (h : IsUnit (u.coord (s.mul t))) :
    ∃ (a : L.Total f) (b : M.Total f), a.point = u.point ∧ b.point = u.point ∧
      (∀ z, u.coord (s.mul t) * a.coord z = u.coord (z.mul t)) ∧
      (∀ z, u.coord (s.mul t) * b.coord z = u.coord (s.mul z)) := by
  have hab : s.SpansAt u.point ∧ t.SpansAt u.point := by
    let a : (L.fiber u.point).Frame := Classical.ofNonempty
    let b : (M.fiber u.point).Frame := Classical.ofNonempty
    have k := (LineMod.Generates.iff_coord (a.mul b)).mp
      ((LineMod.Generates.iff_coord u.frame).mpr h)
    change IsUnit ((a.mul b).coord (LineMod.tmul (s.app _) (t.app _))) at k
    rw [LineMod.Frame.coord_mul] at k
    rw [Section.SpansAt, Section.SpansAt, LineMod.Generates.iff_coord a,
      LineMod.Generates.iff_coord b]
    exact ⟨isUnit_of_mul_isUnit_left k, isUnit_of_mul_isUnit_right k⟩
  let v : (L*M).Total f := ⟨_,hab.1.frame.mul hab.2.frame⟩
  have kv (x : L.Section) (y : M.Section) :
      v.coord (x.mul y) = hab.1.total.coord x * hab.2.total.coord y :=
    LineMod.Frame.coord_mul ..
  refine ⟨hab.1.total, hab.2.total, rfl, rfl, fun z => ?_, fun z => ?_⟩
  · simpa [kv] using u.cross v rfl (s.mul t) (z.mul t)
  · simpa [kv] using u.cross v rfl (s.mul t) (s.mul z)

/-- Some choice of frames makes all coordinates equal. -/
def Matches (s : ι → L.Section) (x y : X.pt f) : Prop :=
  ∃ u v : L.Total f, u.point = x ∧ v.point = y ∧ ∀ i, u.coord (s i) = v.coord (s i)

theorem Matches.of_pull (a : Y ⟶ X) {x y : Y.pt f}
    (h : Matches (fun i => (s i).pull a) x y) : Matches s (a.app f x) (a.app f y) := by
  obtain ⟨u,v,rfl,rfl,e⟩ := h
  exact ⟨u.ofPull a,v.ofPull a,rfl,rfl,e⟩

theorem Separates.eq_of_matches (h : Separates s) {x y : X.pt f}
    (hxy : Matches s x y) : x = y := by
  obtain ⟨u,v,rfl,rfl,e⟩ := hxy
  exact h.point u v e

theorem Generated.matches_of_mul [IsLocalRing S] (h : Generated s) (ht : Generated t)
    (u v : (L*M).Total f)
    (e : ∀ i j, u.coord ((s i).mul (t j)) = v.coord ((s i).mul (t j))) :
    Matches s u.point v.point ∧ Matches t u.point v.point := by
  obtain ⟨⟨i,j⟩,hij⟩ := Generated.exists_spansAt (h.mul ht) u.point
  have k : IsUnit (u.coord ((s i).mul (t j))) :=
    (LineMod.Generates.iff_coord u.frame).mp hij
  obtain ⟨a,b,ea,eb,ha,hb⟩ := segre_split u _ _ k
  obtain ⟨c,d,ec,ed,hc,hd⟩ := segre_split v (s i) (t j) (by rwa [← e])
  refine ⟨⟨a,c,ea,ec,fun _ => k.mul_left_cancel ?_⟩, ⟨b,d,eb,ed,fun _ => k.mul_left_cancel ?_⟩⟩
  · rw [ha,e,e,hc]
  · rw [hb,e,e,hd]

theorem Separates.mul (h : Separates s) (ht : Generated t) :
    Separates (fun ij : ι × κ => (s ij.1).mul (t ij.2)) where
  generated := Generated.mul h.generated ht
  separate u v e := h.eq_of_matches
    (Generated.matches_of_mul h.generated ht u v fun i j => e (i,j)).1

open Sch in
theorem Separates.prod {M : LineBundle Y} {t : κ → M.Section}
    (h : Separates s) (ht : Separates t) :
    Separates (fun ij : ι × κ => ((s ij.1).pull (prodFst X Y)).mul
      ((t ij.2).pull (prodSnd X Y))) where
  generated := Generated.mul (Generated.pull h.generated _) (Generated.pull ht.generated _)
  separate u v e := by
    obtain ⟨a,b⟩ := Generated.matches_of_mul (Generated.pull h.generated _)
      (Generated.pull ht.generated _) u v fun i j => e (i,j)
    exact Prod.ext (h.eq_of_matches (a.of_pull _)) (ht.eq_of_matches (b.of_pull _))

namespace IsVeryAmpleClosed

theorem of_iso (h : L.IsVeryAmpleClosed) (e : Iso L M) : M.IsVeryAmpleClosed := by
  have := h.isProper
  obtain ⟨_,_,hs⟩ := h.exists_separates
  exact (hs.of_iso e).isVeryAmpleClosed

theorem of_cl_eq (h : L.IsVeryAmpleClosed) (e : L.cl = M.cl) : M.IsVeryAmpleClosed :=
  h.of_iso (cl_eq.mp e).some

theorem bc (h : L.IsVeryAmpleClosed) (f : R →+* S) : (L.bc f).IsVeryAmpleClosed := by
  obtain ⟨_,_,_,a⟩ := h
  exact Generated.isVeryAmpleClosed (Generated.bc a.generated f)
    (Sch.prop_bc _ _ a.closed f)

theorem pull (h : L.IsVeryAmpleClosed) (a : Y ⟶ X) (ha : IsClosedImmersion a.scheme.left) :
    (L.pull a).IsVeryAmpleClosed := by
  obtain ⟨_,_,_,e⟩ := h
  apply Generated.isVeryAmpleClosed (Generated.pull e.generated a)
  rw [Generated.toPS_pull e.generated, Sch.scheme_comp, Over.comp_left]
  have := e.closed
  infer_instance

theorem pull_iso (h : L.IsVeryAmpleClosed) (a : Y ⟶ X) [IsIso a] :
    (L.pull a).IsVeryAmpleClosed := by
  have := (Sch.isIso_scheme_iff a).mpr inferInstance
  exact h.pull a (by infer_instance)

theorem mul_generated [Finite κ] (h : L.IsVeryAmpleClosed) (ht : Generated t) :
    (L*M).IsVeryAmpleClosed := by
  have := h.isProper
  obtain ⟨_,_,a⟩ := h.exists_separates
  exact (a.mul ht).isVeryAmpleClosed

theorem mul (h : L.IsVeryAmpleClosed) (h' : M.IsVeryAmpleClosed) :
    (L*M).IsVeryAmpleClosed := by
  obtain ⟨_,_,_,a⟩ := h'
  exact h.mul_generated a.generated

theorem pow (h : L.IsVeryAmpleClosed) (n : ℕ) (hn : 0 < n) :
    (L^n).IsVeryAmpleClosed := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n; exact h.of_iso (Iso.lid L).symm
    · exact (ih (by omega)).mul h

theorem prod {M : LineBundle Y} (h : L.IsVeryAmpleClosed) (h' : M.IsVeryAmpleClosed) :
    (L.pull (Sch.prodFst X Y) * M.pull (Sch.prodSnd X Y)).IsVeryAmpleClosed := by
  have : IsProper (X.prod Y).scheme.hom := by
    rw [← Over.w (Sch.prodFst X Y).scheme]
    have := h.isProper
    have := Sch.prodFst_prop (X := X) _ h'.isProper
    infer_instance
  obtain ⟨_,_,a⟩ := h.exists_separates
  obtain ⟨_,_,b⟩ := h'.exists_separates
  exact (a.prod b).isVeryAmpleClosed

theorem isAmpleClosed (h : L.IsVeryAmpleClosed) : L.IsAmpleClosed :=
  ⟨1, by decide, h.pow 1 (by decide)⟩

end IsVeryAmpleClosed

namespace IsAmpleClosed

theorem isProper (h : L.IsAmpleClosed) : IsProper X.scheme.hom := by
  obtain ⟨_,_,a⟩ := h
  exact a.isProper

theorem of_iso (h : L.IsAmpleClosed) (e : Iso L M) : M.IsAmpleClosed := by
  obtain ⟨n,hn,a⟩ := h
  exact ⟨n,hn,a.of_iso (e.pow n)⟩

theorem of_cl_eq (h : L.IsAmpleClosed) (e : L.cl = M.cl) : M.IsAmpleClosed :=
  h.of_iso (cl_eq.mp e).some

theorem bc (h : L.IsAmpleClosed) (f : R →+* S) : (L.bc f).IsAmpleClosed := by
  obtain ⟨n,hn,a⟩ := h
  exact ⟨n,hn,a.bc f⟩

theorem pull (h : L.IsAmpleClosed) (a : Y ⟶ X) (ha : IsClosedImmersion a.scheme.left) :
    (L.pull a).IsAmpleClosed := by
  obtain ⟨n,hn,e⟩ := h
  exact ⟨n,hn,e.pull a ha⟩

theorem pull_iso (h : L.IsAmpleClosed) (a : Y ⟶ X) [IsIso a] :
    (L.pull a).IsAmpleClosed := by
  obtain ⟨n,hn,e⟩ := h
  exact ⟨n,hn,e.pull_iso a⟩

theorem pow (h : L.IsAmpleClosed) (n : ℕ) (hn : 0 < n) : (L^n).IsAmpleClosed := by
  obtain ⟨m,hm,e⟩ := h
  exact ⟨m,hm,(e.pow n hn).of_cl_eq <| by simp [smul_comm n m]⟩

theorem of_pow (n : ℕ) (hn : 0 < n) (h : (L^n).IsAmpleClosed) : L.IsAmpleClosed := by
  obtain ⟨m,hm,e⟩ := h
  exact ⟨_, Nat.mul_pos hn hm, e.of_iso (Iso.powMul L n m)⟩

theorem common {M : LineBundle Y} (h : L.IsAmpleClosed) (h' : M.IsAmpleClosed) :
    ∃ n : ℕ, 0 < n ∧ (L^n).IsVeryAmpleClosed ∧ (M^n).IsVeryAmpleClosed := by
  obtain ⟨m,hm,a⟩ := h
  obtain ⟨n,hn,b⟩ := h'
  refine ⟨_, Nat.mul_pos hm hn, (a.pow n hn).of_iso (Iso.powMul ..), ?_⟩
  rw [Nat.mul_comm]
  exact (b.pow m hm).of_iso (Iso.powMul ..)

theorem mul (h : L.IsAmpleClosed) (h' : M.IsAmpleClosed) :
    (L*M).IsAmpleClosed := by
  obtain ⟨n,hn,a,b⟩ := h.common h'
  exact ⟨n,hn,(a.mul b).of_cl_eq <| by simp [smul_add]⟩

theorem prod {M : LineBundle Y} (h : L.IsAmpleClosed) (h' : M.IsAmpleClosed) :
    (L.pull (Sch.prodFst X Y) * M.pull (Sch.prodSnd X Y)).IsAmpleClosed := by
  obtain ⟨n,hn,a,b⟩ := h.common h'
  exact ⟨n,hn,(a.prod b).of_cl_eq <| by simp [smul_add]⟩

end IsAmpleClosed
end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
