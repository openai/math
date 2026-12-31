module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Colimit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Frame.Poles
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Compact

/-! # Homotopy invariance -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Deck RatFunc

variable {L : Type} [Field L] {R : Subring L}

namespace Frame

def tests (s : Frame L × L) : Set (RatFunc L) := {C s.2,s.1.x,s.1.x⁻¹}

lemma tests_gen [IsAlgClosed L] (D : Subring (RatFunc L)) (v : ValuationSubring (RatFunc L))
    (h : ∀ i : Frame L × L, tests i ∩ v ⊆ D) : v.toSubring ≤ D :=
  generate
    (fun a e => h (⟨0,1,one_ne_zero⟩,a) ⟨Or.inl rfl,v_le.mpr e⟩)
    (fun f e => h (f,0) ⟨Or.inr (Or.inl rfl),v_le.mpr e⟩)
    (fun f e => h (f,0) ⟨Or.inr (Or.inr rfl),v_le.mpr e⟩)

/-- A two-tier cover. -/
structure Tower (R : Subring L) (s : Finset (Frame L × L)) where
  A : Deck L
  cover : A.Covers R
  constant : ∀ i (u : s), u.val.2 ∈ A i ∨ u.val.2⁻¹ ∈ A i
  c : A.I → Bool → L
  mem : ∀ i b, c i b ∈ R
  cross : ∀ i, Cross ((A i).map C)
    (poles (fun u : s => u.val.1) (c i false))
    (poles (fun u : s => u.val.1) (c i true))

abbrev set (s : Finset (Frame L × L)) := poles (fun u : s => u.val.1)

lemma map_C {A B : Subring L} (h : A ≤ B) : A.map C ≤ B.map C := by
  rintro _ ⟨a,m,rfl⟩
  exact ⟨a,h m,rfl⟩

lemma tower (P : Pool R) (s) : Nonempty (Tower R s) := by
  let Good (A : Subring L) :=
    (∀ u : s, u.val.2 ∈ A ∨ u.val.2⁻¹ ∈ A) ∧
      ∃ c ∈ R, ∃ d ∈ R, Cross (A.map C) (set s c) (set s d)
  obtain ⟨A,h,g⟩ := selection Good (R := R) (fun v hv => by
    obtain ⟨B,m,f,c,hc,d,hd,k⟩ := cross (fun u : s => u.val.1) P hv
    obtain ⟨D,n,e,l,t⟩ := orient f m (fun u : s => u.val.2)
    exact ⟨_,n,e,t,_,hc,_,hd,k.mono (map_C l)⟩)
  choose c hc d hd k using fun i => (g i).2
  exact ⟨A,h,fun i => (g i).1,fun i b => if b then d i else c i,
    by rintro i (_|_); exact hc i; exact hd i,k⟩

namespace Tower
variable {s : Finset (Frame L × L)} (T : Tower R s)

abbrev top : Deck (RatFunc L) :=
  ⟨T.A.I × Bool,fun i => adj ((T.A i.1).map C) (set s (T.c i.1 i.2))⟩

lemma sub : (T.A.image C).Sub T.top Prod.fst := fun _ => adj_base

lemma upper : T.top.Covers (R.map C) := by
  refine ⟨fun i => ((T.cover.fg i.1).map C).adjoin (Set.finite_range _),fun v hv => ?_⟩
  obtain ⟨i,m⟩ := (T.cover.image C).hit v hv
  obtain g|g := (T.cross i).either m
  · exact ⟨(i,false),g⟩
  · exact ⟨(i,true),g⟩

lemma pole (j : T.top.I) (u : s) :
    (u.val.1.x - C (T.c j.1 j.2))⁻¹ ∈ T.top j := adj_gens ⟨u,rfl⟩

lemma center (j : T.top.I) : C (T.c j.1 j.2) ∈ T.top j :=
  T.upper.base j ⟨_,T.mem _ _,rfl⟩

lemma tests_top (j : T.top.I) (v : ValuationSubring (RatFunc L))
    (m : T.top j ≤ v.toSubring) (u : s) :
    tests u.val ∩ v ⊆ localize (T.top j) v := by
  rintro _ ⟨h,k⟩
  rcases h with rfl|rfl|rfl
  · refine loc_orient m ?_ k
    obtain p|p := T.constant j.1 u
    · exact .inl (adj_base ⟨_,p,rfl⟩)
    · exact .inr (adj_base ⟨_,p,map_inv₀ _ _⟩)
  · exact control m (T.center j) (T.pole j u) k
  · simpa using control_inv m (T.center j) (T.pole j u) (zero_mem _) (by simpa)

lemma disk [IsAlgClosed L] (D) (i) (h : T.A i ≤ D) :
    T.top.Disk (D.map C) := by
  have m := map_C h
  refine disk_pair (i,false) (i,true)
    (fun _ l _ => (T.cross i).split_over (m.trans l)) ?_ ?_
  · change (_ ⊔ adj _ _) ⊓ (_ ⊔ adj _ _) ≤ _
    rw [sup_adj m, sup_adj m]
    exact meet _ ((T.cross i).mono m)
  · rintro E l ⟨j,n⟩ v hv
    have k (b) (g : T.top (i,b) ≤ v.toSubring) : T.top (i,b) ≤ localize E v := by
      refine adj_le (m.trans (l.trans le_localize)) ?_
      rintro _ ⟨u,rfl⟩
      exact control_inv hv (n (T.center j)) (n (T.pole j u))
        (n (T.upper.base j ⟨_,T.mem _ _,rfl⟩)) (g (T.pole (i,b) u))
    exact ((T.cross i).either (m.trans (l.trans hv))).imp (k false) (k true)

lemma qi [IsAlgClosed L] : (T.sub.res (R.map C)).QI := by
  refine T.sub.qi (fun _ w => ?_)
  rw [join_image]
  exact T.disk _ _ (patch_le (A := T.A) w 0)

end Tower
end Frame

lemma homotopy [IsAlgClosed L] (P : Pool R) (n) :
    Function.Surjective (Place.act (n := n) (Place.full_mem C R)) := by
  intro y
  obtain ⟨B,h,x,rfl⟩ := H.represent y
  obtain ⟨s,g⟩ := finite_tests h Frame.tests Frame.tests_gen
  obtain ⟨T⟩ := Frame.tower P s
  have d : T.top.Dominates B := fun j v m =>
    g _ v ((T.upper.base j).trans le_localize) ((T.upper.base j).trans m)
      (fun _ u => T.tests_top j v m ⟨_,u⟩)
  obtain ⟨z,e⟩ := d.descend h T.upper x
  obtain ⟨w,rfl⟩ := (T.qi n).2 z
  obtain ⟨u,rfl⟩ := (T.A.image_qi C R n).2 w
  refine ⟨T.cover.germ u,?_⟩
  rw [Place.act_reads _ (T.A.image_reads C R) T.cover (T.cover.image C)]
  exact (T.sub.germ (T.cover.image C) T.upper _).symm.trans e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

