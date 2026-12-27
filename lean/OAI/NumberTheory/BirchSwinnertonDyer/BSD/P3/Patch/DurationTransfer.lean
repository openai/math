module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Fusion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Tensor

/-!
# Transfer of exact durations through simultaneous modification

Two uses of strictness: horizontal equations by comparing nested lattices;
ordinary periods acting in the window, inheriting durations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}


variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {N : Net I T} {a b : Cut T} {P : Period}

namespace Space
namespace Desk

variable (d : Desk X a P)


theorem duration_pow (k : ℕ) : (d.act (P.z ^ k)).HasDuration (k • a) := by
  rw [map_pow]
  exact d.dur.pow k

theorem injective_dvd {r} {k : ℕ} (h : r ∣ P.z ^ k) : Injective (d.act r) := by
  obtain ⟨s,h⟩ := h
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply (map_eq_zero_iff _ (injective_shift_nsmul d.reg k)).mp
  rw [← (d.duration_pow k).kernel, h, mul_comm, map_mul, Map.mul_apply, hx, map_zero]

theorem range_dvd {r} {k : ℕ} (h : r ∣ P.z ^ k) :
    Set.range (X.shift (k • a)) ⊆ Set.range (d.act r) := by
  obtain ⟨s,h⟩ := h
  rw [← (d.duration_pow k).image, h, map_mul]
  rintro _ ⟨x,rfl⟩
  exact ⟨_, rfl⟩

theorem range_iff {r s} {k : ℕ} (h : P.z ^ k = r*s) (x) :
    x ∈ Set.range (d.act r) ↔ d.act s x ∈ Set.range (X.shift (k • a)) := by
  rw [← (d.duration_pow k).image, h, mul_comm, map_mul]
  exact exists_congr fun _ => (d.injective_dvd ⟨_,h.trans (mul_comm ..)⟩).eq_iff.symm


include d in
theorem range_shift_iff {c} {n : ℕ} (h : n • a = b+c) (x) :
    x ∈ Set.range (X.shift b) ↔ X.shift c x ∈ Set.range (X.shift (n • a)) := by
  have hi := injective_shift_mono (show c ≤ n • a by rw [h]; exact le_add_self)
    (injective_shift_nsmul d.reg n)
  rw [h,add_comm, shift_add]
  exact exists_congr fun _ => hi.eq_iff.symm

variable {d} {e : Desk Y a P}

/-- A strict compatible map reflects exact durations. -/
theorem Respects.reflect {f : Map X Y} (hf : d.Respects e f)
    (h : ∀ (n : ℕ) x, f x ∈ Set.range (Y.shift (n • a)) ↔ x ∈ Set.range (X.shift (n • a)))
    {r} (hr : ∃ k : ℕ, r ∣ P.z ^ k) (hb : ∃ n : ℕ, b ≤ n • a)
    (he : (e.act r).HasDuration b) :
    (d.act r).HasDuration b := by
  obtain ⟨n,hn⟩ := hb
  obtain ⟨k,hk⟩ := hr
  refine Map.hasDuration_of_image (d.degree _) (injective_shift_mono hn
    (injective_shift_nsmul d.reg n)) (d.injective_dvd hk) ?_
  obtain ⟨c,hc⟩ := exists_add_of_le hn
  obtain ⟨s,hs⟩ := hk
  ext x
  rw [d.range_iff hs, ← h, hf s x, ← e.range_iff hs, he.image, e.range_shift_iff hc,
    ← f.map_shift, h, ← d.range_shift_iff hc]

end Desk


end Space

variable [Finite I]
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}

open BSD.P2

namespace Splice
variable {Q : Type*} [Category* Q] [Preadditive Q] {F G : T ⥤ C ⥤ Obj Q}
variable {u : Skylight N F} {v : Skylight N G} (η : Splice u v B)
include η

theorem levelDuration (i) {r} (hr : ∃ k : ℕ, r ∣ N.P.z ^ k) (hb : ∃ n : ℕ, b ≤ n • N.c i)
    (h : LevelDuration (u.op i r) b) : LevelDuration (v.op i r) b := by
  obtain ⟨k,hk⟩ := B.clear
  rw [v.duration_iff_eval _ _ hb]
  intro t
  have hf : ((v.eval t).desk i).Respects (((u.eval t).desk i).arr s) _ :=
    (η.patch k hk t).norm_act (η.respects_testOut k hk (Obj.eval t)) i
  exact hf.reflect ((η.patch k hk t).strict i) hr hb
    (Map.HasDuration.arr ((u.duration_iff_eval _ _ hb).mp h t) s)

theorem op_eq (i) {r r'} (h : u.op i r = u.op i r') : v.op i r = v.op i r' := by
  obtain ⟨k,hk⟩ := B.clear
  refine testTower_ext fun t => Map.ext fun x => ?_
  have he : ((u.eval t).w i).act r = ((u.eval t).w i).act r' :=
    congrArg (testTower _ _ _) h
  change ((v.eval t).w i).act r x = ((v.eval t).w i).act r' x
  have nn := (η.patch k hk t).norm_act (η.respects_testOut k hk (Obj.eval t)) i
  apply (η.patch k hk t).injective_norm i
  rw [nn, nn, he]

end Splice


namespace Space

/-- A modification in one direction by a single integral equation. -/
structure WindowIdeal (v : Win N Y) (i : I) (r : N.P.A) (f : Map Z Y) : Prop where
  inj : Injective f
  range (y) : y ∈ Set.range f ↔ Y.toComp (N.c i) y ∈ Set.range ((v.w i).act r)
  inj_comp : Injective (f.compAt (N.c i))
  range_comp : Set.range (f.compAt (N.c i)) = Set.range ((v.w i).act r)

variable {u : Win N X} {v : Win N Y} {i : I} {r : N.P.A} {f : Map Z Y}

omit [Finite I] in
theorem WindowIdeal.range_dvd (h : WindowIdeal v i r f) {k : ℕ} (hk : r ∣ N.P.z ^ k) :
    Set.range (Y.shift (k • N.c i)) ⊆ Set.range f := fun _ hy =>
  (h.range _).mpr ((v.desk i).range_dvd hk ((Y.toComp _).map_range_shift hy))

theorem IsPatch.windowIdeal {A : Grid I N.P Unit} (hi : A.Unary i)
    (hr : (A i).val () () = N.P.incl r)
    (p : IsPatch v A 0 (piLift (fun _ => f))) :
    WindowIdeal v i r f := by
  have hg x : proj () ((v.desk i).cleared (p.clears i) x) = (v.w i).act r (proj () x) := by
    rw [Desk.proj_cleared, Fintype.sum_unique, (v.desk i).scalar_congr _ (.incl r) hr,
      Desk.scalar_incl]
    simp
    rfl
  refine ⟨fun x y h => p.injective (pi_ext fun _ => h), fun y => ?_,
    fun x y h => p.cancel_proj i (fun _ => h), ?_⟩

  · constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,hx⟩ := p.pass i z
      exact ⟨_,(hg x).symm.trans (congrArg (proj ()) hx)⟩
    · rintro ⟨x,hx⟩
      obtain ⟨z,hz⟩ := (p.range (piMk _ (fun _ => y))).mpr (fun j => by
        by_cases h : j = i
        · subst j; exact ⟨piMk _ (fun _ => x), pi_ext (fun _ => (hg _).trans hx)⟩
        · exact v.pass_trivial _ j (hi j h) rfl _)
      exact ⟨z, congrArg (proj ()) hz⟩
  · have e x : (v.w i).act r (proj () (p.norm i x)) = f.compAt (N.c i) x :=
      (hg _).symm.trans (p.proj_cleared_norm i () x)
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,e x⟩
    · rintro _ ⟨y,rfl⟩
      obtain ⟨x,hx⟩ := (p.bijective_norm hi (fun _ _ => rfl)).2 (piMk _ (fun _ => y))
      exact ⟨x, by rw [← e,hx]; rfl⟩


/-- Comparing two lattices nested by multiplication by a single local equation. -/
theorem IsPatch.windowIdeal_scale {k} {η : Map Y (X.arr s)}
    (p : IsPatch u B k η) (h : v.RespectsArr u η)
    {c : I → N.P.Lˣ} (hi : ∀ j, j ≠ i → c j = 1) (hr : (c i).val = N.P.incl r)
    (hd : f.Degree 0)
    (q : IsPatch u (B.scale c) k (η.comp f)) :
    WindowIdeal v i r f := by
  have hc : (Grid.line c).Clears 0 := by
    rw [Grid.line_clears]
    intro j
    by_cases hj : j = i
    · rw [hj, hr]; exact .incl r
    · rw [hi j hj]; exact .one
  refine IsPatch.windowIdeal (.line hi) ((Grid.line_apply ..).trans hr)
    (p.of_tensor h hc (by rw [N.cost_zero]; exact degree_piLift fun _ => hd) ?_)
  rw [zero_add]
  rw [← Grid.line_tensor] at q
  have q' := q.reindex (Equiv.punitProd s).symm
  rw [Grid.reindex_symm] at q'
  exact q'

end Space


variable {Q : Type*} [Category* Q] [Preadditive Q] {F : T ⥤ C ⥤ Obj Q}

theorem slot_duration_of_regular {f : TowerEnd F [a]}
    (hi : ∀ r, Injective (((test F (Obj.eval r)).compAt a).shift b))
    (h : ∀ r, (testTower F (Obj.eval r) a f).HasDuration b)
    {ps} (hp : QSlot.Live F [a] ps) :
    NatDuration (TowerEnd.slot ps hp f) b := by
  choose g gb gd ge using h
  have hd : TestWDegree g (-b.val) := by
    refine ⟨gd, ?_⟩
    intro r s k x
    apply hi s
    rw [← ((testLE F (evalMap k)).compAt a).map_shift,
      ← Map.mul_apply, ← Map.mul_apply, ← ge, ← ge, testTower_le]
  refine ⟨hd.sat hp, (isIso_iff_testMap _).mpr (fun r => ?_), testNat_ext (fun r => ?_)⟩
  · rw [TestWDegree.testMap_sat]
    exact (Map.isUnit_iff _).mp (((Map.isUnit_iff _).mpr (gb r)).map _)
  · rw [testNat_nat, testMap_relax, TestWDegree.testMap_sat, ← eval_testTower, ge,
      map_mul, IsSlot.eval_shift, show Cut.ofLE (neg_nonpos.mpr b.2) = b from Subtype.ext (by simp)]
    rfl

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
