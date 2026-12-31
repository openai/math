module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bunch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Lines and bands on every star test

Here we need the basic star bounds, regularity, unary CRT, and guards
for propagating along a seam. The aim is to build port readings on
every test.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

namespace Arbor

lemma combine {k k' : Set (Paint K)} {p p' u u' : Finset ℕ}
    (h : Arbor k p u) (h' : Arbor k' p' u') (d : Disjoint p u') :
    Arbor (k ∪ k') (p ∪ p') (u ∪ u') := by
  obtain ⟨l,g,rfl,rfl,b⟩ := h
  obtain ⟨l',g',rfl,rfl,b'⟩ := h'
  refine ⟨_, g.append g' (d.mono_right b'), by simp, by simp, ?_⟩
  rw [Route.used_append]
  exact Finset.union_subset_union b b'

lemma redirect {i L} {c : ℕ → Seam K} (n : i ∉ L) (hc : ∀ j ∈ L, Bud (c j))
    {j} (hj : j ∈ L) :
    Arbor (arcs i L c) (insert i (L.erase j)) (insert i L) := by
  have ne : i ≠ j := by grind
  have a : Arbor (arcs i (L.erase j) c) (L.erase j) (insert i (L.erase j)) :=
    arbor_arcs (by simp [n]) (fun k hk => hc k (Finset.mem_of_mem_erase hk))
  have b : Arbor ({seam j i (c j)} : Set (Paint K)) {i} {i,j} := by
    rw [← seam_turn]
    have f : Bud (turn (c j)) := by
      obtain ⟨T,hT⟩ := Seam.exists_box (hc j hj).2
      exact ⟨Seam.flip_nonneg.mpr (hc j hj).1,hT.flip.compact⟩
    simpa using Arbor.add (u:={j}) (i:=j) (j:=i) .nil (by simp) (by simpa) f
  have z := a.combine b (by simp [n])
  rw [Set.union_comm,Set.singleton_union,←arcs_insert,Finset.insert_erase hj,
      Finset.union_comm,Finset.singleton_union] at z
  exact z.mono (by grind)

end Arbor

namespace Test

variable (K) (X : Test)

omit [MeasurableSpace K] [BorelSpace K] in
lemma bud (i) : Bud (X.edge K i) := by
  obtain ⟨T,hT⟩ := Seam.exists_box ((X.win i).run_compact K)
  exact ⟨Seam.tint_nonneg _ ((X.win i).run_nonneg K),
     Seam.InBox.compact (fun z nz => hT z fun e => nz (by simp [edge, Seam.tint_apply,e]))⟩

lemma branch {i} (hi : i ∈ X.leaves) :
    seam i X.root (X.edge K i) ∈ X.cut K := ⟨_,hi,rfl⟩

lemma arbor : Arbor (X.cut K) X.leaves (insert X.root X.leaves) :=
  Arbor.arbor_arcs (by simp [Fan.leaves]) (fun i _ => X.bud K i)

lemma forest : Forest (shortRoad K) (X.cut K) := (X.arbor K).forest

variable {K} {R : Type} [Ring R] {F : Fabric R (Paint K)}

lemma dry (reg : ∀ {k}, Forest (shortRoad K) k → F.Reg k) : Dry F (X.cut K) X.face := by
  intro j hj p hp
  by_cases e : j = X.root
  · subst j
    exact (X.arbor K).mono_dot reg (by simp [Fan.leaves]) hp
  have z := Arbor.redirect (c:=X.edge K) (i:=X.root) (by simp [Fan.leaves])
    (fun j _ => X.bud K j) (show j ∈ X.leaves from Finset.mem_erase.mpr ⟨e,hj⟩)
  exact z.mono_dot reg (by simp [e]) hp

end Test

namespace Port
variable {R : Type} [Ring R] {F : Fabric R (Paint K)}

variable {s : Finset ℕ} {k : Set (Paint K)} {i j i₀ : ℕ} {Z : DC R} (r : Port F k Z s i₀)

lemma earn (hi : i ∈ s) (hj : j ∈ s) {a : Paint K} (ha : a ∈ k)
    {p q : Pin} (n : 0 ≤ q)
    (g : F.Guard {a, tack K j q} (tack K i p)) :
    r.Gain (tack K i p - tack K j q) := by
  apply r.gain_guard (.tack hj _) (.tack hi _) ((tack_nonneg ..).mpr n)
  exact ⟨g.nonneg, fun d => (g.le d).trans (F.den_subset (by grind) _)⟩

private def Floats (i j : ℕ) :=
  ∀ (v : VPlace) x, 0 ≤ x →
    ∃ y, 0 ≤ y ∧ r.Gain (drip K i (Finsupp.single v y) - drip K j (Finsupp.single v x))

private theorem floats_self : r.Floats i i :=
  fun _ _ h => ⟨_,h,by rw [sub_self]; exact r.gain_zero⟩

private theorem floats_along (ch : F.Chord) (hi : i ∈ s) (hj : j ∈ s)
    {a : Seam K} (ha : seam i j a ∈ k) (b : Bud a) : r.Floats i j := by
  by_cases e : i = j
  · subst i; exact r.floats_self
  intro v x hx
  obtain ⟨t,ht⟩ := Seam.exists_box b.2
  let T := max t 0
  obtain ⟨H,hH⟩ := (b.2.isCompact_range a.continuous).bddAbove
  have g := ch e b.1 (lo:=-T) (L:=2*T)
    (mul_nonneg (by norm_num) (le_max_right ..))
    (fun z hz => by
      rw [show -T + 2*T = T by ring]
      exact abs_le.mp ((ht z hz.ne').trans (le_max_left ..)))
    (fun _ => hH (Set.mem_range_self _)) v (η:=1/2) (by norm_num) (by norm_num) hx
    (le_max_left ..) (le_max_right ..)
  simp only [drip_single]
  exact ⟨_, le_max_of_le_right (by positivity),
    r.earn hi hj ha (smul_nonneg hx (Pin.base_nonneg _)) g⟩

theorem joined_test {X : Test} (r : Port F (X.cut K) Z X.face i) (ch : F.Chord) : r.Joined := by
  intro j hj v x hx
  have a : r.Floats i X.root := by
    by_cases e : i = X.root
    · subst i; exact r.floats_self
    exact r.floats_along ch r.here X.rooted (X.branch K (Finset.mem_erase.mpr ⟨e,r.here⟩)) (X.bud ..)
  have b : r.Floats X.root j := by
    by_cases e : j = X.root
    · subst j; exact r.floats_self
    apply r.floats_along ch X.rooted hj (a:=turn (X.edge K j))
    · rw [seam_turn]; exact X.branch K (Finset.mem_erase.mpr ⟨e,hj⟩)
    · obtain ⟨_,h⟩ := Seam.exists_box (X.bud K j).2
      exact ⟨Seam.flip_nonneg.mpr (X.bud K j).1,h.flip.compact⟩
  obtain ⟨y,n,g⟩ := b v x hx
  obtain ⟨z,-,p⟩ := a v y n
  exact ⟨z,by simpa using p.add g⟩
end Port

namespace Test

variable (K) (X : Test)

def bunch : Bunch K :=
  ⟨X.root, X.leaves, X.leaves, X.edge K, 0⟩

omit [MeasurableSpace K] [BorelSpace K] in
@[simp] theorem out_empty : (X.bunch K).out = ∅ := by simp [Bunch.out,bunch]

@[simp] theorem twist (d) : (X.bunch K).twist d = -drip K X.root d := by
  simp [Bunch.twist,bunch,pricks]

@[simp] theorem bunch_cut : (X.bunch K).cut = X.cut K := rfl

theorem closed (b) : (X.bunch K).Closed b where
  root := by simp [bunch,Fan.leaves]
  sub := Finset.Subset.refl _
  c i _ := X.bud K i
  p _ _ := ⟨le_refl (0 : Seam K),HasCompactSupport.zero⟩
  walls := by simp

end Test

namespace StarPower

variable {E : Point} {F : Fabric E.R (Paint K)} {b} {ν}
  (g : StarPower F b ν)
include g

/-- Bounds at an individual test. -/
theorem bounds_test (X : Test) :
    ∃ T, (∀ d, charge d ≤ -T → (Hold F (X.cut K) X.root d).Pure 0) ∧
      (∀ d, T ≤ charge d → (Hold F (X.cut K) X.root d).Pure 1) := by
  obtain ⟨u,hu⟩ := ((X.bunch K).axes.finite_toSet.image b).bddAbove
  let m := max (X.leaves.card : ℝ) u
  obtain ⟨T,r⟩ := g.fin _ m ((X.leaves.finite_toSet.image (X.edge K)).insert 0)
  have small : (X.bunch K).Small b (insert 0 (X.edge K '' X.leaves)) m :=
    ⟨le_max_left .., fun _ h => le_max_of_le_right (hu ⟨_,h,rfl⟩),
      fun _ h => Set.mem_insert_of_mem _ ⟨_,h,rfl⟩, fun _ _ => Set.mem_insert ..⟩
  refine ⟨T, fun d h => ?_, fun d h => ?_⟩
  · simpa [Bunch.sx] using r.hot _ (X.closed ..) small d h
  · simpa [Bunch.sx] using r.cold _ (X.closed ..) small (X.out_empty K) d h

theorem bounds_raft (pos : F.Pos) (X : Test) :
    ∃ T, Raft.Bounds (U := Hold F (X.cut K) X.root) T := by
  obtain ⟨T,a,c⟩ := g.bounds_test X
  refine ⟨T, fun d h => ?_, fun d h => a d h 1 (by decide)⟩
  apply le_bot_iff.mp
  intro x hx
  exact congrArg Subtype.val ((pos.slot _ _).cycle_zero (c d h 0 (by decide)) ⟨x,hx⟩)

end StarPower

/-- The skeleton of an album. We keep meromorphic and local carriers
opaque; this only records them, ports, and their reading properties. -/
structure Spine (S : Stage K) where
  Z : Coef → Test → DC S.E.R
  port (M X) : Port (S.F M) (X.cut K) (Z M X) X.face X.root
  curve : Coef → Test → Curve S.E.R
  fil (M X) : (curve M X).Fil
  stamp (M X) : (curve M X).A →ₗ[S.E.R] Z M X
  on (M X) : (port M X).raft.On (fil M X) (stamp M X)
  tight (M X) : (port M X).Tight
  joined (M X) (i) (hi : i ∈ X.face) : ((port M X).reroot hi).Joined
  converts (M) {X Y} : X ≤ Y → ∀ d, (S.F M).To (Test.cut K Y) d (Test.cut K X) d

theorem Spine.exists_of {S : Stage K}
    (loom : ∀ M, (S.F M).Loom S.bed (shortRoad K))
    (ch : ∀ M, (S.F M).Chord)
    (power : ∀ M, ∃ ν, StarPower (S.F M) S.b ν)
    (conv : ∀ M {X Y}, X ≤ Y → ∀ d, (S.F M).To (Test.cut K Y) d (Test.cut K X) d) :
    Nonempty (Spine S) := by
  choose Z port₀ using fun M (X : Test) => (X.dry (loom M).reg).port X.rooted
  let p M X := (port₀ M X).some
  have tight M X : (p M X).Tight := by
    refine (p M X).tight (X.leaves.finite_toSet.image _) ((loom M).reg (X.forest K)) ?_
    intro x y h
    rw [tack_eq,tack_eq]
    exact (loom M).covered X.root (by rw [← Pole.pin_inf,h,map_zero])
  refine ⟨⟨Z, p, fun M X => (p M X).raft.curve, fun M X => (p M X).raft.fil,
    fun M X => Raft.root (Z M X), fun M X => ?_, tight,
    fun M X _ h => ((p M X).reroot h).joined_test (ch M), conv⟩⟩
  obtain ⟨_,g⟩ := power M
  exact (Port.ok (tight M X) ((p M X).joined_test (ch M))
    (g.bounds_raft (loom M).pos X)).centered

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
