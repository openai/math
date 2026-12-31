module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Lake
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith

/-!
# Forcing through the lake
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set

namespace Point.Stone

/-- Find one witness, among those constrained by a fixed projection, for
which the forcing-cost bound holds at the meet predicate. -/
theorem force_meet {E : Point} {X Y : Type} [MulAction E.M X] [MulAction E.M Y]
    (xs : E.Stone X) (ys : E.Stone Y)
    {ι : Type} [Countable ι] [Nonempty ι] {p : ι → Set X} (dir : Directed (· ⊇ ·) p)
    (compact : ∀ i, E.Compact (p i))
    {A : Set X} (ca : E.Compact A) {f : X → Y} (hf : E.Equivar f)
    {y : Y} {c : ℝ}
    (h : ∀ i, ∃ x ∈ A, f x = y ∧ E.Force c (fun g => g • x ∈ p i)) :
    ∃ x ∈ A, f x = y ∧ E.Force c (fun g => g • x ∈ ⋂ i, p i) := by
  choose w mem eq pay using h
  let tail i := E.hull (⋃ j : {j | p j ⊆ p i}, MulAction.orbit E.M (w j.val))
  have tc i : E.Compact (tail i) := xs.compact_hull _
  have bit i j (hj : p j ⊆ p i) : MulAction.orbit E.M (w j) ⊆ tail i :=
    fun _ hz => E.subset_hull _ (mem_iUnion.mpr ⟨⟨j,hj⟩, hz⟩)
  have mono i j (hj : p j ⊆ p i) : tail j ⊆ tail i :=
    (tc i).hull_min (iUnion_subset fun k => bit _ _ (k.property.trans hj))
  have td : Directed (· ⊇ ·) tail := by
    intro i j
    obtain ⟨k, hi,hj⟩ := dir i j
    exact ⟨k, mono _ _ hi, mono _ _ hj⟩
  have : y ∈ f '' (⋂ i, tail i) := by
    rw [xs.image_iInter ys hf td tc]
    exact mem_iInter.mpr fun i => ⟨_, bit i i Subset.rfl (MulAction.mem_orbit_self _), eq i⟩
  obtain ⟨x,xm,fx⟩ := this
  obtain ⟨i⟩ := ‹Nonempty ι›
  have inc : tail i ⊆ A :=
    ca.hull_min (iUnion_subset fun k => ca.stable.orbit_subset (mem _))
  refine ⟨x, inc (mem_iInter.mp xm i), fx, Force.of_h (pay i).1 ?_ xm⟩
  rw [xs.h_iInter dir compact]
  refine iSup_le fun j => (E.h_mono (iInter_subset tail j) Subset.rfl).trans ?_
  unfold tail
  rw [xs.h_hull_iUnion _ (compact j)]
  · refine iSup_le fun k => (E.h_mono Subset.rfl k.property).trans ?_
    rw [E.h_orbit]
    exact (pay k).2
  · exact fun _ => Point.compact_orbit _

end Point.Stone

namespace BellTower

variable {E : Point} {T : BellTower E} {low : T.Banks}

theorem shore_le (T : BellTower E) (low : T.Banks) (m) [NeZero m] (r) :
    T.shore low m r ⊆ low m r := by
  rintro _ ⟨x,hx,rfl⟩
  exact hx m

theorem shore_red (T : BellTower E) (low : T.Banks) {m n} [NeZero m] [NeZero n] (h : m ∣ n)
    (r) :
    MapsTo (T.red h) (T.shore low n r) (T.shore low m r) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,(T.red_proj h x).symm⟩

namespace Creek

variable (o : T.Creek low)
include o

theorem stone_full : E.Stone T.Full := T.stone o.stone

theorem lake_compact {r} (hr : 1 ≤ r) : E.Compact (T.lake low r) := by
  have eq : T.lake low r = ⋂ (m : ℕ) (_ : NeZero m), T.proj m ⁻¹' low m r := by
    ext
    simp [lake]
  rw [eq]
  exact o.stone_full.iInter fun m => o.stone_full.iInter fun _ =>
    o.stone_full.preimage (o.stone _) (E.equivar_linearMap _) (o.compact m hr)

theorem shore_compact (m) [NeZero m] {r} (hr : 1 ≤ r) : E.Compact (T.shore low m r) :=
  (o.lake_compact hr).image (E.equivar_linearMap _)

variable {X Y : Type} [MulAction E.M X] [MulAction E.M Y] {m : ℕ} [NeZero m] {c r : ℝ}

/-- Estimate downstairs, supplied using representatives at arbitrarily
high (divisible) levels, lets one have the error term really coming
from a lake element. Also permits selecting parameters, e.g. a patch
candidate, common to all levels. -/
theorem select (xs : E.Stone X) (ys : E.Stone Y)
    {A} (ca : E.Compact A) {f : X → Y} (hf : E.Equivar f)
    {K : Set (X × (T.V m))} (ck : E.Compact K) {y : Y} (hr : 1 ≤ r)
    (h : ∀ n [NeZero n] (d : m ∣ n), ∃ x ∈ A, f x = y ∧ E.Force c
      (fun g => ∃ z ∈ low n r, (g • x, T.red d z) ∈ K)) :
    ∃ x ∈ A, f x = y ∧ E.Force c (fun g => ∃ z ∈ T.shore low m (2*r), (g • x,z) ∈ K) := by
  let cond : ℕ+ → Set (X × T.Full) := fun n =>
    (fun q => (q.1, T.proj m q.2)) ⁻¹' K ∩
      ⋂ (i : ℕ+) (_ : (i : ℕ) ∣ n), (fun q => T.proj i q.2) ⁻¹' low i (2*r)
  have ps := xs.prod o.stone_full
  have cm n : E.Compact (cond n) :=
    ps.inter
      (ps.preimage (xs.prod (o.stone _)) (Point.equivar_fst.prodMk
        ((E.equivar_linearMap _).comp Point.equivar_snd)) ck)
      (ps.iInter fun i => ps.iInter fun _ =>
        ps.preimage (o.stone _) ((E.equivar_linearMap _).comp Point.equivar_snd)
          (o.compact _ (by linarith)))
  have cmov (i j : ℕ+) (ij : (i : ℕ) ∣ j) : cond j ⊆ cond i :=
    fun _ q => ⟨q.1, mem_iInter₂.mpr fun k ki => mem_iInter₂.mp q.2 k (ki.trans ij)⟩
  have dir : Directed (· ⊇ ·) cond := fun i j =>
    ⟨i*j, cmov _ _ (dvd_mul_right _ _), cmov _ _ (dvd_mul_left _ _)⟩
  let p n := Prod.fst '' cond n
  have step n : ∃ x ∈ A, f x = y ∧ E.Force c (fun g => g • x ∈ p n) := by
    obtain ⟨x,xm,xy,hx⟩ := h (m * n.val) (dvd_mul_right ..)
    refine ⟨x,xm,xy,hx.imp fun g hg => ?_⟩
    obtain ⟨z,zl,zp⟩ := hg
    obtain ⟨Z,rfl⟩ := o.onto _ z
    rw [red_proj] at zp
    refine ⟨(g • x, Z), ⟨zp, mem_iInter₂.mpr fun k kn => ?_⟩,rfl⟩
    have := o.fee (kn.trans (dvd_mul_left _ m)) hr zl
    rwa [red_proj] at this
  have dp : Directed (· ⊇ ·) p := by
    intro i j
    obtain ⟨k,ik,jk⟩ := dir i j
    exact ⟨k,image_mono ik,image_mono jk⟩
  obtain ⟨x,xm,xy,hx⟩ := xs.force_meet ys dp (fun n => (cm n).image Point.equivar_fst) ca hf step
  refine ⟨x,xm,xy,hx.imp fun g hg => ?_⟩
  have : g • x ∈ Prod.fst '' (⋂ n, cond n) := by
    rw [ps.image_iInter xs Point.equivar_fst dir cm]
    exact hg
  obtain ⟨⟨a,z⟩,az,eq⟩ := this
  change a = _ at eq
  subst a
  refine ⟨_, ⟨z, ?_, rfl⟩, (mem_iInter.mp az 1).1⟩
  intro i h
  let k : ℕ+ := ⟨i, NeZero.pos i⟩
  exact mem_iInter₂.mp (mem_iInter.mp az k).2 k (dvd_refl _)

theorem lift (xs : E.Stone X) {x : X}
    {K : Set (X × (T.V m))} (ck : E.Compact K) (hr : 1 ≤ r)
    (h : ∀ n [NeZero n] (d : m ∣ n), E.Force c
      (fun g => ∃ z ∈ low n r, (g • x, T.red d z) ∈ K)) :
    E.Force c (fun g => ∃ z ∈ T.shore low m (2*r), (g • x,z) ∈ K) := by
  obtain ⟨_,_,eq,hx⟩ := o.select xs xs xs.compact (Point.Equivar.id E X) ck (y := x) hr
    (fun n _ d => ⟨x,trivial,rfl,h _ d⟩)
  subst x
  exact hx

theorem enters {x : T.V m} (hr : 1 ≤ r)
    (h : ∀ n [NeZero n] (d : m ∣ n), E.Force c
      (fun g => g • x ∈ T.red d '' low n r)) :
    E.Force c (fun g => g • x ∈ T.shore low m (2*r)) := by
  have xs := o.stone m
  refine (o.lift xs ((xs.prod xs).equalizer xs Point.equivar_snd Point.equivar_fst) hr h).imp ?_
  rintro g ⟨z, hz, eq : z = g • x⟩
  rwa [← eq]

theorem choose (xs : E.Stone X) {A : Set (X × (T.V m))} (ca : E.Compact A)
    {x : X} (hr : 1 ≤ r)
    (h : ∀ n [NeZero n] (d : m ∣ n), ∃ z : T.V m, (x,z) ∈ A ∧ E.Force c
      (fun g => g • z ∈ T.red d '' low n r)) :
    ∃ z : T.V m, (x,z) ∈ A ∧ E.Force c (fun g => g • z ∈ T.shore low m (2*r)) := by
  have v := o.stone m
  have ps := xs.prod v
  have ck := (ps.prod v).equalizer v Point.equivar_snd
    (Point.equivar_snd.comp Point.equivar_fst)
  have hx := o.select ps xs ca Point.equivar_fst ck (y := x) hr (c := c)
    (fun n _ d => (h n d).elim fun z hz => ⟨(x,z), hz.1, rfl, hz.2⟩)
  obtain ⟨⟨x',z⟩,ha,rfl',pay⟩ := hx
  change x' = x at rfl'
  subst x'
  refine ⟨z,ha,pay.imp ?_⟩
  rintro g ⟨u, hu, eq : u = g • z⟩
  rwa [← eq]

end Creek
end BellTower

end OAI.NumberTheory.Langlands.BlochKato.TP
