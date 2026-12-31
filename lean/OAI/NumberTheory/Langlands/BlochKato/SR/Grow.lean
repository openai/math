module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Crown
import OAI.NumberTheory.Langlands.BlochKato.SR.Crown.Seeds
import OAI.NumberTheory.Langlands.UltraRealization.UltraTheory
import OAI.NumberTheory.Langlands.DegreesRestrict
import OAI.NumberTheory.Langlands.UltraCAT0
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete

/-!
# Existence of the outer core

After realizing the metric spaces for all racks, we pass to limits in all
the maps. Each is a contraction raising both degrees, which gives us
a common limit method: lift points in the domain and then pass by continuity.
-/


noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open Cal
namespace Crown

variable {κ : Type} {E : κ → Type} {I : Type}
variable {U : UFrame I} {G : I → Grove E}
variable {Z : Crown U G} {a b c : Rack E}

/-- A family of contractions between stages for which we can lift. -/
structure Moves (U : UFrame I) (f : ∀ i, (G i).X a → (G i).X b) : Prop where
  nice : ∃ B : ℝ, ∀ᶠ i in U.f,
    (∀ x y, dist (f i x) (f i y) ≤ dist x y) ∧
    dist (f i ((G i).o a)) ((G i).o b) ≤ B ∧
    ∀ s, Raises (side ((G i).d a) s) (side ((G i).d b) s) (f i)

def liftFn (Z : Crown U G) (f : ∀ i, (G i).X a → (G i).X b) (x : Z.g.X a) : Z.g.X b :=
  letI : Nonempty (Z.g.X b) := ⟨Z.g.o b⟩
  Classical.epsilon (Z.Sees (fun i => f i (Z.rep a x i)))

variable [U.CI]

namespace Seed

variable (h : Z.Seed) {f : ∀ i, (G i).X a → (G i).X b} (k : Moves U f)
include h k

private lemma realizes_image {u} {x : Z.g.X a} (hu : Z.Sees u x) :
    ∃ y, Z.Sees (fun i => f i (u i)) y := by
  obtain ⟨B,g⟩ := k.nice
  apply of_close
  intro ε he
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp (h.dense a x) _ (half_pos he)
  obtain ⟨v,hv,vm,t⟩ := h.liftDom hz
  let d := dist z (Z.g.o a)
  let c s := side (Z.g.d a) s z
  let K := max (d+1+B) (max (1-c false) (1-c true))
  obtain ⟨y,hy⟩ := h.full b (fun i => f i (v i)) K (by
    have lo s : -K < c s := by
      have : 1 - c s ≤ K := by cases s <;> simp [K]
      linarith
    filter_upwards [g,vm,(hv.dist_tends (h.origin _)).eventually_le_const
      (show d < d+1 by linarith),(t false).eventually_const_le (lo false),
      (t true).eventually_const_le (lo true)] with i hi vi di ht hu
    have r := hi.2.2 false _ vi.1
    have s := hi.2.2 true _ vi.2
    refine ⟨⟨r.1,s.1⟩,?_,?_⟩
    · exact (dist_triangle ..).trans
        ((add_le_add ((hi.1 ..).trans di) hi.2.1).trans (le_max_left ..))
    · rintro (_|_)
      · exact ht.trans r.2
      · exact hu.trans s.2)
  refine ⟨y,?_⟩
  filter_upwards [g, ((Z.sees_rep y).dist_tends hy).eventually_le_const
    (show dist y y < ε/2 by simpa using half_pos he), (hu.dist_tends hv).eventually_le_const hxz]
    with i hi hi' hi''
  rw [dist_comm] at hi''
  exact (dist_triangle ..).trans
    ((add_le_add hi' ((hi.1 ..).trans hi'')).trans_eq (add_halves ε))

lemma moves {u} {x : Z.g.X a} (hu : Z.Sees u x) :
    Z.Sees (fun i => f i (u i)) (Z.liftFn f x) := by
  have hv := Z.sees_rep x
  have l : Z.Sees (fun i => f i (Z.rep a x i)) (Z.liftFn f x) :=
    Classical.epsilon_spec (h.realizes_image k hv)
  have d := hu.dist_tends hv
  rw [dist_self] at d
  exact l.of_close (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (k.nice.choose_spec.mono fun _ hi => hi.1 ..) d)

lemma raises (s) : Raises (side (Z.g.d a) s) (side (Z.g.d b) s) (Z.liftFn f) := by
  intro x hx
  obtain ⟨u,r,m,t⟩ := h.lift s hx
  refine h.upper (h.moves k r) s t ?_
  filter_upwards [m,k.nice.choose_spec] with i hi hi' using hi'.2.2 s _ hi

end Seed

lemma Valid.warms {C} (h : Z.Valid C) (R) (F : ∀ i, (G i).Heat)
    (H : ∀ᶠ i in U.f, (F i).Law R) : ∃ f, Z.Warm F f ∧ f.Law R := by
  have m (a) {t} (ht : 0 ≤ t) : Moves U (fun i x => (F i).warm a x t) := by
    refine ⟨Real.sqrt (t^2 * (R + Z.g.mass a)),?_⟩
    filter_upwards [H,h.n_eq] with i hi hi'
    refine ⟨fun _ _ => ((hi.iso a ht).dist_eq ..).le,Real.le_sqrt_of_sq_le ?_,
      fun s => hi.raises a s ht⟩
    rw [hi.move a _ ht,Grove.mass,Grove.mass,hi']
  let f : Z.g.Heat := ⟨fun a x t => Z.liftFn (fun i x => (F i).warm a x t) x⟩
  have w : Z.Warm F f := fun _ _ _ _ ht => h.moves (m _ ht)
  refine ⟨f,w,?_,?_,?_,?_⟩
  · intro a t ht
    refine Isometry.of_dist_eq fun x y => tendsto_nhds_unique
      ((w a ht (Z.sees_rep x)).dist_tends (w a ht (Z.sees_rep y))) ?_
    exact (Z.tends a x y).congr' (H.mono fun _ hi => ((hi.iso a ht).dist_eq ..).symm)
  · intro a x t ht
    refine tendsto_nhds_unique (((w a ht (Z.sees_rep x)).dist_tends (Z.sees_rep x)).pow 2)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [H,h.n_eq] with i hi hi'
    rw [hi.move a _ ht,Grove.mass,Grove.mass,hi']
  · intro a s t ht
    exact h.raises (m a ht) s
  · intro a b c j x t u hu
    exact (w c hu (h.ins j _ (Z.sees_rep x))).eq (h.ins j _ (w a hu (Z.sees_rep x)))
      (H.mono fun _ hi => hi.split j _ t hu)

/-! ### Cap and predrop -/

lemma Seed.cap (h : Z.Seed) {C} (hc : ∀ᶠ i in U.f, (G i).Capped C) :
    Z.g.Capped C := by
  have lo (a s) : Z.g.o a ∈ (side (Z.g.d a) s).dom ∧ 0 ≤ side (Z.g.d a) s (Z.g.o a) := by
    refine h.upper (h.origin a) s tendsto_const_nhds ?_
    filter_upwards [hc] with i hi
    refine ⟨?_,(hi.zero ..).ge⟩
    cases s
    · exact (hi.mem _).1
    · exact (hi.mem _).2
  have up (a s x) (hx : x ∈ (side (Z.g.d a) s).dom) :
      side (Z.g.d a) s x ≤ C * dist x (Z.g.o a) := by
    obtain ⟨u,r,m,t⟩ := h.lift s hx
    refine le_of_tendsto_of_tendsto t ((r.dist_tends (h.origin _)).const_mul C) ?_
    filter_upwards [m,hc] with i hm hi using hi.upper a s hm
  refine ⟨?_,fun a => ⟨(lo a false).1,(lo a true).1⟩,?_,fun a s _ => up a s _⟩
  · intro a r s hr hs x
    exact ge_of_tendsto (h.tendsto_surplus (Z.sees_rep x) hr hs)
      (hc.mono fun _ hi => hi.reserve a hr hs _)
  · intro a s
    exact le_antisymm (by simpa using up a s _ (lo a s).1) (lo a s).2

private lemma Seed.finish (h : Z.Seed) {C}
    (L : ∀ᶠ i in U.f, (G i).Law) (hc : ∀ᶠ i in U.f, (G i).Capped C)
    (ins : ∀ {a b c} (j : Join a b c) P {x u}, Z.Sees u x →
      Z.Sees (fun i => (G i).ins j (u i) P) (Z.g.ins j x P))
    (drop : ∀ {a b c} (j : Join a b c) {x u}, Z.Sees u x →
      Z.Sees (fun i => (G i).drop j (u i)) (Z.g.drop j x))
    (ih : ∀ {a b c} (j : Join a b c) P s,
      Raises (side (Z.g.d a) s) (side (Z.g.d c) s) (fun x => Z.g.ins j x P))
    (dh : ∀ {a b c} (j : Join a b c) s,
      Raises (side (Z.g.d c) s) (side (Z.g.d a) s) (Z.g.drop j)) :
    Z.Valid C := by
  refine ⟨h,⟨?_,h.dense⟩,h.cap hc,ins,drop⟩
  refine ⟨?_,?_,?_,ih,?_,?_,?_,dh,?_⟩
  · obtain ⟨i,hi,hi'⟩ := (L.and h.n_eq).exists
    exact hi' ▸ hi.n_pos
  · intro a b c j x y P Q
    refine tendsto_nhds_unique (((ins j P (Z.sees_rep x)).dist_tends
      (ins j Q (Z.sees_rep y))).pow 2) ((((Z.tends _ x y).pow 2).add_const _).congr' ?_)
    filter_upwards [L,h.n_eq] with i hi hi'
    rw [hi.chart,hi']
  · intro a b c j
    exact (ins j 1 (h.origin a)).eq (h.origin c) (L.mono fun _ hi => hi.ins_o j)
  · intro a b c ab bc t j k g j' z x P Q
    exact (ins k Q (ins j P (Z.sees_rep x))).eq (ins j' _ (Z.sees_rep x))
      (L.mono fun _ hi => hi.assoc z ..)
  · intro a b c j x P
    exact (drop j (ins j P (Z.sees_rep x))).eq (Z.sees_rep x)
      (L.mono fun _ hi => hi.drop_ins ..)
  · intro a b c j x y
    exact le_of_tendsto_of_tendsto ((drop j (Z.sees_rep x)).dist_tends (drop j (Z.sees_rep y)))
      (Z.tends _ x y) (L.mono fun _ hi => hi.drop_le ..)
  · intro a b c ab ac t j k l m z x Q
    exact (drop m (ins k Q (Z.sees_rep x))).eq (ins l Q (drop j (Z.sees_rep x)))
      (L.mono fun _ hi => hi.drop_square z ..)

/-- Complete provisional data with the insertion and drop maps. -/
lemma Seed.grow (h : Z.Seed) {C}
    (L : ∀ᶠ i in U.f, (G i).Law) (hc : ∀ᶠ i in U.f, (G i).Capped C) :
    ∃ Z' : Crown U G, Z'.Valid C := by
  have m {a b c} (j : Join a b c) P : Moves U (fun i x => (G i).ins j x P) := by
    refine ⟨Real.sqrt (dist P 1 ^ 2 / Z.g.n),?_⟩
    filter_upwards [L,h.n_eq] with i hi hi'
    refine ⟨fun _ _ => (hi.ins_dist ..).le,Real.le_sqrt_of_sq_le ?_,hi.ins_good j P⟩
    rw [←hi.ins_o j,hi.chart,hi']; simp
  have d {a b c} (j : Join a b c) : Moves U (fun i => (G i).drop j) := by
    refine ⟨0,?_⟩
    filter_upwards [L] with i hi
    exact ⟨hi.drop_le j,by rw [hi.drop_o,dist_self],hi.drop_good j⟩
  let Z' : Crown U G := {
    g := { Z.g with
      ins := fun j x P => Z.liftFn (fun i y => (G i).ins j y P) x
      drop := fun j => Z.liftFn (fun i => (G i).drop j) }
    rep := Z.rep
    tends := Z.tends
  }
  have h' : Z'.Seed := ⟨h.dense,h.n_eq,h.recover,h.origin,h.full⟩
  exact ⟨Z', h'.finish L hc (fun j P => h.moves (m j P)) (fun j => h.moves (d j))
    (fun j P => h.raises (m j P)) (fun j => h.raises (d j))⟩

end Crown

/-! ### Constructing the metric spaces -/

namespace Crown.Build

variable {κ : Type} {E : κ → Type} {I : Type}
variable (U : UFrame I) (G : I → Grove E) (a : Rack E)

abbrev Y := UltraLimit U.ultra (fun _ => 1) (fun i => (G i).o a)

def R : UltraRealization U (Y U G a) (fun i => (G i).X a) :=
  UltraRealization.canonical _ _ _ (fun _ => one_pos)

def D : DegreePair (Y U G a) :=
  (R U G a).ultraPair 0 (fun i => (G i).d a) 0 0

def root : (D U G a).core :=
  ⟨0,(D U G a).subset_core UltraRealization.ultraPair_mem⟩

def seedling (n : ℝ) : Crown U G where
  g := {
    X := fun a => (D U G a).core
    o := root U G
    d := fun a => (D U G a).onCore
    ins := fun _ _ _ => root U G _
    drop := fun _ _ => root U G _
    n := n
  }
  rep := fun a x => (R U G a).rep x
  tends := fun a x y => ((R U G a).tendsto_dist x y).congr (fun _ => one_mul _)

lemma sees_o : (R U G a).Realizes (fun i => (G i).o a) 0 :=
  (UltraRealization.canonical_realizes _).mpr UltraLimit.represents_zero

variable {U G}
variable {C : ℝ} (H : ∀ᶠ i in U.f, (G i).Capped C)
include H

lemma recover :
    (R U G a).RecoversPair (D U G a) (fun i => (G i).d a) 0 0 := by
  refine UltraRealization.TamePair.recovers ?_ ?_ (UltraRealization.canonical_full _)
  · have ctr (s) : (R U G a).Controls (fun i => side ((G i).d a) s) 0 (fun i => (G i).o a) := by
      refine ⟨C,0,0,?_⟩
      filter_upwards [H] with i hi
      have sc : (R U G a).scale i = 1 := rfl
      simp only [UltraRealization.value,sc,one_pow,one_mul,Pi.zero_apply,sub_zero,add_zero]
      refine ⟨?_,(hi.zero ..).ge, fun _ hx => hi.upper _ _ hx⟩
      cases s
      · exact (hi.mem _).1
      · exact (hi.mem _).2
    exact ⟨_, sees_o U G a,ctr false,ctr true⟩
  · refine ⟨0,?_⟩
    filter_upwards [H] with i hi
    exact ⟨0,DegreePair.reserve_zero.mp (hi.reserve _),(mul_zero _).le⟩

lemma seed {n : ℝ} (hn : ∀ᶠ i in U.f, (G i).n = n) : (seedling U G n).Seed where
  dense a := (D U G a).dense_onCore
  n_eq := hn
  recover a := by
    have hr : (D U G a).HasReserve 0 :=
      (recover a H).hasReserve (χ := fun _ => 0) (by simp) (H.mono fun _ hi => hi.reserve a)
    exact (recover a H).restrict hr.exactOn_core
  origin a := sees_o U G a
  full a u K hu := by
    obtain ⟨y,hy⟩ : ∃ y, (R U G a).Realizes u y := by
      refine ⟨_,(UltraRealization.canonical_realizes _).mpr
        (UltraLimit.represents_mk u ⟨K, ?_⟩)⟩
      filter_upwards [hu] with i hi
      change (1:ℝ)*_ ≤ _
      rw [one_mul]
      exact hi.2.1
    have sc i : (R U G a).scale i = 1 := rfl
    have ez := tendsto_const_nhds (x := -K) (f := U.f)
    have ym : y ∈ (D U G a).dom := by
      refine ⟨((recover a H).h.upper hy ez ?_).1, ((recover a H).v.upper hy ez ?_).1⟩
      · filter_upwards [hu] with i hi
        simpa [UltraRealization.value,sc,hi.1.1,side] using hi.2.2 false
      · filter_upwards [hu] with i hi
        simpa [UltraRealization.value,sc,hi.1.2,side] using hi.2.2 true
    exact ⟨⟨y,(D U G a).subset_core ym⟩,hy⟩

end Crown.Build

public theorem crownTheory : CrownTheory where
  grows _ _ _ _ _ h :=
    (Crown.Build.seed (h.mono fun _ e => e.2.1) (h.mono fun _ e => e.2.2)).grow
      (h.mono fun _ e => e.1) (h.mono fun _ e => e.2.1)
  warms valid := valid.warms

end OAI.NumberTheory.Langlands.BlochKato.SR
