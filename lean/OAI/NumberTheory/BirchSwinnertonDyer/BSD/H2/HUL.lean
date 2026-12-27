module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.SystemUL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade

/-!
# Ultralimits with height

Extension of all finite limiting bounds by maximality. No assertion
that an arbitrary height is continuous in the limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory _root_.Filter Filter Topology
namespace BSD.H2
open CAT Raw

variable {I : Type} [Nonempty I] {P : Places} {G : I → Rig}
  {A B : piRig G} {l : Ultrafilter I}

namespace Raw

/-- Evaluating a fixed test in the varying systems. -/
theorem sits_test {X : ∀ i, Raw (G i)} {p : (piAmbient l X).Region} (m : Test A) :
    Sits (m.eval p.raw) (fun i => (m.map (piEval G i)).eval (X i)) := by
  induction m with
  | zero => exact sits_zero
  | shift _ _ h => exact h.shift _
  | act _ _ h => exact h.act _
  | blk _ _ _ h k => exact h.blk k _
  | ten _ _ h k => exact (h.ten k).congr (.of_forall fun i => ((X i).act_refl _).symm)

namespace Sits

variable {S : ∀ i, System P (G i)}
  {a b : (System.ul l S).gen.pt A} {x y}
  (h : Sits a x)
include h

theorem J_lim {v} {c : ((System.ul l S).loc v).pt A} {z} (k : Sits c z) :
    Tendsto (fun i => ((S i).solar _ v).J (x i) (z i)) l
      (𝓝 (((System.ul l S).solar A v).J a c)) := by
  refine tendsto_order.mpr ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have e := mt (((System.ul l S).solar A v).J_le a c (dist 0 c ^ 2 / 2)) hu.not_ge
    push Not at e
    obtain ⟨t, ht, e⟩ := e
    filter_upwards [((tendsto_const_nhds.add (((sits_zero.dist_lim k).pow 2).div_const 2)).eventually_lt
      (((h.scale t).R v).pair_lim k) e)] with i hi
    exact lt_of_mul_lt_mul_left
      (lt_of_add_lt_add_right (hi.trans_le (((S i).solar _ v).pair_le_J ht (x i) (z i)))) ht
  · have e := mt (((System.ul l S).solar A v).le_J a c 0) hu.not_ge
    push Not at e
    obtain ⟨t, ht, e⟩ := e
    rw [add_zero] at e
    filter_upwards [(((h.scale t).R v).pair_lim k).eventually (gt_mem_nhds e)] with i hi
    exact lt_of_mul_lt_mul_left
      ((((S i).solar _ v).J_le_pair ht (x i) (z i)).trans_lt hi) ht

theorem defect_lim (k : Sits b y) (v) :
    Tendsto (fun i => ((S i).solar _ v).defect (x i) (y i)) l
      (𝓝 (((System.ul l S).solar A v).defect a b)) :=
  (h.J_lim (k.R v)).sub (h.pair_lim k)

theorem Q_lim (k : Sits b y) (u) :
    Tendsto (fun i => (S i).Q u (x i) (y i)) l (𝓝 ((System.ul l S).Q u a b)) :=
  tendsto_finsetSum _ fun v _ => (h.defect_lim k v).const_mul _

theorem Jsum_lim (u) {d : ∀ v, ((System.ul l S).loc v).pt A}
    {z : ∀ i v, ((S i).loc v).pt (A i)} (k : ∀ v, Sits (d v) (fun i => z i v)) :
    Tendsto (fun i => Jsum P.weight ((S i).solar _) u (z i) (x i)) l
      (𝓝 (Jsum P.weight ((System.ul l S).solar A) u d a)) :=
  tendsto_finsetSum _ fun v _ => (h.J_lim (k v)).const_mul _

end Sits
end Raw

namespace HSystem

namespace ul

abbrev sys (l : Ultrafilter I) (T : ∀ i, HSystem P (G i)) :=
  System.ul l (fun i => (T i).toSystem)

variable {T : ∀ i, HSystem P (G i)}

def bounds (a : (sys l T).gen.pt A) (r : ℝ) : Prop :=
  ∃ x, Sits a x ∧ ∀ᶠ i in (l : Filter I), (T i).h (x i) ≤ ↑r

theorem feasible : (sys l T).Admissible bounds where
  test m := ⟨_, sits_test m, .of_forall fun i => by simp⟩
  ten ha hb := by
    obtain ⟨_, h, h'⟩ := ha
    obtain ⟨_, k, k'⟩ := hb
    refine ⟨_, h.ten k, ?_⟩
    filter_upwards [h', k'] with i hi ki
    rw [h_ten, WithTop.coe_add]
    exact add_le_add hi ki
  bound ha u m := by
    obtain ⟨_, h, h'⟩ := ha
    apply le_of_tendsto (h.Q_lim (sits_test m) u)
    exact h'.mono fun i hi => (T i).admissible.bound hi _ _

theorem exists_maximal (l : Ultrafilter I) (T : ∀ i, HSystem P (G i)) :
    ∃ h, (sys l T).Maximal h ∧
      ∀ {A} {a : (sys l T).gen.pt A} {r : ℝ}, bounds a r → h a ≤ ↑r :=
  feasible.exists_maximal

end ul

/-- Metric UL equipped with any maximal height accepting limiting upper bounds. -/
abbrev ul (l : Ultrafilter I) (T : ∀ i, HSystem P (G i)) : HSystem P (piRig G) where
  toSystem := ul.sys l T
  h := (ul.exists_maximal l T).choose
  maximal := (ul.exists_maximal l T).choose_spec.1

theorem obeys_ul {T : ∀ i, HSystem P (G i)} {L : Law}
    (h : ∀ᶠ i in (l : Filter I), (T i).gen.Obeys L) : (ul l T).gen.Obeys L :=
  System.obeys_ul h

end HSystem

namespace Raw.Sits

variable {T : ∀ i, HSystem P (G i)}
  {a : (HSystem.ul l T).gen.pt A} {x} (h : Sits a x)

include h

theorem h_le {r : WithTop ℝ}
    (k : ∀ᶠ i in (l : Filter I), (T i).h (x i) ≤ r) :
    (HSystem.ul l T).h a ≤ r := by
  cases r
  · exact le_top
  · exact (HSystem.ul.exists_maximal l T).choose_spec.2 ⟨_, h, k⟩

theorem h_lower {r : WithTop ℝ}
    (k : r < (HSystem.ul l T).h a) :
    ∀ᶠ i in (l : Filter I), r < (T i).h (x i) := by
  apply Ultrafilter.frequently_iff_eventually.mp
  intro e
  exact k.not_ge (h.h_le (e.mono fun _ => not_lt.mp))

theorem h_le_of_tendsto {z : I → WithTop ℝ} {r}
    (k : Tendsto z l (𝓝 r)) (g : ∀ᶠ i in (l : Filter I), (T i).h (x i) ≤ z i) :
    (HSystem.ul l T).h a ≤ r :=
  Cost.lower fun _ hk => ge_of_tendsto k
    (((h.h_lower hk).and g).mono fun _ p => p.1.le.trans p.2)

/-- The sequence of costs converges to some upper bound on cost. -/
theorem h_lim :
    ∃ r, (HSystem.ul l T).h a ≤ r ∧ Tendsto (fun i => (T i).h (x i)) l (𝓝 r) := by
  obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := 0) (b := ⊤)) (l.map (fun i => (T i).h (x i)))
    (le_principal_iff.mpr (show ∀ᶠ i in (l : Filter I), (T i).h (x i) ∈ Set.Icc 0 ⊤ from
      .of_forall fun i => ⟨(T i).h_nonneg _, le_top⟩))
  exact ⟨r, h.h_le_of_tendsto (z := fun i => (T i).h (x i)) hr (.of_forall fun _ => le_rfl), hr⟩

theorem aug_lim (u)
    {d : ∀ v, ((HSystem.ul l T).loc v).pt A}
    {z : ∀ i v, ((T i).loc v).pt (A i)} (k : ∀ v, Sits (d v) (fun i => z i v)) :
    ∃ r, aug P.weight ((HSystem.ul l T).solar A) (HSystem.ul l T).h u d a ≤ r ∧
      Tendsto (fun i => aug P.weight ((T i).solar _) (T i).h u (z i) (x i)) l (𝓝 r) := by
  obtain ⟨_, hr, lim⟩ := h.h_lim
  exact ⟨_, add_le_add_left hr _,
    lim.add ((WithTop.continuous_coe.tendsto _).comp (h.Jsum_lim u k).neg)⟩

end Raw.Sits

/-! ## Embedding a fixed system -/

variable {H : Rig} {D E : H} {c : ℝ}

namespace Raw

variable (l) {Y : Raw H} {X : ∀ i, Raw (G i)}
  {F : ∀ i, H ⥤ G i} [∀ i, (F i).Additive] [∀ i, (F i).Braided]
  (hc : ∀ i D, cnt ((F i).obj D) = cnt D)
  (f : ∀ i, Y.Embedding (X i) (F i) c)

/-- Lift a family of embeddings to any region containing the image. -/
def Lands (p : (piAmbient l X).Region) : Prop :=
  ∀ {D} (x : Y.pt D), piMk l X (A := (piLift F hc).obj D) (fun i => (f i).map x) ∈ p.set _

variable {p : (piAmbient l X).Region}

def land (k : Lands l hc f p) (x : Y.pt D) : p.raw.pt ((piLift F hc).obj D) :=
  ⟨_, k x⟩

variable {l hc f}

theorem sits_land (k : Lands l hc f p) (x : Y.pt D) :
    Sits (land l hc f k x) (fun i => (f i).map x) :=
  sits_mk ⟨c * dist 0 x, .of_forall fun i =>
    (dist_comm ..).trans_le ((f i).norm_map x).le⟩ _

def landEmb (k : Lands l hc f p) : Y.Embedding p.raw (piLift F hc) c where
  pos := (f (Classical.arbitrary _)).pos
  map := land l hc f k
  dist_map x y := tendsto_nhds_unique_of_eventuallyEq
    ((sits_land k x).dist_lim (sits_land k y)) tendsto_const_nhds
    (.of_forall fun i => (f i).dist_map x y)
  map_zero D := (sits_land k 0).eq sits_zero (.of_forall fun i => (f i).map_zero D)
  map_sup x y := (sits_land k _).eq ((sits_land k x).sup (sits_land k y))
    (.of_forall fun i => (f i).map_sup x y)
  map_inf x y := (sits_land k _).eq ((sits_land k x).inf (sits_land k y))
    (.of_forall fun i => (f i).map_inf x y)
  map_shift t x := (sits_land k _).eq ((sits_land k x).shift _)
    (.of_forall fun i => (f i).map_shift t x)
  map_act e x := (sits_land k _).eq ((sits_land k x).act _)
    (.of_forall fun i => (f i).map_act e x)
  map_ten x y := (sits_land k _).eq (((sits_land k x).ten (sits_land k y)).act _)
    (.of_forall fun i => (f i).map_ten x y)
  map_blk s x y := (sits_land k _).eq ((sits_land k x).blk (sits_land k y) _)
    (.of_forall fun i => (f i).map_blk s x y)

variable (l hc f)

theorem lands_univ : Lands l hc f (univRegion _) := fun _ => trivial

theorem lands_tight [Y.AllTight] : Lands l hc f (tightRegion _) := by
  intro D x
  let g := landEmb (lands_univ l hc f)
  have h := (g.near_map 0 x).mpr (near _ _)
  rw [g.map_zero] at h
  have h' := (Region.near_val 0 (g.map x)).mpr h
  exact h'

theorem sits_landEmb {p : (piAmbient l X).Region} (k : Lands l hc f p) (x : Y.pt D) :
    Sits ((landEmb k).map x) (fun i => (f i).map x) := sits_land k x

end Raw

namespace System

variable (l) {T : System P H} {S : ∀ i, System P (G i)}
  (f : ∀ i, T.Embedding (S i) c)

abbrev ulEmb : T.Embedding (ul l S) c where
  F := piLift (fun i => (f i).F) (fun i => (f i).cnt_obj)
  cnt_obj D := cnt_piObj _ _ (fun i => (f i).cnt_obj D)
  gen := landEmb (lands_tight l _ (fun i => (f i).gen))
  loc v := landEmb (lands_univ l _ (fun i => (f i).loc v))
  map_R v _ x := (sits_landEmb l _ _ _ (T.R v x)).eq
    ((sits_landEmb l _ _ _ x).R v) (.of_forall fun i => (f i).map_R v x)

theorem sits_gen (x : T.gen.pt D) :
    Sits ((ulEmb l f).gen.map x) (fun i => (f i).gen.map x) :=
  sits_landEmb l _ _ (lands_tight l _ _) x

theorem sits_loc (v) (x : (T.loc v).pt D) :
    Sits (((ulEmb l f).loc v).map x) (fun i => ((f i).loc v).map x) :=
  sits_landEmb l _ _ (lands_univ l _ _) x

end System

namespace HSystem

variable (l) {T : HSystem P H} {S : ∀ i, HSystem P (G i)}
  (f : ∀ i, T.Embedding (S i) c)

abbrev ulEmb : T.Embedding (ul l S) c where
  toEmbedding := System.ulEmb l (fun i => (f i).toEmbedding)
  h_le x := (System.sits_gen l (fun i => (f i).toEmbedding) x).h_le
    (.of_forall fun i => (f i).h_le x)

theorem sits_gen (x : T.gen.pt D) :
    Sits ((ulEmb l f).gen.map x) (fun i => (f i).gen.map x) :=
  System.sits_gen l (fun i => (f i).toEmbedding) x

theorem sits_loc (v) (x : (T.loc v).pt D) :
    Sits (((ulEmb l f).loc v).map x) (fun i => ((f i).loc v).map x) :=
  System.sits_loc l (fun i => (f i).toEmbedding) v x

/-- Diagonal embedding in a constant ultrapower. -/
abbrev ulDiag (T : HSystem P H) : T.Embedding (ul l (fun _ => T)) 1 :=
  ulEmb l (fun _ => .refl T)

theorem sits_diag_gen (x : T.gen.pt D) :
    Sits ((ulDiag l T).gen.map x) (fun _ => x) :=
  sits_gen l (fun _ => .refl T) x

theorem sits_diag_loc (v) (x : (T.loc v).pt D) :
    Sits (((ulDiag l T).loc v).map x) (fun _ => x) :=
  sits_loc l (fun _ => .refl T) v x

end HSystem
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
