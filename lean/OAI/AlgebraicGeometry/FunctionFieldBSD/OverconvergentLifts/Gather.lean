module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Array
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Disk
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Lift

/-!
# Gathering all depths simultaneously
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {I A B : Type} [CommRing A] [CommRing B]

lemma matches_product {S : Scheme.{0}} [S.IsSeparated] {G : AGp S} [Smooth G.alg.π]
    [IsLocalRing B] (f : I → A →+* B) (joint : Joint f)
    (surj : ∀ z : I → B, ∃ a, ∀ i, f i a = z i)
    {s : S.pt A} {s' : S.pt B} (c : ∀ i, s.map (f i) = s')
    {w : A} {v : I → B} (e : ∀ i, f i w = v i) (hv : ∀ i, ¬ IsUnit (v i))
    (x : I → G.pt s') (hx : ∀ i, ∃ t, Matches (v i) (x i) t) :
    ∃ a t, Matches w a t ∧ ∀ i, G.map _ (c i) a = x i := by
  choose τ y hy _ using hx
  let g i := Pair.map _ (e i)
  have joint' : Joint g := fun _ _ h => QuadraticAlgebra.ext
    (joint _ _ (fun i => congrArg QuadraticAlgebra.re (h i)))
    (joint _ _ (fun i => congrArg QuadraticAlgebra.im (h i)))
  have inst i := Pair.isLocalRing (hv i)
  have supp i : (y i).val.support = (0 : G.pt s').val.support := by
    have := IsLocalHom.of_surjective _ (Pair.start_surj (v i))
    rw [← (hy i).start, AGp.val_map,Scheme.pt.support_map]
  have surj' (z : (i : I) → Pair (v i)) : ∃ a, ∀ i, g i a = z i := by
    obtain ⟨a,ha⟩ := surj (fun i => (z i).re)
    obtain ⟨b,hb⟩ := surj (fun i => (z i).im)
    exact ⟨⟨a,b⟩,fun i => QuadraticAlgebra.ext (ha i) (hb i)⟩
  obtain ⟨z,hz⟩ := joint'.glue_agp (fun i => interval_map _ (e i) (c i)) y supp (fun _ => surj' _)
  have start : G.map _ (interval_start s w) z = 0 := by
    apply joint.agp c
    intro i
    rw [map_zero, ← (hy i).start, ← hz,AGp.map_map,AGp.map_map]
    rfl
  obtain ⟨t,h⟩ := tan_cut_surj (s := s) w (AGp.Tan.mk (G.map _ (interval_tangent _ (cut_self w) rfl) z)
    (by rw [red_tangent,start,map_zero]))
  refine ⟨_,t,⟨z,⟨start,rfl⟩,Direction.of_cut (by rw [h]; rfl)⟩,fun i => ?_⟩
  rw [← (hy i).stop, ← hz,AGp.map_map,AGp.map_map]
  apply DFunLike.congr_fun
  exact AGp.map_congr (RingHom.ext (Pair.stop_map _ (e i))).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open La Depth

variable {p : ℕ} [Fact p.Prime] {I J : Type} {f : Family (Line.win p)}
attribute [local instance] Family.depth_sep

lemma gather (b : f.A.TanBasis J) (v : Bool) {c : ℕ}
    (gap : (f.grid b (geo p v)).Gap c) (d : I → ℕ) (hd : ∀ i, 2*c < d i)
    (x : I → f.A.atPt (geo p v).r) (hx : ∀ i, x i ∈ f.disk b (geo p v) c (d i + c)) :
    ∃ y : f.A.atPt (hall p v I).r, ∃ t, ∃ z : I → J → O (k p),
      Matches (invU _ (knob (k p) d)) y t ∧
      (∀ i, f.A.map _ (maps_hall p v i).pt y = x i) ∧
      (∀ i j, Lmap (ev i) (b.coord _ t j) = invU _ (u (k p)^c * z i j)) ∧
      (∀ i, f.Signal b (geo p v) c (d i+c) (x i) (Grid.residue (z i))) := by
  choose y hy he using hx
  have hw i : ¬ IsUnit (u (k p) ^ (d i + c - c)) := by
    apply pow_small
    have := hd i; omega
  have hm i : ∃ t, Matches (u (k p) ^ (d i + c - c)) (y i) t := by
    obtain ⟨_,t,ht,_⟩ := hy i; exact ⟨t,ht⟩
  have e i : PowerSeries.map (ev i) (knob (k p) d) = u (k p) ^ (d i + c - c) := by simp
  obtain ⟨a,t,m,h⟩ := matches_product _ jointO (fun z => ⟨pack z,map_pack z⟩)
    (fun i => (maps_hall p v i).s) e hw y hm
  have mm i := m.map _ (e i) (maps_hall p v i).s
  choose z hz using fun i => Grid.mem_lattice.mp
    ((gap.mem_iff (by have := hd i; omega) (mm i)).mp (by rw [h]; exact hy i))
  obtain ⟨t',m',ct⟩ := f.matches_along b _ rfl m
  refine ⟨_,_,z,m',?_,?_,?_⟩
  · intro i; rw [← f.along_map (maps_hall p v i),h,he]
  · intro i j
    rw [ct]
    exact (congrFun (f.coord_tanMap b (maps_hall p v i) t) j).symm.trans (hz i j)
  · intro i
    exact ⟨_,_,⟨_,mm i,hz i⟩,by rw [h,he],rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
