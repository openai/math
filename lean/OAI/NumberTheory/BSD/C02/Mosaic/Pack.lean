module

public import OAI.NumberTheory.BSD.C02.Mosaic.Projection

/-!
# Direct sums of mixed points

Along any cover diagram of shapes we can pack points into a point
(encoding their direct sum). This just amounts to using a single chart:
concatenate the charts for all inputs. It generalizes the chart assembly
map itself, letting us use points rather than underlying row elements.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Shape
variable {F : Frame} {x y : Shape F}
variable {ι : Type} {a : ι → Shape F} {d : ∀ i, Inc (a i) x}

namespace Shape.Cover

theorem nonempty (hd : Cover d) : Nonempty ι := by
  obtain ⟨i,_⟩ := hd.cover Classical.ofNonempty
  exact ⟨i⟩

theorem sigma {κ : ι → Type} {b : ∀ i, κ i → Shape F}
    {e : ∀ i j, Inc (b i j) (a i)} (hd : Cover d) (he : ∀ i, Cover (e i)) :
    Cover (fun p : Sigma κ => (e p.1 p.2).trans (d p.1)) where
  disj := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ ne k l eq
    by_cases hii : i = i'
    · cases hii
      exact (he i).disj j j' (fun h => ne (by cases h; rfl)) k l ((d i).idx.injective eq)
    · exact hd.disj i i' hii _ _ eq
  cover k := by
    obtain ⟨i,l,rfl⟩ := hd.cover k
    obtain ⟨j,m,rfl⟩ := (he i).cover l
    exact ⟨⟨i,j⟩,m,rfl⟩

theorem pair {b : ι → Shape F} {e : ∀ i, Inc (b i) y}
    (hd : Cover d) (he : Cover e) :
    Cover (fun i => (d i).sum (e i)) where
  disj i j ne k l eq := by
    cases k <;> cases l
    · exact hd.disj i j ne _ _ (Sum.inl.inj eq)
    · cases eq
    · cases eq
    · exact he.disj i j ne _ _ (Sum.inr.inj eq)
  cover k := by
    cases k with
    | inl k => obtain ⟨i,j,rfl⟩ := hd.cover k; exact ⟨i,.inl j,rfl⟩
    | inr k => obtain ⟨i,j,rfl⟩ := he.cover k; exact ⟨i,.inr j,rfl⟩

end Shape.Cover

theorem Assign.run_pr_sum (A : Assign F) {z w : Shape F}
    (e : Inc x z) (f : Inc y w) (s) :
    A.run (e.sum f).pr s = A.pair (A.run e.pr (A.fst s)) (A.run f.pr (A.snd s)) := by
  apply A.pair_ext
  · rw [A.fst_pair]
    simp only [Assign.fst, ← A.run_seq, ← Inc.pr_trans, Inc.inl_sum]
  · rw [A.snd_pair]
    simp only [Assign.snd, ← A.run_seq, ← Inc.pr_trans, Inc.inr_sum]

variable [Fintype ι]

def Chart.flatten (hd : Cover d) (C : ∀ i, Chart (a i)) : Chart x where
  R := letI := (hd.sigma (fun i => (C i).cover)).nonempty; .of (Σ i, (C i).R)
  atom i := (C i.1).atom i.2
  J i := (C i.1).J i.2
  e i := ((C i.1).e i.2).trans (d _)
  cover := hd.sigma (fun i => (C i).cover)

namespace Tiles
variable (T : Tiles F)

def pack (hd : Cover d) (p : ∀ i, T.Pt (a i)) : T.Pt x :=
  T.join (Chart.flatten hd (fun _ => .base _)) (fun i => (p i.1).view i.2)

set_option backward.isDefEq.respectTransparency false in
theorem mem_pack (hd : Cover d) (p : ∀ i, T.Pt (a i)) (w) :
    w ∈ T.enc (T.pack hd p) ↔ ∀ i, T.A.run (d i).pr w ∈ T.enc (p i) := by
  rw [pack, T.mem_join]
  erw [Sigma.forall]
  simp only [Chart.flatten, Inc.pr_trans]
  refine forall_congr' fun i => ?_
  rw [enc,T.mem_space]
  refine forall_congr' fun j => ?_
  rw [← Assign.run_seq]

theorem enc_pack (hd : Cover d) (p : ∀ i, T.Pt (a i)) :
    T.enc (T.pack hd p) = T.A.blocks hd (fun i => T.enc (p i)) := by
  ext
  rw [T.mem_pack, Assign.mem_blocks]

theorem pack_single (C : Chart x) (p : T.View C) :
    T.pack C.cover (fun i => T.single (p i)) = T.join C p := by
  apply T.enc_injective
  ext
  simp [T.mem_pack, T.mem_join]

theorem pack_surjective {C : Chart x} (hc : C.Maximal) :
    Function.Surjective (T.pack C.cover) := by
  intro p
  obtain ⟨u,rfl⟩ := T.join_surjective hc p
  exact ⟨_, T.pack_single C u⟩

@[simp] theorem pack_le (hd : Cover d) (p q : ∀ i, T.Pt (a i)) :
    T.pack hd p ≤ T.pack hd q ↔ p ≤ q := by
  rw [← T.enc_le, T.enc_pack,T.enc_pack,Assign.blocks_le]
  exact forall_congr' fun i => T.enc_le ..

theorem pack_injective (hd : Cover d) : Function.Injective (T.pack hd) := by
  intro p q h
  simpa only [le_antisymm_iff, pack_le] using h

def packIso {C : Chart x} (hc : C.Maximal) : (∀ i, T.Pt (C.row i)) ≃o T.Pt x where
  __ := Equiv.ofBijective _ ⟨T.pack_injective _, T.pack_surjective hc⟩
  map_rel_iff' := T.pack_le ..

theorem packIso_apply {C : Chart x} (hc : C.Maximal) (p) :
    T.packIso hc p = T.pack C.cover p := rfl

theorem pack_inf (hd : Cover d) (p q : ∀ i, T.Pt (a i)) :
    T.pack hd (fun i => p i ⊓ q i) = T.pack hd p ⊓ T.pack hd q := by
  rw [← T.enc_eq, T.enc_inf, T.enc_pack, T.enc_pack, T.enc_pack, ← Assign.blocks_inf]
  exact congrArg _ (funext fun i => T.enc_inf ..)

theorem pack_sup (hd : Cover d) (p q : ∀ i, T.Pt (a i)) :
    T.pack hd (fun i => p i ⊔ q i) = T.pack hd p ⊔ T.pack hd q := by
  rw [← T.enc_eq, T.enc_sup, T.enc_pack, T.enc_pack, T.enc_pack, ← Assign.blocks_sup]
  exact congrArg _ (funext fun i => T.enc_sup ..)

@[simp] theorem pack_bot [T.Bounds] (hd : Cover d) : T.pack hd (fun _ => ⊥) = ⊥ := by
  rw [← T.enc_eq, T.enc_pack]
  simp

@[simp] theorem pack_top [T.Bounds] (hd : Cover d) : T.pack hd (fun _ => ⊤) = ⊤ := by
  rw [← T.enc_eq, T.enc_pack]
  simp


variable {T} in
theorem Map.pack {S : Tiles F} (f : S.Map T) (hd : Cover d) (p : ∀ i, S.Pt (a i)) :
    f.app (S.pack hd p) = T.pack hd (fun i => f.app (p i)) := f.join _ _

variable {T} in
set_option backward.isDefEq.respectTransparency false in
theorem Measure.pack {R : Type*} [AddCommMonoid R] [IsAddTorsionFree R]
    (m : T.Measure R) (hd : Cover d) (p : ∀ i, T.Pt (a i)) :
    m.val (T.pack hd p) = ∑ i, m.val (p i) := by
  rw [Tiles.pack, m.join]
  erw [Fintype.sum_sigma]
  rfl

open HeckeWeil.AR

theorem len_pack [T.Volume] (hd : Cover d) (p : ∀ i, T.Pt (a i)) :
    len (T.pack hd p) = ∑ i, len (p i) := Volume.vol.pack ..

theorem pair_pack {b : ι → Shape F} {e : ∀ i, Inc (b i) y}
    (hd : Cover d) (he : Cover e) (p : ∀ i, T.Pt (a i)) (q : ∀ i, T.Pt (b i)) :
    T.pair (T.pack hd p) (T.pack he q) = T.pack (hd.pair he) (fun i => T.pair (p i) (q i)) := by
  apply T.enc_injective
  ext s
  rw [T.enc_pair, Assign.mem_prod]
  simp only [T.mem_pack, T.enc_pair, Assign.run_pr_sum, Assign.pair_mem_prod, forall_and]

theorem box_pack [T.Tensor] (C : Chart x) (D : Chart y)
    (p : ∀ i, T.Pt (C.row i)) (q : ∀ i, T.Pt (D.row i)) :
    T.box (T.pack C.cover p) (T.pack D.cover q) =
    T.pack (C.cover.box D.cover) (fun i => T.box (p i.1) (q i.2)) := by
  choose u hu using fun i => T.single_surjective (p i)
  choose v hv using fun i => T.single_surjective (q i)
  rw [← funext hu, ← funext hv,T.pack_single,T.pack_single,T.box_join, ← T.pack_single]
  exact congrArg _ (funext fun i => (T.box_single _ _).symm)

variable [T.Bounds] [T.Mixing]

def diag (x : Shape F) : T.Pt (x.sum x) := T.graph (identity x) ⊤

theorem pair_diag (s t) :
    T.A.pair s t ∈ T.enc (T.diag x) ↔ s=t := by simp [diag,T.pair_graph]

theorem mem_diag (w) :
    w ∈ T.enc (T.diag x) ↔ T.A.fst w = T.A.snd w := by simp [diag,T.mem_graph]

theorem diag_pack (hd : Cover d) :
    T.diag x = T.pack (hd.pair hd) (fun i => T.diag (a i)) := by
  apply T.enc_injective
  ext w
  rw [T.mem_diag,T.mem_pack]
  simp only [Assign.run_pr_sum,T.pair_diag]
  exact ⟨fun h i => by rw [h], T.A.space_ext hd⟩

theorem move_diag {e : Inc x y} (he : e.Onto) :
    T.move (.sum (.id x) he) (T.diag x) = T.graph e.hom ⊤ := by
  apply T.enc_injective
  ext w
  rw [T.mem_move,Assign.run_pr_sum,T.pair_diag,Inc.pr_id,Assign.run_id,T.mem_graph,
    T.enc_top,eq_true Submodule.mem_top, true_and]
  constructor
  · intro h; rw [h,T.A.run_pr_hom he]
  · intro h; rw [← h,T.A.run_hom_pr]

variable [T.Projective]

theorem le_pack (hd : Cover d) (p : ∀ i, T.Pt (a i)) (q : T.Pt x) :
    q ≤ T.pack hd p ↔ ∀ i, q ≤ T.pull (d i).pr (p i) := by
  simp only [← T.enc_le, SetLike.le_def, T.mem_pack,T.enc_pull,Submodule.mem_comap]
  exact ⟨fun h i _ hq => h hq i, fun h _ hq i => h i hq⟩

end Tiles
open HeckeWeil.AR Shape Filter

namespace Tiles
variable {F : Frame} (T : Tiles F) [T.Volume] {x : Shape F}

instance : MetricSpace (T.Pt x) := rankMetric _

theorem dist_pt (p q : T.Pt x) : dist p q = d1 p q := rfl

variable {ι : Type} [Fintype ι] {a : ι → Shape F} {d : ∀ i, Inc (a i) x}

theorem dist_pack (hd : Cover d) (p q : ∀ i, T.Pt (a i)) :
    dist (T.pack hd p) (T.pack hd q) = ∑ i, dist (p i) (q i) := by
  simp only [T.dist_pt,d1,gap,← T.pack_inf,T.len_pack,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem lipschitz_pack (hd : Cover d) :
    LipschitzWith (Fintype.card ι) (T.pack hd) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [T.dist_pack]
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => dist_le_pi_dist p q i)

theorem dist_le_pack (hd : Cover d) (p q : ∀ i, T.Pt (a i)) :
    dist p q ≤ dist (T.pack hd p) (T.pack hd q) := by
  rw [dist_pi_le_iff dist_nonneg,T.dist_pack]
  intro i
  exact Finset.single_le_sum (f:=fun j => dist (p j) (q j)) (fun _ _ => dist_nonneg)
    (Finset.mem_univ i)

variable {C : Chart x}

theorem lipschitz_packIso_symm (hc : C.Maximal) :
    LipschitzWith 1 (T.packIso hc).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one,one_mul]
  have := T.dist_le_pack C.cover ((T.packIso hc).symm p) ((T.packIso hc).symm q)
  simpa only [← T.packIso_apply hc,OrderIso.apply_symm_apply] using this

def packUniform (hc : C.Maximal) : (∀ i, T.Pt (C.row i)) ≃ᵤ T.Pt x where
  __ := (T.packIso hc).toEquiv
  uniformContinuous_toFun := (T.lipschitz_pack _).uniformContinuous
  uniformContinuous_invFun := (T.lipschitz_packIso_symm hc).uniformContinuous

class Complete (T : Tiles F) [T.Volume] : Prop where
  array (a : Atom F) (I : Slots) : CompleteSpace (T.Pt (array I a))

instance [T.Complete] : CompleteSpace (T.Pt x) := by
  have hk (i) : CompleteSpace (T.Pt ((Chart.base x).row i)) := Complete.array ..
  exact (T.packUniform (Chart.base_maximal x)).completeSpace_iff.mp inferInstance

instance [T.Complete] [T.Bounds] [T.Standard] : RankLat (T.Pt x) :=
  RankLat.of _ T.len_bot T.dist_pt

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
