module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Branch

/-!
# Mud: the kernel of restriction to a cut

All edges in the hall preserve these kernels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


def mud (i : V.Box) (c : Paint K) : AddSubgroup i.obj :=
  ((W.F i.n).cut i.s c i.d).f.ker.toAddSubgroup

private lemma mud_eq (i : V.Box) (c : Paint K) (x : i.obj) :
    x ∈ mud i c ↔ ((W.F i.n).cut i.s c i.d).f x = 0 :=
  Iff.rfl

private lemma mud_test (i : V.Box) (c : Paint K) (x : i.obj)
    (r) (k : (W.F i.n).To i.s i.d r i.d)
    (h : (W.F i.n).den (insert c i.s) i.d = (W.F i.n).den r i.d) :
    x ∈ mud i c ↔ k.map.f x = 0 := by
  obtain ⟨x,rfl⟩ := (W.F i.n).rf_surj _ _ x
  rw [mud_eq,Fabric.cut_rf,k.map_rf,Fabric.rf_zero,Fabric.rf_zero,h]

lemma mud_zero {i : V.Box} {c : Paint K} (hc : (W.F i.n).Guard i.s c)
    {x : i.obj} (hx : x ∈ mud i c) : x = 0 := by
  have h := (mud_test i c x i.s (.refl ..) (by
    rw [Fabric.den_insert _ hc.nonneg,sup_eq_right]
    simpa using hc.le (i.d-c))).mp hx
  rwa [Fabric.To.map_self] at h

variable {g}

lemma edge_mud {i j : V.Box} {f : i.obj →+ j.obj} (hf : g.Edge f)
    {c : Paint K} (hc : 0 ≤ c) {x : i.obj} (hx : x ∈ mud i c) :
    f x ∈ mud j c := by
  cases hf with
  | loop hu i =>
    let v := Set.subset_insert c i.s
    let A := W.F i.n
    have more : V.Over i.n (insert c i.s) i.d := by
      obtain ⟨t,ht,h⟩ := i.over.left
      obtain ⟨r,hr,g⟩ := i.over.right
      exact ⟨(A.covers_subset v).guard i.over.guard,
        ⟨t,ht,h.trans (A.den_subset v _)⟩,
        r,hr,g.trans (A.den_subset v _)⟩
    have k := hu.natural (Straight.move i.over more le_rfl (A.to_res v i.d)) x
    rw [mud_eq] at hx ⊢
    exact k.trans ((congrArg _ hx).trans (map_zero _))
  | step h =>
    cases h with
    | @move n s d s' d' _ _ le k =>
      have u : (W.F n).To (insert c s) d (insert c s') d' := by
        refine ⟨k.w, ?_⟩
        rw [Fabric.den_insert _ hc,Fabric.den_insert _ hc]
        exact sup_le_sup ((W.F n).mono (sub_le_sub le le_rfl)) k.den
      rw [mud_eq] at hx ⊢
      exact (k.diamond ((W.F _).to_res (Set.subset_insert ..) _)
        ((W.F _).to_res (Set.subset_insert ..) _) u x).trans
        ((congrArg _ hx).trans (map_zero _))
    | @down n m s d _ _ le =>
      rw [mud_eq] at hx ⊢
      exact ((W.goes le).map_cut s c d x).symm.trans
        ((congrArg _ hx).trans (map_zero _))

variable (g)

lemma mud_sprout (F : GField) (σ : F.G) (n d) {t} (ht : 0 ≤ t)
    (x : (g.X.win n d ht).obj) :
    x ∈ mud (g.X.win n d ht) (V.pc F σ) ↔ (g.sprout F σ n t d).map.f x = 0 := by
  apply mud_test
  change (W.F n).den {V.pc F σ,V.tx t,V.cut} d = (W.F n).den _ d
  have nn := map_nonneg V.tx ht
  rw [Set.insert_comm,Fabric.den_insert _ nn,Fabric.den_insert _ nn,
    Fabric.den_insert _ (g.pc_nonneg ..), Fabric.den_singleton _ (g.pc_nonneg ..)]
  congr 1
  apply sup_eq_left.mpr
  rw [← Fabric.den_singleton _ (g.pc_nonneg ..)]
  exact V.piece_cover g.nn F σ n d

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
