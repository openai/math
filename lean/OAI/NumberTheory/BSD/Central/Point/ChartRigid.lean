module
public import OAI.NumberTheory.BSD.C03.SyncChartOps

/-!
# Rigidity transfer criterion

The graph trick gives the following useful formulation of simultaneous
specialization. Given a specializing arrow f between bundles, and cuts U,V
on the source and target respectively, the following are equivalent:

* f(U) + V specializes as such.
* U ∩ preimage V specializes as such.
* The two cuts "graph of f restricted to U" and "vertical coordinate in V"
  are rigid (specialize with preserved sum/intersection).

This allows inheritance of image/preimage specialization results via
two-cut rigidity. See `OAI.NumberTheory.BSD.Central.Point.Transfer`.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.AC.SyncChart

open ShaFiniteness Stage Obj HeckeWeil.AR Function

variable {A : AC} {S : Stage} (Q : SyncChart A S)
    (B D : A.Bundle) {x y : S.Obj}
    (l : Q.F.Link B.obj x) (m : Q.F.Link D.obj y)

def Rigid (U V : B.Cut) : Prop :=
  Q.spec B U ⊔ Q.spec B V = Q.spec B (U ⊔ V)

theorem rigid_iff_sup' (U V : B.Cut) :
    Q.Rigid B U V ↔ Q.spec' B l (U ⊔ V) = Q.spec' B l U ⊔ Q.spec' B l V := by
  unfold Rigid spec'
  rw [← Hom.map_sup]
  have h := show LeftInverse _ _ from Hom.comap_map_of_injective ((Q.link B).change l).injective
  exact eq_comm.trans h.injective.eq_iff.symm

variable [Q.Good]

theorem rigid_iff_inf' (U V : B.Cut) :
    Q.Rigid B U V ↔ Q.spec' B l (U ⊓ V) = Q.spec' B l U ⊓ Q.spec' B l V := by
  have h := wt_mod (Q := Q) (Q.spec' B l U) (Q.spec' B l V)
  rw [wt_spec', wt_spec', ← mul_add, ← len_val, add_comm (len (U ⊓ V)),
      mul_add, ← Q.wt_spec' B l, ← Q.wt_spec' B l] at h
  have hm := Q.spec'_mono B l
  rw [Q.rigid_iff_sup' B l]
  constructor
  · intro hs
    apply Q.eq_of_wt B l (le_inf (hm inf_le_left) (hm inf_le_right))
    rw [hs] at h
    exact (add_left_cancel h).symm
  · intro hi
    symm
    apply Q.eq_of_wt B l (sup_le (hm le_sup_left) (hm le_sup_right))
    rw [hi] at h
    exact add_right_cancel h

theorem rigid_iff_inf (U V : B.Cut) :
    Q.Rigid B U V ↔ Q.spec B (U ⊓ V) = Q.spec B U ⊓ Q.spec B V := by
  simp only [Q.rigid_iff_inf' B (Q.link B), spec'_link]

private theorem snd_epi : Surjective (x.snd y) := fun b => ⟨(0,b), rfl⟩

theorem spec'_snd_comap (V : D.Cut) :
    Q.spec' (B ×ᵦ D) (l.prod m) ((B.fiber.snd D.fiber).comap V) =
      (x.snd y).comap (Q.spec' D m V) :=
  (Q.sync_snd B D l m).spec'_comap snd_epi snd_epi V

private theorem graphOn_sup (g : x ⟶ₒ y) (U : x.Cut) (V : y.Cut) :
    g.graphOn U ⊔ (x.snd y).comap V = (x.snd y).comap (g.map U ⊔ V) := by
  rw [sup_comm, ← Hom.comap_sup_map, Hom.snd_map_graphOn, sup_comm]

private theorem graphOn_inf (g : x ⟶ₒ y) (U : x.Cut) (V : y.Cut) :
    g.graphOn U ⊓ (x.snd y).comap V = g.graphOn (U ⊓ g.comap V) := by
  ext ⟨a,b⟩
  change ((a ∈ U ∧ g a = b) ∧ b ∈ V) ↔ (a ∈ U ∧ g a ∈ V) ∧ g a = b
  exact ⟨by rintro ⟨⟨ha, rfl⟩, hb⟩; exact ⟨⟨ha, hb⟩, rfl⟩,
         by rintro ⟨⟨ha, hb⟩, rfl⟩; exact ⟨⟨ha, rfl⟩, hb⟩⟩

variable {Q B D l m} {f : B.fiber ⟶ₒ D.fiber} {g : x ⟶ₒ y}

namespace Sync

theorem rigid_iff_spec'_map_sup (h : Q.Sync B D l m f g) (U : B.Cut) (V : D.Cut) :
    Q.Rigid (B ×ᵦ D) (f.graphOn U) ((B.fiber.snd D.fiber).comap V) ↔
      Q.spec' D m (f.map U ⊔ V) = g.map (Q.spec' B l U) ⊔ Q.spec' D m V := by
  rw [Q.rigid_iff_sup' _ (l.prod m), graphOn_sup,
    h.graphOn, spec'_snd_comap, spec'_snd_comap, graphOn_sup]
  have : LeftInverse (x.snd y).map (x.snd y).comap := Hom.map_comap_of_surjective snd_epi
  exact this.injective.eq_iff

theorem rigid_iff_spec'_inf_comap (h : Q.Sync B D l m f g) (U : B.Cut) (V : D.Cut) :
    Q.Rigid (B ×ᵦ D) (f.graphOn U) ((B.fiber.snd D.fiber).comap V) ↔
      Q.spec' B l (U ⊓ f.comap V) = Q.spec' B l U ⊓ g.comap (Q.spec' D m V) := by
  rw [Q.rigid_iff_inf' _ (l.prod m), graphOn_inf,
    h.graphOn, h.graphOn, spec'_snd_comap, graphOn_inf]
  have : LeftInverse (x.fst y).map g.graphOn := g.fst_map_graphOn
  exact this.injective.eq_iff

variable {g : Q.obj B ⟶ₒ Q.obj D}

theorem rigid_iff_spec_map_sup (h : Q.Sync B D (Q.link B) (Q.link D) f g)
    (U : B.Cut) (V : D.Cut) :
    Q.Rigid (B ×ᵦ D) (f.graphOn U) ((B.fiber.snd D.fiber).comap V) ↔
      Q.spec D (f.map U ⊔ V) = g.map (Q.spec B U) ⊔ Q.spec D V := by
  simpa only [spec'_link] using h.rigid_iff_spec'_map_sup U V

theorem rigid_iff_spec_inf_comap (h : Q.Sync B D (Q.link B) (Q.link D) f g)
    (U : B.Cut) (V : D.Cut) :
    Q.Rigid (B ×ᵦ D) (f.graphOn U) ((B.fiber.snd D.fiber).comap V) ↔
      Q.spec B (U ⊓ f.comap V) = Q.spec B U ⊓ g.comap (Q.spec D V) := by
  simpa only [spec'_link] using h.rigid_iff_spec'_inf_comap U V

end Sync

end OAI.NumberTheory.BSD.AC.SyncChart
