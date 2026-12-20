module

public import OAI.NumberTheory.EllipticRank.ANG.Haze
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Faces

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

variable {U V : Set (Space ι)}

/-- Finite-cut slab selection. -/
lemma or_inside (c : IsCell U) (F : Finset (Face ι)) (b : ℝ)
    (ne : 0 ∉ F) (ok : 0 ∈ U → b ≠ 0)
    (P : Set (Space ι) → Prop)
    (split : ∀ ⦃V x r⦄, V ⊆ U → IsCut V x r →
      P (V ∩ half x r) → P (V ∩ half (-x) (-r)) → P V)
    (outer : ∀ V, V ⊆ U → IsCell V →
      ∀ f ∈ F, (∀ q ∈ V, b < f (mom ι q)) → P V)
    (inner : ∀ V, V ⊆ U → IsCell V →
      (∀ q ∈ V, ∀ f ∈ F, f (mom ι q) < b) → P V) :
    P U := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty => exact inner U le_rfl c (by simp)
  | @insert f F n ih =>
    simp only [Finset.mem_insert,not_or] at ne
    have m : IsCut U (dual ι f) b := ⟨c,by simpa using (Ne.symm ne.1),ok⟩
    refine split le_rfl m ?_ ?_
    · refine ih m.left ne.2 (fun x => ok x.1)
        (fun _ _ _ s => split (s.trans Set.inter_subset_left))
        (fun _ s cv _ g => outer _ (s.trans Set.inter_subset_left) cv _ (Finset.mem_insert_of_mem g))
        (fun _ s cv h => inner _ (s.trans Set.inter_subset_left) cv (fun q mq g mg => ?_))
      rcases Finset.mem_insert.mp mg with e|mg
      · rw [e, ← dual_inner]; exact (s mq).2
      exact h _ mq _ mg
    · exact outer _ Set.inter_subset_left m.flip.left f (by simp) fun q h => by
        rw [← dual_inner]
        simpa only [mem_half,inner_neg_left,neg_lt_neg_iff] using h.2

lemma or_cone (c : IsCell U) (k : Sector ι) (away : 0 ∉ U)
    (P : Set (Space ι) → Prop)
    (split : ∀ ⦃V x r⦄, V ⊆ U → IsCut V x r →
      P (V ∩ half x r) → P (V ∩ half (-x) (-r)) → P V)
    (outer : ∀ V, V ⊆ U → IsCell V →
      ∀ f ∈ k.faces, (∀ q ∈ V, 0 < f (mom ι q)) → P V)
    (inner : ∀ V, V ⊆ U → IsCell V →
      (∀ q ∈ V, mom ι q ∈ interior k.cone) → P V) : P U :=
  or_inside c k.faces 0 k.zero_notMem_faces (fun h => False.elim (away h)) P split outer
    (fun V s c h => inner V s c fun q m => Sector.interior_cone_faces.mpr (h q m))
variable (w : World S p α) (F : Frame S) {U : Set F.M} {x : F.M} {r : ℝ}

lemma proj_cut (h : IsCut U x r) (f : α → Ainf p) :
    w.proj F (U ∩ half x r) f + w.proj F (U ∩ half (-x) (-r)) f = w.proj F U f :=
  w.M.wact.cut F h _

lemma oe_cut (h : IsCut U x r) (f : α → 𝓞 K) :
    w.M.oe F U (w.signal f) = w.M.oe F (U ∩ half x r) (w.signal f) +
      w.M.oe F (U ∩ half (-x) (-r)) (w.signal f) := by
  apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
  intro i
  rw [map_add,w.M.coord_oe,w.M.coord_oe,w.M.coord_oe,w.M.wact.cut F h]

lemma tag_cut (h : IsCut U x r) {f : α → 𝓞 K} {v : FinEmb K p} {n}
    (l : w.Tag F (U ∩ half x r) v n f)
    (e : w.Tag F (U ∩ half (-x) (-r)) v n f) :
    w.Tag F U v n f := by
  rw [World.Tag, oe_cut w F h]
  exact Ideal.add_mem _ l e

lemma tag_slab (G : Frame S) {f : α → 𝓞 K} {v : FinEmb K p} {n} {b : Band}
    (h : w.Tag F (F.slab b) v n f) :
    w.Tag G (G.slab b) v n f := by
  have e : w.M.oe G (G.slab b) (w.signal f) = w.M.oe F (F.slab b) (w.signal f) := by
    apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
    intro i
    rw [w.M.coord_oe,w.M.coord_oe,w.M.wact.cross_eq (G.slab_tandem F b)]
  rw [World.Tag,e]
  exact h

lemma slab_positive {b : Band} (s : U ⊆ F.slab b) : PosBand U :=
  ⟨b.a,b.b,b.pos,s⟩
lemma slab_away (b : Band) : 0 ∉ F.slab b := fun h =>
  (not_lt_of_ge b.pos.le) (by simpa using h.1)

end OAI.NumberTheory.EllipticRank.ANG
