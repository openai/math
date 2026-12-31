module

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.PickGlue.PickAffine
public import OAI.NumberTheory.Langlands.AG.Excision
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.ChowEuler
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Op.RightFactor
import OAI.NumberTheory.Langlands.AG.Branch.Thicken.ByAmple

/-!
# Proof of branch excision
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.PickGlue

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X Y Z : Space k}
variable [FlatAPI k]

open Function

private lemma base_bij {i : Z ⟶ X} {j : Z ⟶ Y} {c : Y ⟶ X}
    (r : IsPullback (𝟙 _) j i c) (hi : BRep i) (hc : BSmooth c 0) :
    Bijective (fun α : Op i => α.base r) := by
  have w := r.w.symm.trans (Category.id_comp i)
  have e := hc.strong.bijective (hi.base r) w
  have inv (α : Op i) : (flatOp c).thenAs (α.base r) w = α := by
    rw [Op.interchange _ _ hi hc.rep r (Category.id_comp _),
      flatOp_base hc.flat,flatOp_id, Op.thenAs_unit _ hi]
  exact ⟨(show LeftInverse (fun β => (flatOp c).thenAs β w) _ from inv).injective,
    fun β => ⟨_,e.1 (inv ((flatOp c).thenAs β w))⟩⟩

private lemma locus_bij [CycleAPI k] {i : Z ⟶ X} {j : Z ⟶ Y} {c : Y ⟶ X}
    (r : IsPullback (𝟙 _) j i c) {s} (hi : Carries i s) (hc : BSmooth c 0) :
    Bijective (fun α : Op (locus.incl s) => α.base (locus.pb c s).flip) := by
  have q := (locus.pb c s).flip
  obtain ⟨a,qa,e⟩ := split_pb (g := hi.map) r q
  have p := (locus.proper hi.closed).rep
  have b := Op.post_bijective p hi.bequiv hi.map_incl
  apply (b.of_comp_iff _).mp
  have eq := funext (fun α => Op.post_base (e := hi.map_incl) α hi.bequiv.proper p q qa e r)
  rw [Function.comp_def, eq]
  exact (Op.post_bijective (p.base q) (hi.bequiv.base qa) e).comp (base_bij r hi.rep hc)

variable (n : ℕ) [Fact n.Prime] [CharP k n] [PerfectRing k n]
variable [AmpleAPI] [ChartedAPI k] [ChowModelAPI k] [TotalChowAPI k]

include n

private lemma proper {f : Z ⟶ X} (h : Branch f) : BProper f := by
  refine UniversallyClosed.bproper h.finiteMap.universallyClosed ?_
  apply ChowModelAPI.rep_test n h.finiteMap.representable.relZariski
  intro T U ht _ _ _ s
  obtain ⟨L,hL⟩ := (ht.perfection n).exists_ample
  obtain ⟨_,_,_,r,_,cl⟩ := Branch.Thicken.embed (h.base s) hL
  exact (cl.bproper.rep.comp (TotalChowAPI.smooth r).rep).source

variable [CycleAPI k] [BranchAPI k] [AffineEtaleAPI k] [CarrierAPI k] [AffineHomotopyAPI k]

theorem branchExcisionAPI : BranchExcisionAPI k where
  proper := proper n
  bijective h _ a _ _ e w hg := (ok n h w hg a e).bij
  degree h _ a _ _ e w hg α m :=
    ⟨(ok n h w hg a e).degree α m, fun t => t.pick w h.diagonal⟩
  locus_excision hi r hc _s hs := locus_bij r (hs ▸ hi.carries) hc

end OAI.NumberTheory.Langlands.AG.PickGlue
