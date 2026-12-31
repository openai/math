module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros

/-!
# Closure of a paid locus
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

open QC

private def bilk {M : Bund X} {N : QC X} (f : M.obj ⟶ N) : (homObj M N).Sec where
  eval x := f.appL x
  naturality {_ _ x _} φ h := (M.obj.isBC φ h).ext fun v =>
    ((M.obj.isBC φ h).mapHom_apply (N.mapL φ h) (f.appL x) v).trans
      (f.naturality φ h v).symm

variable {K : Type} [Field K] [Algebra k K]

lemma QC.Line.spans_nonzero (L : Line X) {x : X (CommAlgCat.of k K)} {v : L.sheaf.obj x}
    (h : v ≠ 0) (w : L.sheaf.obj x) : ∃ c : K, c • v = w := by
  obtain ⟨b⟩ := Frame.nonempty L x
  let u : K := b.coeff v
  let r : K := b.coeff w
  have hu : u ≠ 0 := (b.coeffL.map_eq_zero_iff).not.mpr h
  exact ⟨r/u,b.coeff_injective (by rw [b.coeff_smul]; exact div_mul_cancel₀ r hu)⟩

lemma ShadowPrice {L : Line X} (s : L.sheaf.Sec) {N : QC X} (n : N.IsBundle)
    (f g : L.sheaf ⟶ N)
    (h : ∀ ⦃A⦄ (x : X A), f.app x (s.eval x) = g.app x (s.eval x))
    (x : X (CommAlgCat.of k K)) (hx : point x ⊥ ∈ closure s.nonvanishing) (v) :
    f.app x v = g.app x v := by
  let a := bilk (M := L.bund) f - bilk (M := L.bund) g

  have he : s.nonvanishing ⊆ a.zeroSet := by
    intro t
    induction t using Pt.inductionField with
    | point _ y =>
      rw [s.nonvanishing_field,a.zeroSet_field]
      intro hy
      apply sub_eq_zero.mpr
      refine LinearMap.ext fun w => ?_
      obtain ⟨c,rfl⟩ := L.spans_nonzero hy w
      change f.app _ _ = g.app _ _
      rw [Hom.app_smul,h,Hom.app_smul]
  have hu := closure_minimal he (a.isClosed_zeroSet (IsBundle.homObj _ n)) hx
  rw [a.zeroSet_field] at hu
  exact congrArg (happ · v) (sub_eq_zero.mp hu)


variable {G : GD X}

def gildStep (M : EQC G) :
    (pull G.src).obj M.val ⟶ (pull G.tgt).obj M.val where
  app a := M.act (a := a) ⟨rfl,rfl⟩
  app_add _ _ _ := map_add ..; app_smul _ _ _ := map_smul ..
  naturality φ he v := (M.map_act φ _ _ _ _ he v).symm

namespace EStamp
variable (s : EStamp G)

abbrev beam := s.L.dual.sheaf
abbrev ticket := s.stamp.sec
def afterglow := closure s.suppᶜ

lemma afterglow_eq : s.afterglow = closure s.ticket.nonvanishing := by
  rw [ticket,s.stamp.nonvanishing_sec,afterglow,supp,compl_compl]

lemma ticket_act {x y : X A} {a} (e : G.Edge a x y) :
    s.beam.act e (s.ticket.eval x) = s.ticket.eval y := by
  refine happ_ext fun v => ?_
  obtain ⟨u,rfl⟩ := (s.L.sheaf.act_bij e).2 v
  exact (EQC.happ_act s.L.bund (EQC.unit G) e (s.ticket.eval x) u).trans (s.e.app_act e u).symm

lemma ticket_eq {N : QC X} (n : N.IsBundle) (f g : s.beam.val ⟶ N)
    (h : ∀ ⦃A⦄ (x : X A), f.app x (s.ticket.eval x) = g.app x (s.ticket.eval x))
    (x : X (CommAlgCat.of k K)) (hx : point x ⊥ ∈ s.afterglow) (v) :
    f.app x v = g.app x v :=
  ShadowPrice (L := s.L.dual.val) s.ticket n f g h x (s.afterglow_eq ▸ hx) v


lemma ticket_balance (ho : IsOpenMap (ptMap G.src))
    {N : EQC G} (n : N.val.IsBundle) (f : s.beam.val ⟶ N.val)
    (h : ∀ ⦃A⦄ {x y : X A} {a} (e : G.Edge a x y),
      f.app y (s.ticket.eval y) = N.act e (f.app x (s.ticket.eval x)))
    {x y : X (CommAlgCat.of k K)} {a} (e : G.Edge a x y)
    (hx : point x ⊥ ∈ s.afterglow) (v) :
    f.app y (s.beam.act e v) = N.act e (f.app x v) := by
  rcases e with ⟨rfl,rfl⟩
  refine ShadowPrice (L := s.L.dual.val.pull G.src) (s.ticket.pull G.src)
    (n.pull G.tgt) (gildStep s.beam ≫ (QC.pull G.tgt).map f)
    ((QC.pull G.src).map f ≫ gildStep N) ?_ a ?_ v
  · intro A b
    let e : G.Edge b _ _ := ⟨rfl,rfl⟩
    exact (congrArg _ (s.ticket_act e)).trans (h e)
  · erw [s.ticket.nonvanishing_pull s.L.dual.bund.2]
    apply ho.preimage_closure_subset_closure_preimage
    rw [Set.mem_preimage,ptMap_point,← afterglow_eq]; exact hx

end OAI.NumberTheory.Langlands.AG.EStamp
