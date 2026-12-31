module

public import OAI.NumberTheory.Langlands.Fock.MirrorReady
public import OAI.NumberTheory.Langlands.Fock.Mural.GlassHotel
import OAI.NumberTheory.Langlands.DG.Graph.QuiverTight

/-! Mirrors from quiver sealings. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Mural

open DG _root_.CategoryTheory LatticeModifications

set_option backward.isDefEq.lazyProjDelta false

variable {Q : DG.Graph} {α : Type} {d : α → ℕ}
    {C : DGCat.{0}} [Stable C] {I : Type} {B : VenueBook Q d C I}
    {wire : Q.Obj → Q.Obj → Type}

def Narrow (s : Seal B.base) : Prop :=
  ∀ a b : Q.Obj, ∃ j p,
    (s.price j).Ioc p (p+1) (s.gen.ob a) ∧ (s.price j).Ioc p (p+1) (s.gen.ob b)

variable {s : Seal B.base} {m : Seal.Mode} {u : Mural s wire}
    (cov : u.Covers)

@[instance_reducible]
def steps (cov : u.Covers) : u.palette.Steps where
  edge := Q.edge
  wireOf e := (cov.edge e).choose
  loop i := (cov.id i).choose
  arr_loop i := (cov.id i).choose_spec

lemma run_step {D : DGCat.{0}} (F : Enh s.S D) {a b} (e : Q.edge a b) :
    (F.comp s.gen).arm (Q.arrow_gen e) = F.h.map ((steps cov).arr e) :=
  (F.comp_arm s.gen _).trans (congrArg _ (cov.edge e).choose_spec.symm)

variable (spec : s.Spec m) (n : Narrow s)

section

variable {D : DGCat.{0}} [Stable D] {P : I → Price D.triCat}
    (c : ∀ i, m.Complete (P i)) {F G : Enh s.S D}

include spec n c

lemma detect {r} (h : Shines s P 0 F) (k : Shines s P r G) (l : r ≤ 0)
    (x y : F ⟶ G) (e : ∀ a, atV x (s.gen.ob a) = atV y (s.gen.ob a)) :
    x = y := by
  apply (Shines.restriction spec c h k l).injective
  refine Q.ext_of_neg ?_ (fun a => (atV_pre s.gen x a).trans
    ((e a).trans (atV_pre s.gen y a).symm))
  intro a b _
  obtain ⟨i,_,u,v⟩ := n a b
  exact (h i).vanish (k i) l u v

theorem tested : Palette.Tested (steps cov) (Shines s P 0) where
  noNeg {F G} h k r hr := by
    let z := (s.S ⇉ D).shift G r
    have l : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    have t := Shines.shift k z
    refine ⟨fun _ _ => (z.target F).injective (detect spec n c h t (by linarith) _ _ ?_)⟩
    intro a
    obtain ⟨i,p,g,_⟩ := n a a
    have b := (P i).orth ((h i).high g.1)
      ((P i).low_mono ((t i).lowShift g.2) (by linarith))
    exact (b _).trans (b _).symm
  inj h k := detect spec n c h k le_rfl
  lift {F G} h k v g := by
    obtain ⟨y,t⟩ := Q.full (X := F.comp s.gen) (Y := G.comp s.gen) v
      (fun e => by rw [run_step cov, run_step cov]; exact g e)
    obtain ⟨x,rfl⟩ := (Shines.restriction spec c h k le_rfl).surjective y
    exact ⟨x, fun a => (atV_pre s.gen x a).symm.trans (t a)⟩

end

/-- Use the mirror where “gentle” means every price shines. -/
def mirror (cov : u.Covers) (spec : s.Spec m) (n : Narrow s)
    (c : ∀ i, m.Complete (B.price i)) :
    Mirror u.palette (display s) where
  steps := steps cov
  gentle := Shines s s.price 0
  lit := Shines s B.price 0
  gentle_iso h e i := (h i).iso (fun X => (vert s.S X).h.mapIso e)
  gentle_id i := Shaft.of_scale (fun g => g) (fun g => g)
    (k := 1) (fun _ => (one_mul _).symm)
  gentle_comp h k i := (k i).trans (h i)
  down h i := (h i).trans (Shaft.display (spec.display i))
  reflects := spec.conservative
  faithful h k a b := by
    obtain ⟨i,_,x,y⟩ := n a b
    exact fun _ _ => faithful_heart (spec.display i) ⟨(h i).high x.1,(h i).low x.2⟩
      ⟨(k i).high y.1,(k i).low y.2⟩ _ _
  test_up := tested cov spec n spec.complete
  test_down := tested cov spec n c
  lift {G} h v w e nat := by
    let K := Q.ofArms (fun a => s.gen.ob (v a)) w
    have ar {a b} (f : Q.edge a b) : K.arm (Q.arrow_gen f) = w f := Q.ofArms_arm ..
    obtain ⟨t,_⟩ := Q.full_iso (X := G.comp s.gen) (Y := s.test.comp K) e
      (fun f => by rw [run_step cov, s.test.comp_arm K, ar]; exact nat f)
    obtain ⟨F,g,⟨l⟩⟩ := Shines.lift spec.complete c spec.display spec.conservative
      spec h ⟨t.symm⟩
    refine ⟨F,g,fun a => (vert s.S a).h.mapIso l,fun f => ?_⟩
    rw [← run_step cov, ← ar]
    exact atV_naturality l.hom (Q.arrow_gen f)

end OAI.NumberTheory.Langlands.Fock.Mural
