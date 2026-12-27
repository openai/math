module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap

/-!
# A trace identity for frames

If (fᵢ,gᵢ) are adjoint in two biextensions and both sum to zero, then
for corresponding frames over (x,gᵢ y) and (fᵢ x,y) their vertical sum
and horizontal sum respectively are scalars, and the scalars are equal.
We use the panel language to prove this by rigidity.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

variable {K I : Type} [Field K] [Fintype I]
    {X : Sch K}
namespace Ctx
open Sch.Arg

@[instance_reducible] def tuple (C : I → Ctx X) : Ctx X where
  obj p := ∀ i, C i p
  map f s i := (C i).map f (s i)
  map_id _ := by ext; simp
  map_map _ _ _ := by ext; simp
  cover p := by
    have h (t : Finset I) : ∃ q : X.Arg, ∃ f : p ⟶ q,
        f.FF ∧ ∀ i ∈ t, Nonempty (C i q) := by
      induction t using Finset.cons_induction with
      | empty => exact ⟨_,𝟙 _, ff_id _,by simp⟩
      | cons i t _ ih =>
        obtain ⟨q,f,hf,hq⟩ := ih
        obtain ⟨r,g,hg,h⟩ := (C i).cover q
        refine ⟨_,f ≫ g,ff_comp hf hg,fun j hj => ?_⟩
        rcases Finset.mem_cons.mp hj with rfl|hj
        · exact h
        · exact (hq j hj).map ((C j).map g)
    obtain ⟨q,f,hf,hq⟩ := h Finset.univ
    exact ⟨_,f,hf,⟨fun i => (hq i (Finset.mem_univ _)).some⟩⟩

def tuplePi (C : I → Ctx X) (i : I) : tuple C ⟶ C i where
  app s := s i
  naturality _ _ := rfl

variable {C : Ctx X} {w : I → C.Code}

structure Receipt (w : I → C.Code) where
  app {p : X.Arg} (s : C p) : pˣ
  naturality {p q : X.Arg} (i : p ⟶ q) (s : C p) :
    Units.map i.φ.toMonoidHom (app s) = app (C.map i s)
  weight {p : X.Arg} (s t : C p) : (∏ i, (w i).app s t) * app t = app s

lemma Receipt.coincide (x y : Receipt w) {p q : X.Arg}
    (hp : Function.Injective p.eval) (s : C p) (hs : x.app s = y.app s) (t : C q) :
    x.app t = y.app t := by
  obtain ⟨a,ha⟩ := C.unit_desc (fun _ u => x.app u / y.app u)
    (by intros; rw [map_div,x.naturality,y.naturality])
    (by intro r u v; rw [← x.weight u v,← y.weight u v,mul_div_mul_left_eq_div])
  have h : p.evalUnit a = 1 := by rw [ha _ s,hs,div_self']
  have e : a = 1 := Units.ext (hp (by rw [Units.val_one,map_one]; exact congrArg Units.val h))
  rw [← div_eq_one, ← ha,e,map_one]

end Ctx

namespace Biext
open GS.Var
variable {G H G' H' : GS K} {P : Biext G H} {Q : Biext G' H'}
variable {C : Ctx X}

lemma receipt {a : G.Var X} {b : I → H.Var X} (x : ∀ i, P.panel.Token C a (b i))
    (w : I → C.Code) (hw : ∀ i, (x i).weight = w i)
    (hb : ∀ p : X.Arg, ∑ i, (b i).app _ p.x = 0) :
    ∃ r : Ctx.Receipt w, ∀ {p : X.Arg} (s : C p),
      r.app s • (P.obj _).v.zero (a.app _ p.x) =
        (P.obj _).v.sum (a.app _ p.x) (fun i => (x i).val s) := by
  let e {p : X.Arg} (s : C p) :=
    (P.obj _).ratio ((P.obj _).v.sum (a.app _ p.x) (fun i => (x i).val s))
      ((P.obj _).v.zero (a.app _ p.x))
  have hf {p : X.Arg} (s : C p) (i) : (P.obj _).fst ((x i).val s) = _ := (x i).fst s
  have hs {p : X.Arg} (s : C p) (i) : (P.obj _).snd ((x i).val s) = _ := (x i).snd s
  have he {p : X.Arg} (s : C p) :
      e s • (P.obj _).v.zero (a.app _ p.x) =
        (P.obj _).v.sum (a.app _ p.x) (fun i => (x i).val s) := by
    apply FrameGrid.ratio_smul <;> simp [hf, hs, hb]
  refine ⟨⟨e,?_,?_⟩,he⟩
  · intro p q i s
    apply FrameGrid.eq_ratio
    have : G.map i.φ i.base.w (a.app _ p.x) = a.app _ q.x := Sch.Arg.naturality a.mor i
    rw [← this, ← P.map_v_zero, ← P.map_smul,he,P.map_v_sum _ _ (hf _)]
    exact congrArg _ (funext fun k => (x k).naturality i s)
  · intro p s t
    apply FrameGrid.eq_ratio
    rw [mul_smul,he, ← FrameGrid.v_sum_smul _ _ (hf _)]
    exact congrArg _ (funext fun i => by rw [← hw]; exact (x i).weight_smul s t)

lemma sum_vzero {S : Type} [CommRing S] {k : K →+* S} (a : G.pt k) (P : Biext G H) :
    (P.obj k).v.sum a (fun _ : I => (P.obj k).v.zero a) = (P.obj k).v.zero a := by
  apply (P.obj k).v.ext <;> simp

lemma sum_app_zero {f : I → (G ⟶ G')} (hf : ∑ i, f i = 0)
    {S : Type} [CommRing S] {k : K →+* S} (a : G.pt k) :
    ∑ i, (f i).app k a = 0 := by
  let j : (G ⟶ G') →+ G'.pt k := .mk' (fun u => u.app k a) (fun _ _ => rfl)
  change ∑ i, j (f i) = _
  rw [← map_sum,hf,map_zero]

lemma trace_frame [G.IsAV] [H'.IsAV] {f : I → (G ⟶ G')} {g : I → (H' ⟶ H)}
    (F : ∀ i, P.Adjoint Q (f i) (g i))
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    {S : Type} [CommRing S] {k : K →+* S}
    {x : I → (P.obj k).E} {y : I → (Q.obj k).E}
    (h : ∀ i, ((F i).graph k).rel (x i) (y i))
    {a : G.pt k} {b : H'.pt k}
    (ha : ∀ i, (P.obj k).fst (x i) = a)
    (hb : ∀ i, (Q.obj k).snd (y i) = b) :
    ∃ r : Sˣ, r • (P.obj k).v.zero a = (P.obj k).v.sum a x ∧
      r • (Q.obj k).h.zero b = (Q.obj k).h.sum b y := by
  let u := GS.Var.fst G H'.space
  let v := GS.Var.snd G.space H'
  let S₀ i := P.panel.ctx u (push (g i) v)
  let M := Ctx.tuple S₀
  let X₀ i : P.panel.Token M u (push (g i) v) :=
    (P.panel.taut _ _).restrict (Ctx.tuplePi _ i)
  let Y₀ i := (F i).link.token (X₀ i)
  obtain ⟨r,hr⟩ := receipt X₀ _ (fun _ => rfl) (fun p => sum_app_zero hg _)
  obtain ⟨s,hs⟩ := receipt (P := Q.flip) (fun i => (Y₀ i).flip)
    (fun i => (X₀ i).weight) (by intro; simp [Y₀]) (fun p => sum_app_zero hf _)
  let p : (G.space.prod H'.space).Arg := .of (f := .id K) ((0 : G.pt _), (0 : H'.pt _))
  let o : M p := fun i => ⟨P.origin.val, P.origin.fst,
    P.origin.snd.trans (map_zero ((g i).app _)).symm⟩
  have yo i : (Y₀ i).val o = Q.origin.val :=
    (F i).link.token_eq _ _ _ (F i).rel_origin Q.origin.snd
  have ro : r.app o = 1 := (P.obj _).smul_injective _
    ((hr o).trans <| (congrArg _ (funext fun _ => (P.obj _).zero_eq)).trans <|
      (sum_vzero ..).trans (one_smul ..).symm)
  have so : s.app o = 1 := (Q.flip.obj _).smul_injective _
    ((hs o).trans <| (congrArg _ (funext yo)).trans <|
      (sum_vzero ..).trans (one_smul ..).symm)
  let q : (G.space.prod H'.space).Arg := .of (a,b)
  let t : M q := fun i => ⟨x i,ha i,(((F i).graph k).snd (h i)).trans (congrArg _ (hb i))⟩
  have e := r.coincide s ((G.prod H').rigid_eval p) o (ro.trans so.symm) t
  have yt i : (Y₀ i).val t = y i := (F i).link.token_eq _ _ _ (h i) (hb i)
  exact ⟨_,hr t,(congrArg (· • _) e).trans ((hs t).trans (congrArg _ (funext yt)))⟩

namespace Adjoint
variable {S T : Type} [Field S] [Field T]
    {i : K →+* S} {j : K →+* T}
    {f : G.bc i ⟶ G'.bc i} {g : H'.bc i ⟶ H.bc i}
    (F : (P.bc i).Adjoint (Q.bc i) f g)

abbrev onBase : (P.obj i).Graph (Q.obj i) f.onBase g.onBase := F.graph (.id _)

/-- Transport adjunction in a triangle. -/
def bcMap (k : S →+* T) (h : k.comp i = j) :
    (P.bc j).Adjoint (Q.bc j) (f.bcMap k h) (g.bcMap k h) := by
  subst j; exact F.bc k

lemma rel_map [G.IsAV] [H'.IsAV] {f' : G.bc j ⟶ G'.bc j} {g' : H'.bc j ⟶ H.bc j}
    (F' : (P.bc j).Adjoint (Q.bc j) f' g')
    (k : S →+* T) (h : k.comp i = j)
    (ef : f.bcMap k h = f') (eg : g.bcMap k h = g')
    {x y} (e : F.onBase.rel x y) :
    F'.onBase.rel (P.map k h x) (Q.map k h y) := by
  subst j f' g'
  have : F' = F.bc k := Subsingleton.elim ..
  subst F'
  exact F.naturality (f := .id _) k rfl e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Adjoint
