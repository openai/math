module

public import OAI.NumberTheory.Langlands.AG.GD.Pin
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.OpenDefs
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! # Comparing twisted families -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k]

section
variable {X Y X' Y' : Space k} {f : X ⟶ Y} {b : Y' ⟶ Y}
  {a : X' ⟶ X} {f' : X' ⟶ Y'}

lemma zar_base (s : IsPullback a f' f b) (hb : ZarSurj b) : ZarSurj a := by
  intro A x
  refine ZLocal.mono (hb (f.app x)) ?_
  rintro _ φ ⟨y,e⟩
  obtain ⟨x',h,-⟩ := s.exists_app _ _ ((f.naturality φ x).trans e.symm)
  exact ⟨x',h⟩

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma perfect_desc [Zariski X] [ZariskiSep Y]
    (s : IsPullback a f' f b) (hb : ZarSurj b) (h : PerfectEquiv p f') : PerfectEquiv p f := by
  have := h.isIso_onCore p
  have hbc : ZarSurj (b.onCore p) := by
    intro _ y q
    exact Near.coreMap p (hb y _)
  have hac : ZarSurj (a.onCore p) := by
    intro _ x q
    exact Near.coreMap p (zar_base s hb x _)
  have sq : a.onCore p ≫ f.onCore p = f'.onCore p ≫ b.onCore p :=
    hom_ext fun _ _ => s.w_app _
  let q := inv (f'.onCore p) ≫ a.onCore p
  have qf : q ≫ f.onCore p = b.onCore p := by
    rw [show q = _ from rfl,Category.assoc,sq,IsIso.inv_hom_id_assoc]
  obtain ⟨r,hr⟩ := hbc.exists_desc (q ≫ X.coreProj p) (by
    intro A x y e
    have eqn := (congrArg (·.app x) qf).trans e
    obtain ⟨w,ew,t⟩ := s.exists_app (q.app x) y eqn
    have qt : q.app y = a.app w := by
      change (f'.onCore p).app w = y at t
      subst y
      exact congrArg (·.app w) (IsIso.hom_inv_id_assoc (f'.onCore p) (a.onCore p))
    exact congrArg (X.coreProj p).app (ew.symm.trans qt.symm))
  have rf : r ≫ f = Y.coreProj p := hbc.hom_ext (by
    rw [← Category.assoc,hr,Category.assoc, ← f.onCore_coreProj p,← Category.assoc,qf])
  have fr : f.onCore p ≫ r = X.coreProj p := hac.hom_ext (by
    rw [← Category.assoc,sq,Category.assoc,hr]
    simp [q])
  intro A _
  have core (Z : Space k) (z : Z A) :
      (Z.coreProj p).app (Z.map (inv (core.proj p A)) z) = z := by
    change Z.map (core.proj p A) _ = z
    rw [← Z.map_comp, IsIso.inv_hom_id, Z.map_id]
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun y => r.app (Y.map (inv (AG.core.proj p A)) y),?_,fun y =>
    (congrArg (·.app (Y.map (inv (AG.core.proj p A)) y)) rf).trans (core Y y)⟩
  intro x
  change r.app (Y.map _ (f.app x)) = _
  rw [← f.naturality]
  exact (congrArg (·.app (X.map (inv (AG.core.proj p A)) x)) fr).trans (core X x)

end

namespace Gr.Ac.IsTwist

variable {G P B X Y X' Y' : Space k} [Gr G]
  {b : Ac G P} {a : Ac G X} {a' : Ac G X'}
  {p : P ⟶ B} {q : Y ⟶ B} {t : P ×ₛ X ⟶ Y}
  {q' : Y' ⟶ B} {t' : P ×ₛ X' ⟶ Y'}
  (h : b.IsTwist a p q t) (h' : b.IsTwist a' p q' t')
  {m : X ⟶ X'}

include h h'
lemma compare [Zariski Y'] [ZariskiSep B] (e : a.Equivariant a' m) :
    ∃ f, f ≫ q' = q ∧ IsPullback (prod.map (𝟙 P) m) t t' f := by
  have hid : b.Equivariant b (𝟙 _) := fun _ _ _ => rfl
  have eqn : h.map h' hid e ≫ q' = q := h.map_q h' hid e (s := 𝟙 _) rfl
  refine ⟨_,eqn,?_⟩
  apply IsPullback.of_right _ (h.comp_map h' hid e).symm h'.pb
  rw [eqn]
  exact h.pb


omit h h' in
lemma prod_square :
    IsPullback prod.snd (prod.map (𝟙 P) m) m prod.snd := by
  exact .of_bot (prod.isPullback ..).flip rfl (prod.isPullback P X').flip

variable [Zariski Y] [Zariski Y'] [ZariskiSep B]

lemma compare_open (e : a.Equivariant a' m) (ho : OpenImm m) :
    ∃ f, f ≫ q' = q ∧ IsPullback (prod.map (𝟙 P) m) t t' f ∧ OpenImm f := by
  obtain ⟨f,ef,s⟩ := compare h h' e
  refine ⟨_,ef,s,TargetLocal.of_surj OpenImm (relZariski f) h'.proj.surj ?_⟩
  obtain ⟨_,r,-⟩ := map_pb (Space.pb.isPullback f t') s.flip (a := 𝟙 _) rfl
  exact (ho.base prod_square).base r

lemma compare_perf {ℓ : ℕ} [Fact ℓ.Prime] [ZeroCast k ℓ] [PerfectRing k ℓ]
    (e : a.Equivariant a' m) (hp : PerfectEquiv ℓ m) :
    ∃ f, f ≫ q' = q ∧ PerfectEquiv ℓ f := by
  obtain ⟨_,ef,s⟩ := compare h h' e
  exact ⟨_,ef,perfect_desc s.flip h'.proj.surj (hp.base prod_square)⟩

end Gr.Ac.IsTwist

open Gr

lemma twist_pb {G P B X Y S T : Space k} [Gr G]
    {b : Ac G P} {a : Ac G X} {p : P ⟶ B} {q : Y ⟶ B} {t : P ×ₛ X ⟶ Y}
    (h : b.IsTwist a p q t) [Zariski S] {m : X ⟶ S} (hm : a.Invariant m)
    (j : T ⟶ S) :
    ∃ (n : Y ⟶ S) (s : P ×ₛ pb m j ⟶ pb n j), b.IsTwist (a.pb hm j) p (pb.fst .. ≫ q) s := by
  have e : (b.prod a).Invariant (prod.snd ≫ m) := fun _ g z => hm g z.2
  let n := h.proj.desc _ e
  let v := prod.map (𝟙 P) (pb.fst m j)
  have sq : IsPullback v (prod.snd ≫ pb.snd ..) (t ≫ n) j := by
    rw [show t ≫ n = _ from h.proj.comp_desc _ e]
    exact Ac.IsTwist.prod_square.flip.paste_vert (pb.isPullback m j)
  obtain ⟨s,r,es⟩ := split_pb sq (pb.isPullback n j)
  refine ⟨n,s,h.torsor,?_,r.paste_horiz h.pb⟩
  intro A g z
  rw [show s = pb.lift (v ≫ t) (prod.snd ≫ pb.snd ..) (by rw [Category.assoc,sq.w]) from
    pb.hom_ext r.w.symm es]
  exact Subtype.ext (Prod.ext (h.inv g (v.app z)) rfl)

end OAI.NumberTheory.Langlands.AG
