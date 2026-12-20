module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.RegDesc

/-!
# Diagonal argument

Consider a family of automorphisms `fₛ` of the horizontal fiber of
`X`, parametrized by the horizontal fiber of `S`.  Suppose this
family extends at generic points of the vertical fiber of `W = S × X`.
We show, subject to good behavior of the inverse family, the map
extends even generically in each vertical fiber of `W → S`.
See `diagonal_reg`.

On `D = S × W` consider the rational involution
`(a,b,x) ↦ (b,a,fₐ⁻¹(f_b(x)))`. Descent of regularity shows it extends
at diagonal points. Generizing such a point in a slice fixing `a`
takes us where `f_b` extends; applying involution takes us where
`fₐ` extends.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

namespace Hor

variable {B : Base} {S X Y Z : SFT B.X}

lemma Rel.reg_seq {f : Hor X Y} {g : Hor Y Z} {x : X.X} {y : Y.X}
    (h : f.Rel x y) (k : g.Reg y) : (f.seq g).Reg x := by
  obtain ⟨_,k⟩ := k.rel
  exact (h.seq k).reg

lemma Reg.join {f : Hor X Y} {g : Hor X Z} {x : X.X}
    (h : f.Reg x) (k : g.Reg x) : (f.join g).Reg x := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_, h.join k⟩

open SFT

local notation "W" => S.prod X
local notation "D" => S.prod (S.prod X)
local notation "side" => ofHom (fst S X)

def InverseLeft (g f : Hor W X) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R} (hs : Horiz s)
    (w : (W).pt s), g.app hs (pairPt ((fst S X).pt w) (f.app hs w)) = (snd S X).pt w

local notation "diag" => pair (fst S X) (𝟙 (S.prod X))
local notation "a" => ofHom (fst S (S.prod X))
local notation "b" => ofHom (snd S (S.prod X))

private def input (f : Hor W X) : Hor D W := join a (seq b f)
private def delt (f g : Hor W X) : Hor D X := (input f).seq g
private def invt (f g : Hor W X) : Hor D D := join (seq b side) (join a (delt f g))

variable {f g : Hor (S.prod X) X}
variable {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R}

private lemma input_diag (f : Hor W X) (hs : Horiz s) (w : (W).pt s) :
    (input f).app hs ((diag).pt w) = (join side f).app hs w := by
  simp [input]

private lemma delt_diag (l : InverseLeft g f) (hs : Horiz s) (w : (W).pt s) :
    (delt f g).app hs ((diag).pt w) = (snd _ _).pt w := by
  rw [delt, seq_app, input_diag]
  exact l hs w

private lemma invariant (r : InverseLeft f g) :
    (invt f g).seq (seq b f) = seq b f := by
  apply ext
  intro _ _ _ _ hs z
  simpa [invt,delt,input] using r hs ((input f).app hs z)

private lemma inv_square (l : InverseLeft g f) (r : InverseLeft f g) :
    (invt f g).seq (invt f g) = ofHom (𝟙 D) := by
  apply ext
  intro _ _ _ _ hs z
  have k : (seq b f).app hs ((invt f g).app hs z) = (seq b f).app hs z := by
    rw [← seq_app, invariant r]
  simp [invt,delt,input] at k
  simp [invt,delt,input,k,l hs]

private lemma inv_diag (l : InverseLeft g f) (hs : Horiz s) (w : (W).pt s) :
    (invt f g).app hs ((diag).pt w) = (diag).pt w := by
  rw [invt, join_app,join_app,delt_diag l]
  simp

private lemma drop_match {p : Y ⟶ Z} {k : Hor Z X} {u : Y.pt s} {v : X.pt s}
    (m : ((ofHom p).seq k).Match u v) : k.Match (p.pt u) v := by
  intro _ _ _ _ φ h hs
  rw [← pt_mv]
  exact m φ h hs

variable {w w' : (S.prod X).X} [Smooth S.π] [Smooth X.π]

private lemma delt_high {z : (W).X} (h : (join side f).Rel w z)
    (k : g.Reg z) : (delt f g).Reg ((diag).hom w) := by
  have hf : f.Reg w := by
    obtain ⟨_,m,_⟩ := h
    have e : f = (join side f).seq (ofHom (snd _ _)) := by
      apply ext; intros; simp
    rw [e]
    exact ⟨_,m.seq (match_ofHom ..)⟩
  have rg : (input f).Reg ((diag).hom w) := by
    refine (rel_ofHom _ _).reg.join ((rel_ofHom _ _).reg_seq ?_)
    rwa [← Scheme.Hom.comp_apply, ← SFT.comp_hom, SFT.pair_snd]
  have ri : (input f).Rel ((diag).hom w) z := by
    obtain ⟨y,m,rfl⟩ := h
    apply rg.rel_of_match (osDense w) («a» := (diag).pt (osPt w)) _
      (by rw [loc_pt, loc_osPt])
    intro _ _ _ _ φ e hs
    rw [← pt_mv, input_diag, m φ e hs]
  exact ri.reg_seq k

private lemma inv_low (c : HasCompactification X) {v : B.V}
    (vw : (W).π w = v.x) (vw' : (W).π w' = v.x) (e : w ≤ w')
    (l : InverseLeft g f) (h : (delt f g).Reg ((diag).hom w')) :
    (invt f g).Rel ((diag).hom w) ((diag).hom w) := by
  have dm : (delt f g).Match ((diag).pt (osPt w)) ((snd _ _).pt (osPt w)) := by
    intro _ _ _ _ φ k hs
    rw [← pt_mv, delt_diag l, pt_mv]
  have rg : (invt f g).Reg ((diag).hom w) :=
    ((rel_ofHom _ _).reg_seq (rel_ofHom _ _).reg).join ((rel_ofHom _ _).reg.join
      (rel_pull_le c diag dm vw vw' e h).reg)
  have m : (invt f g).Match ((diag).pt (osPt w)) ((diag).pt (osPt w)) := by
    intro _ _ _ _ φ k hs
    rw [← pt_mv, inv_diag l]
  have eq : loc ((diag).pt (osPt w)) = (diag).hom w := by rw [loc_pt,loc_osPt]
  have := rg.rel_of_match (osDense _) m eq
  rwa [eq] at this

/-- Diagonal argument to show regularity generically above a point of `S`.

Assume vertical generic regularity. Assume further that at some
vertical generalization of the given point, the map is regular with
inverse family regular at the output. -/
lemma diagonal_reg (c : HasCompactification X) (l : InverseLeft g f)
    (r : InverseLeft f g) {v : B.V}
    (reg : ∀ z, (W).π z = v.x → FibTop (W).π z → f.Reg z)
    (vw : (W).π w = v.x) (tw : FibTop (fst S X).hom w)
    (e : w ≤ w') (vw' : (W).π w' = v.x)
    {z : (W).X} (h : (join side f).Rel w' z) (k : g.Reg z) :
    f.Reg w := by
  have ri := inv_low c vw vw' e l (delt_high h k)
  obtain ⟨u,eu,vu,tu⟩ := exists_fibTop (fst S (S.prod X)).hom ((diag).hom w)
  rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, SFT.pair_fst] at vu
  obtain ⟨j,ej,hj⟩ := ri.generize eu
  have back : (invt f g).Rel j u := by
    obtain ⟨u',_,r'⟩ := ri.generize ej
    have fwd := hj.seq r'
    rw [inv_square l r] at fwd
    rwa [fwd.unique (rel_id u)] at r'
  have bu : (seq b f).Reg u := by
    refine (rel_ofHom _ _).reg_seq (reg _ ?_ ?_)
    · rw [over_apply, ← over_apply (fst S (S.prod X)), vu, over_apply, vw]
    · exact tu.of_isPullback (prod_pb _ _).flip
  have bj := back.reg_seq bu
  rw [invariant r] at bj
  have eq : (snd _ _).hom j = w := by
    have le := fmap_le (snd _ _).hom ej
    rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, SFT.pair_snd] at le
    apply tw le
    have k := back.seq (rel_ofHom (fst _ _) _)
    rw [show (invt f g).seq a = seq b side from ext (by intros; simp [invt])] at k
    exact (((rel_ofHom _ _).seq (rel_ofHom _ _)).unique k).trans vu
  obtain ⟨_,m⟩ := bj
  rw [← eq]
  exact (rel_pull_flat c _ (drop_match m)).reg

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Hor
