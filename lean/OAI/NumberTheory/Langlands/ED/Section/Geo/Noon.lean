module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Bridge

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG Mor
open LineData Division Division.Laws

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d e : Type} [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
variable {R : Ac} {T : Target R}


private lemma line_id (x : Width d) : line.map (Division.id x) = aid _ := realize_id x

omit [Curve] [OriginData] [LineData] [Division] [Realize] in
lemma iso_clear {R : Ac} {X Y X' Y' : R} {f : Mor X X'} {g : Mor Y Y'}
    (i : IsoA X Y) (j : IsoA X' Y')
    (h : f ≫ₐ j.hom = i.hom ≫ₐ g) : g ≫ₐ j.inv = i.inv ≫ₐ f := by
  rw [← i.hom_seq_eq_iff, ← seq_assoc, ← h]
  simp

variable [IsScheme (TE (d ⊕ e))]

abbrev BundleSplit (P : BiAF R R R)
    (F : Assignment d R) (G : Assignment e R) (H : Assignment (d ⊕ e) R) :=
  Splitting P Set.univ Set.univ (lines F) (lines G) (lines H)

namespace Horizon

structure Noon (z : Horizon d e) where
  fuse (x : Width d) (y : Width e) :
    IsoA (z.wide (line x) (line y)) (line (x.sum y))
  natural {x y v w} (f : Arrow x v) (g : Arrow y w) :
    z.wide.map (line.map f) (line.map g) ≫ₐ (fuse v w).hom =
      (fuse x y).hom ≫ₐ line.map (Division.box f g)

variable {z : Horizon d e} {P : BiAF R R R}
    {F : Assignment d R} {G : Assignment e R} {H : Assignment (d ⊕ e) R}

omit [OriginData] [LineData] [Division] [Realize] in
lemma Glow.natural (p : z.Glow P F G H) {X V Y W}
    (x : vb X) (v : vb V) (y : vb Y) (w : vb W) (f : Mor X V) (g : Mor Y W) :
    H.map (z.wide.map f g) ≫ₐ p.hom V W =
      p.hom X Y ≫ₐ P.map (F.map f) (G.map g) := by
  have h := p.uniform.hom
  calc
    _ = (z.sun H).first Y f ≫ₐ ((z.sun H).second V g ≫ₐ p.hom V W) := by
      rw [← seq_assoc]
      refine congrArg (· ≫ₐ p.hom V W) ?_
      change _ = H.map _ ≫ₐ H.map _
      rw [← H.seq (z.bundle x y) (z.bundle v y) (z.bundle v w), ← z.wide.map_seq]
      simp
    _ = p.hom X Y ≫ₐ ((twin P F G).first Y f ≫ₐ (twin P F G).second V g) := by
      rw [h.right v y w,← seq_assoc,h.left y x v,seq_assoc]
    _ = _ := by
      have e := P.map_seq (F.map f) (aid _) (aid _) (G.map g)
      rw [seq_aid,aid_seq] at e
      exact congrArg (fun m : Mor (P (F X) (G Y)) _ => (p.hom X Y : Mor _ (P _ _)) ≫ₐ m) e.symm


namespace Noon

variable (n : z.Noon)

def light (H : Assignment (d ⊕ e) R) (x y) :
    IsoA ((z.sun H).obj (line x) (line y)) (H (line (x.sum y))) :=
  H.iso (z.bundle (vb_line _) (vb_line _)) (vb_line _) (n.fuse x y)

lemma light_map (H : Assignment (d ⊕ e) R) {x y v w} (f : Arrow x v) (g : Arrow y w) :
    H.map (z.wide.map (line.map f) (line.map g)) ≫ₐ (n.light H v w).hom =
      (n.light H x y).hom ≫ₐ (lines H).map (Division.box f g) := by
  have b (x : Width d) (y : Width e) := z.bundle (vb_line x) (vb_line y)
  change H.map _ ≫ₐ H.map _ = H.map _ ≫ₐ H.map _
  rw [← H.seq (b x y) (b v w) (vb_line _), n.natural]
  exact H.seq (b x y) (vb_line _) (vb_line _) ..

omit [Curve] [OriginData] [LineData] [Division] [Realize] in
private lemma zip {X X' Y Y' Z Z' : R}
    {f : Mor X X'} {g : Mor Y Y'} {h : Mor Z Z'}
    {a : Mor X Y} {a' : Mor X' Y'} {b : Mor Y Z} {b' : Mor Y' Z'}
    (p : f ≫ₐ a' = a ≫ₐ g) (q : g ≫ₐ b' = b ≫ₐ h) :
    f ≫ₐ a' ≫ₐ b' = (a ≫ₐ b) ≫ₐ h := by rw [← Mor.seq_assoc,p,Mor.seq_assoc,q,Mor.seq_assoc]

def sheen (n : z.Noon) (p : z.Glow P F G H) (x : Width d) (y : Width e) :
    IsoA (H (line (x.sum y))) ((twin P F G).obj (line x) (line y)) :=
  (n.light H x y).symm.trans ⟨p.hom _ _,p.inv _ _,
    p.uniform.hom_inv (vb_line _) (vb_line _),p.uniform.inv_hom (vb_line _) (vb_line _)⟩

def restrict (n : z.Noon) (p : z.Glow P F G H) : BundleSplit P F G H where
  hom x y := (n.light H x y).inv ≫ₐ p.hom _ _
  inv x y := p.inv _ _ ≫ₐ (n.light H x y).hom
  hom_inv x y _ _ := (n.sheen p x y).hom_inv
  inv_hom x y _ _ := (n.sheen p x y).inv_hom
  natural _ _ _ _ _ _ _ _ f g := by
    exact (zip (iso_clear _ _ (n.light_map H f g))
      (p.natural (vb_line _) (vb_line _) (vb_line _) (vb_line _) (line.map f) (line.map g)) :
      (lines H).map (Division.box f g) ≫ₐ _ = _)

private def bright (n : z.Noon) (s : BundleSplit P F G H) (x y) :
    IsoA ((z.sun H).obj (line x) (line y)) ((twin P F G).obj (line x) (line y)) :=
  (n.light H x y).trans ⟨s.hom x y,s.inv x y,
    s.hom_inv trivial trivial,s.inv_hom trivial trivial⟩

private lemma uniform (s : BundleSplit P F G H) :
    (z.sun H).LineUniform (twin P F G)
      (fun x y => (n.bright s x y).hom) (fun x y => (n.bright s x y).inv) := by
  have a {x y v w} (f : Arrow x v) (g : Arrow y w) :
      H.map (z.wide.map (line.map f) (line.map g)) ≫ₐ (n.bright s v w).hom =
        (n.bright s x y).hom ≫ₐ P.map (F.map (line.map f)) (G.map (line.map g)) := by
    have b := zip (n.light_map H f g) (s.natural trivial trivial trivial trivial f g)
    exact b
  have k : (z.sun H).LineNat (twin P F G) (fun x y => (n.bright s x y).hom) := {
    left y f := by
      have b := a f (Division.id y)
      rw [line_id,G.id (vb_line _)] at b
      exact b
    right x g := by
      have b := a (Division.id x) g
      rw [line_id,F.id (vb_line _)] at b
      exact b
  }
  exact {
    hom := k
    inv := ⟨fun y f => iso_clear _ _ (k.left y f),fun x g => iso_clear _ _ (k.right x g)⟩
    hom_inv x y := (n.bright s x y).hom_inv
    inv_hom x y := (n.bright s x y).inv_hom
  }

lemma prolong (l : EllipticEquivalence d T) (r : EllipticEquivalence e T)
    (hp : BiPreserves T T T P) (f : Elliptic T F) (g : Elliptic T G)
    (h : Elliptic T H) (s : BundleSplit P F G H) :
    ∃ p : z.Glow P F G H, ∀ x y, (n.restrict p).hom x y = s.hom x y := by
  obtain ⟨u,v,w,t⟩ := Glass.uniform l r (z.sun_exact h) (twin_exact hp f g) (n.uniform s)
  refine ⟨⟨u,v,w⟩,fun x y => ?_⟩
  have a := (n.light H x y).hom_seq_eq_iff
    (f := (s.hom x y : Mor _ ((twin P F G).obj _ _))) (g := u _ _)
  exact (a.mp (t x y).symm).symm

end Noon
end Horizon
end OAI.NumberTheory.Langlands.ED.Section.Geo
