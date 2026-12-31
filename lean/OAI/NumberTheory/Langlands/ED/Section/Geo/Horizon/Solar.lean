module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Noon
public import OAI.NumberTheory.Langlands.ED.BoxBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG Mor
open LineData Division Division.Laws

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d e : Type} [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
universe u
variable {R : Ac.{u}} {T : Target R}


namespace Horizon
variable [IsScheme (TE (d ⊕ e))]
variable {z : Horizon d e} (n : z.Noon) {P : BiAF R R R}
    {F : Assignment d R} {G : Assignment e R}


variable {H K : Assignment (d ⊕ e) R}

section
omit [OriginData] [LineData] [Division] [Realize]

private lemma sun_map (H : Assignment (d ⊕ e) R) {X V Y W}
    (x : vb X) (v : vb V) (y : vb Y) (w : vb W) (f : Mor X V) (g : Mor Y W) :
    H.map (z.wide.map f g) = (z.sun H).first Y f ≫ₐ (z.sun H).second V g := by
  change _ = H.map _ ≫ₐ H.map _
  rw [← H.seq (z.bundle x y) (z.bundle v y) (z.bundle v w), ← z.wide.map_seq]
  simp

lemma sun_natural {u} (p : (z.sun H).Natural (z.sun K) u) {X V Y W}
    (x : vb X) (v : vb V) (y : vb Y) (w : vb W) (f : Mor X V) (g : Mor Y W) :
    H.map (z.wide.map f g) ≫ₐ u V W =
      u X Y ≫ₐ K.map (z.wide.map f g) := by
  rw [sun_map H x v y w,sun_map K x v y w]
  change ((z.sun H).first Y f ≫ₐ (z.sun H).second V g) ≫ₐ u V W =
    u X Y ≫ₐ (z.sun K).first Y f ≫ₐ (z.sun K).second V g
  rw [seq_assoc,p.right v y w,
    ← seq_assoc,p.left y x v,seq_assoc]

lemma sun_restrict {u} (p : H.Natural K u) :
    (z.sun H).Natural (z.sun K) (fun X Y => u (z.wide X Y)) where
  left y x v _ := p (z.bundle x y) (z.bundle v y) _
  right x y w _ := p (z.bundle x y) (z.bundle x w) _

end

namespace Noon

private def strip (n : z.Noon) {x : Width d} {y : Width e}
    (f : Mor (H (z.wide (line x) (line y))) (K (z.wide (line x) (line y)))) :
    Mor ((lines H) (x.sum y)) ((lines K) (x.sum y)) :=
  (n.light H x y).inv ≫ₐ f ≫ₐ (n.light K x y).hom

omit [Curve] [OriginData] [LineData] [Division] [Realize] in
private lemma zip {X X' Y Y' Z Z' : R}
    {f : Mor X X'} {g : Mor Y Y'} {h : Mor Z Z'}
    {a : Mor X Y} {a' : Mor X' Y'} {b : Mor Y Z} {b' : Mor Y' Z'}
    (p : f ≫ₐ a' = a ≫ₐ g) (q : g ≫ₐ b' = b ≫ₐ h) :
    f ≫ₐ a' ≫ₐ b' = (a ≫ₐ b) ≫ₐ h := by rw [← Mor.seq_assoc,p,Mor.seq_assoc,q,Mor.seq_assoc]

private lemma strip_map {u} (p : (z.sun H).Natural (z.sun K) u)
    {x v : Width d} {y w : Width e} (f : Arrow x v) (g : Arrow y w) :
    (lines H).map (Division.box f g) ≫ₐ n.strip (u (line v) (line w)) =
      n.strip (u (line x) (line y)) ≫ₐ (lines K).map (Division.box f g) :=
  zip (iso_clear _ _ (n.light_map H f g))
    (zip (sun_natural p (vb_line x) (vb_line v) (vb_line y) (vb_line w)
      (line.map f) (line.map g)) (n.light_map K f g))

private lemma strip_inj (x y) : Function.Injective (n.strip (H := H) (K := K) (x := x) (y := y)) :=
  fun _ _ h => (n.light K x y).hom_isIso.cancel_right.mp
    ((n.light H x y).inv_isIso.cancel_left.mp h)

private lemma strip_eq {u} (p : H.Natural K u) (x y) :
    u (line (x.sum y)) = n.strip (u (z.wide (line x) (line y))) :=
  (n.light H x y).hom_seq_eq_iff.mp
    (p (z.bundle (vb_line _) (vb_line _)) (vb_line _) (n.fuse x y).hom)

variable [PencilExtension.{u}]
    (l : EllipticEquivalence d T) (r : EllipticEquivalence e T)
    (b : EllipticEquivalence (d ⊕ e) T)
    (t : T.Effective)

include n b t

lemma sun_faithful (h : Elliptic T H) (k : Elliptic T K) {u v}
    (p : H.Natural K u) (q : H.Natural K v)
    (s : ∀ X Y, vb X → vb Y → u (z.wide X Y) = v (z.wide X Y)) :
    ∀ Z, vb Z → u Z = v Z := by
  apply b.faithful k p q
  have hp := lines_natural p
  have hq := lines_natural q
  have i := b.lines_pencil h
  have j := b.lines_pencil k
  rw [← joint_univ] at hp hq i j
  intro W
  apply joint_faithful t IsDomain.univ IsDomain.univ i j hp hq
  · intro x _ y _
    rw [n.strip_eq p,n.strip_eq q,s _ _ (vb_line _) (vb_line _)]
  · rw [joint_univ]
    trivial

variable [Laws]
include l r

lemma sun_full (h : Elliptic T H) (k : Elliptic T K) {u}
    (p : (z.sun H).Natural (z.sun K) u) :
    ∃ v, H.Natural K v ∧ ∀ X Y, vb X → vb Y → v (z.wide X Y) = u X Y := by
  have i := b.lines_pencil h
  have j := b.lines_pencil k
  rw [← joint_univ] at i j
  obtain ⟨w,w_nat,w_agr⟩ := joint_full t IsDomain.univ IsDomain.univ i j
    (fun x _ y _ => n.strip (u (line x) (line y)))
    (fun _ _ _ _ _ _ _ _ f g => n.strip_map p f g)
  rw [joint_univ] at w_nat
  obtain ⟨v,q,hv⟩ := b.full k w_nat
  refine ⟨v,q,fun X Y => Glass.faithful l r (z.sun_exact k) (sun_restrict q) p ?_⟩
  intro x y
  exact n.strip_inj x y <| (n.strip_eq q x y).symm.trans
    ((hv _).trans (w_agr x trivial y trivial))

end Noon
end Horizon
end OAI.NumberTheory.Langlands.ED.Section.Geo
